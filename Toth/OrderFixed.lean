module

public import Toth.Refill

/-! Conservation of orders, gates and local books, including null sets and untouched parts of the support. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Change

open Function Real


theorem Rule.nonsingular {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → X} {a : X → ℝ≥0∞} (r : Rule μ f a) (v : ∀ x, a x ≠ 0) :
    QuasiMeasurePreserving f μ μ := by
  refine ⟨r.move.aemeasurable,?_⟩
  intro A e
  let B := toMeasurable μ A
  have d : MeasurableSet B := measurableSet_toMeasurable ..
  have l := r.apply (B.indicator 1) (measurable_const.indicator d)
  rw [lintegral_indicator_one d,measure_toMeasurable,e] at l
  have k := (lintegral_eq_zero_iff
    (show Measurable (fun x => a x * B.indicator (fun _ => 1) (f x)) from
     r.factor.mul ((measurable_const.indicator d).comp r.move))).mp l
  apply measure_mono_null (subset_toMeasurable μ A)
  rw [Measure.map_apply r.move d]
  simpa [preimage] using (ae_iff.mp (show ∀ᵐ x ∂μ, f x ∉ B from by
    filter_upwards [k] with x h
    intro b
    exact v x (by simpa [b] using h)))

open Slots Slots.Cuts Trace.Room
variable {I J : Set U} {q s : ℝ} {L E F : Finset Edge} {t : Tick}
  {c : Layer} {ω : Sample} {A : Finset Site} {C : Set Site} {i : ℕ}

theorem Stretch.moved (z : Stretch I J q) (r : Knob)
    (s : ℝ) (E : Finset Edge) (i : ℕ) :
    QuasiMeasurePreserving (move i E (z.f r)) (Toth.law s) (Toth.law s) := by
  apply ((z.law r).slab s i E).nonsingular
  intro ω
  have p : 0 < 1-2*q := by linarith [z.small]
  exact ne_of_gt (lt_of_lt_of_le (by positivity) (z.factor r E ω i))

theorem same_count (E : Finset Edge) (φ : U → U) (c : Layer) (e : Edge) :
    (changeAt E (clock φ) c e).1 = (c e).1 := by
  unfold changeAt
  split <;> rfl

theorem Stretch.time_eq (z : Stretch I J q) (r : Knob) (e : t.1 ∈ E)
    (w : t.2 < (c t.1).1) :
    time (changeAt E (clock (z.f r)) c) t = z.f r (time c t) := by
  simp [time,changeAt,clock,e,w]

theorem Stretch.ordered (z : Stretch I J q) (r : Knob)
    (h : F ⊆ E ∨ Disjoint ((active J F c).image Prod.fst) E) :
    word F (changeAt E (clock (z.f r)) c) = word F c := by
  let u := changeAt E (clock (z.f r)) c
  obtain ⟨f,w,d⟩ : ∃ f : U → U, StrictMono f ∧ ∀ t ∈ word F c,
      time u t = f (time c t) := by
    rcases h with h|h
    · exact ⟨_,z.strict r,fun t m => z.time_eq r (h (mem_word.mp m).1) (mem_word.mp m).2⟩
    refine ⟨id,strictMono_id,fun t m => ?_⟩
    by_cases e : t.1 ∈ E
    · rw [show time u t = _ from z.time_eq r e (mem_word.mp m).2]
      exact z.away r _ fun j => Finset.disjoint_left.mp h
        (Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨mem_ticks.mpr (mem_word.mp m),j⟩,rfl⟩) e
    simp [u,time,changeAt,e]
  refine word_iff.mpr ⟨nodup_word ..,fun t => by rw [same_count,mem_word],?_⟩
  apply (pairwise_word F c).imp_of_mem
  intro t v a b g
  have m : key c t ≤ key c v := g
  change key u t ≤ key u v
  rw [Prod.Lex.le_iff] at m ⊢
  rcases m with j|⟨i,k⟩
  · left
    change time u t < time u v
    rw [d _ a,d _ b]
    exact w j
  right
  exact ⟨(d _ a).trans ((congrArg f i).trans (d _ b).symm),k⟩

theorem move_count (i : ℕ) (E : Finset Edge) (f : U → U) (ω : Sample) (l : ℕ) (e : Edge) :
    (move i E f ω l e).1 = (ω l e).1 := by
  by_cases v : l = i
  · subst l
    simp [move,oneAt,same_count]
  simp [move,oneAt,v]

theorem gate_eq (i : ℕ) (E : Finset Edge) (f : U → U) (ω : Sample)
    (A : Finset Site) (s : ℝ) (C : Set Site) :
    gates s ω A C = gates s (move i E f ω) A C := by
  ext p
  simp only [mem_gates,port,Trace.occurs,move_count]

theorem Stretch.stable (z : Stretch I J q) (r : Knob)
    (h : incident A ⊆ E ∨ Disjoint ((active J (incident A) (ω i)).image Prod.fst) E) :
    book s (move i E (z.f r) ω) A C = book s ω A C := by
  refine agrees (fun l _ => ?_) C
  by_cases d : l = i
  · subst l
    simpa [move,oneAt] using z.ordered r h
  simp [move,oneAt,d]


theorem Stretch.fair_all (z : Stretch I J q) (s : ℝ) (i : ℕ) (E : Finset Edge) :
    ∀ᵐ ω ∂Toth.law s, ∀ N (j : Fin N) A, Fair s (move i E (z.f (notch j)) ω) A :=
  ae_all_iff.mpr fun _ => ae_all_iff.mpr fun j => ae_all_iff.mpr fun A =>
    (z.moved (notch j) s E i).ae (fair s A)

theorem Stretch.separated {W : Account.Renewal.Group} {N : ℕ}
    (z : Stretch I J q) (E : Finset Edge) (i : ℕ)
    {a b : ℝ} (k : (questions (W.image walls) (ω i)).card < N)
    (v : 0 ≤ b) (p : 2*b ≤ a) (r : 4*N*b ≤ a)
    (m : ∀ A ∈ W, Trace.Room.Separated s A ω a) :
    ∃ j : Fin N, ∀ A ∈ W, Trace.Room.Separated s A (move i E (z.f (notch j)) ω) b := by
  have old (A) (h : A ∈ W) (l) (hl : l < pieces s) : Gapped (walls A) b (ω l) := by
    obtain ⟨g,o⟩ := m A h l hl
    have l' : b ≤ a := by linarith
    exact ⟨fun t u => ⟨l'.trans (g t u).1,(add_le_add le_rfl l').trans (g t u).2⟩,
      fun t u r e d => l'.trans (o t u r e d)⟩
  by_cases hi : i < pieces s
  · obtain ⟨j,t⟩ := separate z E k v p r (by
      rintro _ h
      obtain ⟨A,u,rfl⟩ := Finset.mem_image.mp h
      exact m _ u i hi)
    refine ⟨j,fun A h l hl => ?_⟩
    by_cases e : l = i
    · subst l;simpa [move,oneAt] using t _ (Finset.mem_image_of_mem walls h)
    simp only [move,oneAt,update_of_ne e]
    exact old A h l hl
  refine ⟨⟨0,by omega⟩,fun A h l hl => ?_⟩
  simp only [move,oneAt,update_of_ne (show l ≠ i by omega)]
  exact old A h l hl
end Change
end Toth
