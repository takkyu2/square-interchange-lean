module

public import Toth.Resistance
public import Toth.Escape
import Mathlib.Tactic.FieldSimp

/-! A closing estimate on the annuli of comparable widths suffices for the full inverse series. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Trace

def reaches (s : ℝ) (n : ℕ) : Set Sample :=
  {ω | ∃ y, Path s ω (base 0) y ∧ y.1 ∉ square (n-1)}

theorem measurable_reaches (s : ℝ) (n : ℕ) : MeasurableSet (reaches s n) :=
  (Measurable.exists fun y => (measurable_path (R := Hop s) (measurable_hop s)
    (base 0) y).and (measurable_const (a := y.1 ∉ square (n-1)))).setOf

theorem reaches_decr (s : ℝ) : Antitone (reaches s) := by
  intro a b e ω h
  obtain ⟨y,hy,hb⟩ := h
  exact ⟨y,hy,fun ha => hb (square_mono (by omega : a-1 ≤ b-1) ha)⟩

theorem reaches_all {s : ℝ} {ω : Sample} (h : ∀ i, Regular (ω i))
    (hi : InfiniteAt (plane s ω) 0) (n : ℕ) : ω ∈ reaches s n := by
  by_contra no
  have held (i : ℕ) : (plane s ω)^[i] 0 ∈ square (n-1) :=
    Classical.byContradiction fun f => no ⟨_,base_path h s 0 i,f⟩
  obtain ⟨_,_,_,_,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range ((square (n-1)).card+1)) (t := square (n-1))
    (f := fun i => (plane s ω)^[i] 0) (by simp) (fun i _ => held i)
  exact hne (hi.unique he (stable_plane h).1.1)

def arm (s : ℝ) (i : ℕ) := (law s).real (reaches s (2^i))

theorem arm_decr (s : ℝ) : Antitone (arm s) := fun _ _ h =>
  measureReal_mono (reaches_decr s (pow_le_pow_right₀ (by decide) h))

theorem theta_le_arm (s : ℝ) (hs : 0 < s) (i : ℕ) : theta s ≤ arm s i := by
  unfold theta arm Measure.real
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ae_regular s hs] with ω h
  exact fun hi => reaches_all h hi _

theorem arm_limit (s : ℝ) (hs : 0 < s) : Tendsto (arm s) atTop (𝓝 (theta s)) := by
  refine tendsto_prob_of_stable (fun _ => measurable_reaches ..) (measurable_infinite ..) ?_
  filter_upwards [ae_regular s hs] with ω hw
  by_cases hi : InfiniteAt (plane s ω) 0
  · exact Eventually.of_forall fun i => iff_of_true (reaches_all hw hi _) hi
  have hr : ∃ i, (plane s ω)^[i+1] 0 = 0 := by simpa [InfiniteAt] using hi
  obtain ⟨i,he⟩ := hr
  have cyc := full_track hw s 0 (i+1)
  rw [he] at cyc
  have bound : ∃ D : Finset Point, ∀ p, Path s ω (base 0) p → p ∈ D := by
    have aux {p q : Point} {m : ℕ} (h : Track s ω univ p q m) :
        ∃ D : Finset Point, p ∈ D ∧ q ∈ D ∧
        ∀ u ∈ D, u ≠ q → ∀ v, Hop s ω u v → v ∈ D := by
      induction h with
      | nil => exact ⟨{p},by simp⟩
      | @snoc a b m h e _ ih =>
        obtain ⟨D,hp,ha,hd⟩ := ih
        refine ⟨insert b D,Finset.mem_insert_of_mem hp,Finset.mem_insert_self ..,?_⟩
        intro u hu ne v hv
        by_cases ea : u = a
        · subst u
          rw [hv.unique e]
          exact Finset.mem_insert_self ..
        exact Finset.mem_insert_of_mem (hd u ((Finset.mem_insert.mp hu).resolve_left ne) ea v hv)
    generalize ej : i+1 = j at cyc
    cases cyc with
    | nil => omega
    | @snoc a _ _ h e _ =>
      obtain ⟨D,hp,ha,hd⟩ := aux h
      refine ⟨D,fun p he => ?_⟩
      induction he with
      | refl => exact hp
      | @tail z b _ hb ih =>
        by_cases ht : z = a
        · subst z
          rw [hb.unique e]
          exact hp
        exact hd z ih ht b hb
  obtain ⟨D,hD⟩ := bound
  have big (p : Point) : ∀ᶠ i in atTop, p.1 ∈ square (2^i-1) := by
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
      (eventually_gt_atTop (span 0 p.1))] with i h
    exact within_square (by omega)
  filter_upwards [(eventually_all_finset D).mpr fun p _ => big p] with i h
  exact iff_of_false (fun ⟨p,hp,he⟩ => he (h _ (hD _ hp))) hi

end Trace

namespace Dyadic

/-- In a positive-density regime a relative error tending to zero can be
absorbed before summing over scales. -/
def Closing (s : ℝ) (u w : ℕ) : Prop :=
  ∃ b : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, good s u w i →
    Trace.arm s (i+b) / 2 ≤ C * scale s i *
      (law s).real (Trace.reaches s (2^i) \ Trace.reaches s (2^(i+b)))

theorem Closing.resistance {s : ℝ} {u w : ℕ} (h : Closing s u w) (hs : 0 < s)
    (ht : 0 < theta s) : Resistance (scale s) := by
  have g := growing s hs ht
  obtain ⟨b,C,hc,cl⟩ := h
  have hq := Trace.arm_decr s
  have su := tails_summable hq (fun _ => measureReal_nonneg) b
  refine resistance_of_selected (u := u) (w := w) g
    (compare_eventually (su.mul_left (2*C/theta s)) (selected_nonneg g u w) ?_)
  filter_upwards [cl] with i e
  unfold selected
  split
  · rename_i hg
    have he := e hg
    rw [measureReal_sdiff (Trace.reaches_decr s (pow_le_pow_right₀ (by decide)
      (Nat.le_add_right i b))) (Trace.measurable_reaches ..)] at he
    change Trace.arm s (i+b)/2 ≤ C * scale s i * (Trace.arm s i - Trace.arm s (i+b)) at he
    have h := g.scale_pos i
    unfold toll
    field_simp
    linarith [Trace.theta_le_arm s hs (i+b)]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (hq (by omega)))

end Dyadic
end Toth
