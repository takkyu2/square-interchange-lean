module

public import Toth.Translation

/-! Mass transport at a deterministic number of periods. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

def pos (s : ℝ) (n : ℕ) (ω : Sample) : Site := (plane s ω)^[n] 0

def reroot (s : ℝ) (n : ℕ) (ω : Sample) : Sample := shift (pos s n ω) ω

@[fun_prop] theorem measurable_pos (s : ℝ) (n : ℕ) : Measurable (pos s n) :=
  measurable_iterate (measurable_plane s) 0 _

@[fun_prop] theorem measurable_reroot (s : ℝ) (n : ℕ) : Measurable (reroot s n) := by
  have h : Measurable fun p : Sample × Site => shift p.2 p.1 :=
    measurable_from_prod_countable_left fun x => (measure_shift s x).measurable
  exact h.comp (measurable_id.prodMk (measurable_pos s n))

theorem measure_reroot (s : ℝ) (hs : 0 < s) (n : ℕ) :
    MeasurePreserving (reroot s n) (law s) (law s) := by
  refine ⟨measurable_reroot s n, ?_⟩
  ext E hE
  rw [Measure.map_apply (measurable_reroot s n) hE]
  let A := fun x => {ω | pos s n ω = x ∧ shift x ω ∈ E}
  let B := fun x : Site => {ω | (plane s ω)^[n] (-x) = 0 ∧ ω ∈ E}
  have ma (x : Site) : MeasurableSet (A x) :=
    ((measurable_pos s n).eq_const x).setOf.inter (hE.preimage (measure_shift s x).measurable)
  have mb (x : Site) : MeasurableSet (B x) :=
    ((measurable_iterate (measurable_plane s) (-x) n).eq_const _).setOf.inter hE
  have part : reroot s n ⁻¹' E = ⋃ x, A x := by
    ext ω
    simp [reroot, A]
  have pairs (x : Site) : law s (A x) = law s (B x) := by
    rw [← (measure_shift s x).measure_preimage (mb x).nullMeasurableSet]
    apply measure_congr
    filter_upwards [(measure_shift s x).quasiMeasurePreserving.ae (ae_regular s hs)] with ω h
    have e := translated_iterate (s := s) (ω := ω) (v := x) h (-x) n
    rw [neg_add_cancel] at e
    change (pos s n ω = x ∧ _) ↔ ((plane s (shift x ω))^[n] (-x) = 0 ∧ _)
    unfold pos
    rw [← e]
    simp
  have da : Pairwise (Function.onFun Disjoint A) := by
    intro x y hxy
    exact disjoint_left.mpr fun _ hx hy => hxy (hx.1.symm.trans hy.1)
  have db : Pairwise (Function.onFun (AEDisjoint (law s)) B) := by
    intro x y hxy
    change law s (B x ∩ B y) = 0
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [(construction s hs).2.2] with ω hw
    rintro ⟨a, b⟩
    exact hxy (neg_injective ((hw.1.1.iterate n) (a.1.trans b.1.symm)))
  have union : (⋃ x, B x) =ᵐ[law s] E := by
    filter_upwards [(construction s hs).2.2] with ω hw
    rw [mem_iUnion]
    obtain ⟨x, hx⟩ := hw.1.2.iterate n 0
    exact ⟨fun ⟨_, _, he⟩ => he, fun he => ⟨-x, by simpa using hx, he⟩⟩
  rw [part, measure_iUnion da ma, ← measure_congr union,
    measure_iUnion₀ db (fun x => (mb x).nullMeasurableSet)]
  exact tsum_congr pairs

theorem pos_add (s : ℝ) (hs : 0 < s) (n : ℕ) :
    ∀ᵐ ω ∂law s, ∀ m, pos s (m+n) ω = pos s m (reroot s n ω) + pos s n ω := by
  filter_upwards [(measure_reroot s hs n).quasiMeasurePreserving.ae (ae_regular s hs)] with ω h
  intro m
  have e := translated_iterate (s := s) (ω := ω) (v := pos s n ω) h 0 m
  rw [zero_add] at e
  exact (Function.iterate_add_apply (plane s ω) m n 0).trans e.symm

theorem long_reroot (s : ℝ) (hs : 0 < s) (n : ℕ) :
    ∀ᵐ ω ∂law s, ∀ a, Long (plane s (reroot s n ω)) 0 a ↔ Long (plane s ω) 0 a := by
  filter_upwards [pos_add s hs n, (construction s hs).2.2] with ω h hb
  intro a
  refine forall_congr' fun i => forall_congr' fun _ => not_congr ?_
  have e := h (i+1)
  rw [add_comm _ n] at e
  change pos s (i+1) (reroot s n ω) = 0 ↔ pos s (i+1) ω = 0
  have f : pos s (n + (i+1)) ω = pos s n ω ↔ pos s (i+1) ω = 0 := by
    unfold pos
    rw [Function.iterate_add_apply]
    exact (hb.1.1.iterate n).eq_iff
  rw [← f, e]
  simp

end Toth
