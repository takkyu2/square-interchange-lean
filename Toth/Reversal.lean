module

public import Toth.Orbits

/-! Reverse the same clock sample, including all slabs of the period. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Reversal

open Function

def rev (M i : ℕ) := if i < M then M - 1 - i else i

theorem reverse_rev (M : ℕ) : Involutive (rev M) := by
  intro i
  simp only [rev]
  split_ifs <;> omega

theorem range_rev (M : ℕ) : (List.range M).map (rev M) = (List.range M).reverse := by
  refine List.ext_getElem (by simp) ?_
  intro i hi _
  simp only [List.length_map,List.length_range] at hi
  simp [List.getElem_reverse,rev,hi]

def clock (c : Clock) : Clock := (c.1,unitInterval.symm ∘ c.2)
def layer (c : Layer) : Layer := clock ∘ c
def backward (s : ℝ) (ω : Sample) : Sample := fun i => layer (ω (rev (pieces s) i))

theorem pi_map {I X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → X} (h : MeasurePreserving f μ μ) :
    let ν := Measure.infinitePi fun _ : I => μ
    MeasurePreserving (fun a : I → X => f ∘ a) ν ν := by
  refine ⟨Measurable.of_eval fun i => h.measurable.comp (measurable_pi_apply i),?_⟩
  simp only [comp_def]
  rw [Measure.infinitePi_map_pi _ (fun _ => h.measurable)]
  simp only [h.map_eq]

theorem measure_clock (s : ℝ) : MeasurePreserving clock (clockLaw s) (clockLaw s) :=
  (MeasurePreserving.id (poissonMeasure (rate s))).prod
    (pi_map (I := ℕ) unitInterval.measurePreserving_symm)

theorem measure_backward (s : ℝ) : MeasurePreserving (backward s) (law s) (law s) := by
  let e := (reverse_rev (pieces s)).toPerm
  let p := MeasurableEquiv.piCongrLeft (fun _ : ℕ => Layer) e.symm
  have hp : MeasurePreserving p (law s) (law s) := ⟨p.measurable,
    Measure.infinitePi_map_piCongrLeft (fun _ => layerLaw s) _⟩
  have eq : backward s = (fun a : Sample => layer ∘ a) ∘ p := by
    funext ω i
    obtain ⟨u,rfl⟩ := e.symm.surjective i
    change layer (ω (e (e.symm u))) = layer (p ω (e.symm u))
    rw [e.apply_symm_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  rw [eq]
  exact (pi_map (I := ℕ) (f := layer) (pi_map (I := Edge) (measure_clock s))).comp hp

theorem word_reverse (F : Finset Edge) {c : Layer} (h : Injective (Slots.time c)) :
    word F (layer c) = (word F c).reverse := by
  refine word_iff.mpr ⟨List.nodup_reverse.mpr (nodup_word F c),fun t => ?_,?_⟩
  · rw [List.mem_reverse,mem_word]; rfl
  rw [List.pairwise_reverse]
  apply ((pairwise_word F c).and (List.nodup_iff_pairwise_ne.mp (nodup_word F c))).imp
  intro t u e
  have ha : key c t ≤ key c u := e.1
  have lt : Slots.time c t < Slots.time c u :=
    (Prod.Lex.le_iff.mp ha).resolve_right fun he => e.2 (h he.1)
  change key (layer c) u ≤ key (layer c) t
  exact Prod.Lex.le_iff.mpr (.inl (unitInterval.strictAnti_symm lt))

theorem undo (f : Edge → Site) (w : List Tick) (x : Site) :
    run f w.reverse (run f w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons t w ih =>
    unfold run at *
    simp only [List.reverse_cons,List.foldl_cons,List.foldl_append,List.foldl_nil,ih,
      Equiv.swap_apply_self]

theorem no_ties (s : ℝ) :
    ∀ᵐ ω ∂law s, ∀ i, Injective (Slots.time (ω i)) := ae_all_iff.mpr fun i =>
  (measurePreserving_eval_infinitePi (fun _ : ℕ => layerLaw s) i).quasiMeasurePreserving.ae
    (Slots.no_ties s)

theorem box_reverse (s : ℝ) (L : ℕ) (ω : Sample) (h : ∀ i, Injective (Slots.time (ω i)))
    (x : Site) : box s L (backward s ω) (box s L ω x) = x := by
  let f (y : Site) (i : ℕ) := run (endpoint L) (word (bonds L) (ω i)) y
  let g (y : Site) (i : ℕ) := run (endpoint L) (word (bonds L) (layer (ω i))) y
  have eq (l : List ℕ) (y : Site) : l.reverse.foldl g (l.foldl f y) = y := by
    induction l generalizing y with
    | nil => rfl
    | cons i l ih =>
      rw [List.reverse_cons,List.foldl_cons,List.foldl_append,ih]
      change g (f y i) i = y
      simp only [g,f,word_reverse _ (h i),undo]
  have hr := eq (List.range (pieces s)) x
  rw [← range_rev,List.foldl_map] at hr
  exact hr

theorem inverse (s : ℝ) (hs : 0 < s) :
    ∀ᵐ ω ∂law s, LeftInverse (plane s (backward s ω)) (plane s ω) := by
  filter_upwards [no_ties s,(construction s hs).2.2,
    (measure_backward s).quasiMeasurePreserving.ae (construction s hs).2.2] with ω h hu hv
  intro x
  obtain ⟨L,e,f⟩ := ((hu.2 x 1).and (hv.2 (plane s ω x) 1)).exists
  simp only [iterate_one] at e f
  rw [← f,← e,box_reverse s L ω h]

theorem reach (s : ℝ) (hs : 0 < s) :
    ∀ᵐ ω ∂law s, ∀ x y, Reach (plane s (backward s ω)) y x ↔ Reach (plane s ω) x y := by
  filter_upwards [inverse s hs,(construction s hs).2.2] with ω h hu
  intro x y
  refine exists_congr fun n => ?_
  have hi := h.iterate n
  have hf := (hu.1.2.iterate n)
  obtain ⟨z,rfl⟩ := hf y
  rw [hi z]
  exact ⟨fun e => by rw [e],fun e => (hu.1.1.iterate n e).symm⟩

end Reversal
end Toth
