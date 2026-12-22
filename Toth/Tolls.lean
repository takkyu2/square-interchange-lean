module

public import Toth.Interlock

/-! Count the witnesses of a single exchange by the outside entries that can be seen in its output. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

namespace Account

open Slots Slots.Cuts MeasureTheory Wiring Records Records.Given
open scoped ENNReal

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D A : Finset Site} {C : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d : ℕ} {K : ℝ≥0∞}

variable {J : Finset Edge} {V : Finset Point → Point → Bool} {U : Set Site}
    {Y S X : Set Sample} {N h : ℕ} {P : Route} {a b u : Point}

theorem Joins.rest (j : Joins D C c V a b (data s D C c ω) (data s D C c ξ))
    (a₀ : Room.port s ω D C a) (b₀ : Room.port s ω D C b)
    (w : Starts s ω D C c u P) (e : a ≠ u) (f : b ≠ u) :
    Starts s ξ D C c u P := by
  have v := j.2
  rw [read_map,read_map] at v
  exact ⟨key_port w.1 j.1,v.rest (resolved ..) a₀ b₀ w.1 e f w.2.1 w.2.2,w.2.2⟩

def nearbyAt (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I)
    (U : Set Site) (N : ℕ) (Y : Set Sample) (u : Point) :=
  {ω ∈ Y | let t := notices D C c U (data s D C c ω)
           u ∈ t ∧ t.card ≤ N}

theorem count_nearby (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I) (U : Set Site) (N : ℕ) (Y : Set Sample) :
    ∑' u, law s (nearbyAt s D C c U N Y u) ≤ N * law s Y := by
  let L (ω) := notices D C c U (data s D C c ω)
  let Z := toMeasurable (law s) Y
  let E (u) := Z ∩ {ω | u ∈ L ω ∧ (L ω).card ≤ N}
  have j (u) : nearbyAt s D C c U N Y u ⊆ E u := fun _ h => ⟨subset_toMeasurable _ _ h.1,h.2⟩
  have m (u) : MeasurableSet (E u) := (measurableSet_toMeasurable ..).inter
    ((Set.to_countable {R | u ∈ notices D C c U R ∧ (notices D C c U R).card ≤ N}).measurableSet.preimage
      (data_meas s D C c))
  have f (ω) : ∃ F : Finset Point, F.card ≤ N ∧ ∀ u, ω ∈ E u → u ∈ F := by
    by_cases h : (L ω).card ≤ N
    · exact ⟨_,h,fun _ w => w.2.1⟩
    exact ⟨∅,by simp,fun _ w => (h w.2.2).elim⟩
  have a := Many.cap (s := Z) (law s) m (fun _ => inter_subset_left) f
  rw [show law s Z = law s Y from measure_toMeasurable _] at a
  exact (tsum_le_tsum (fun u => measure_mono (j u))).trans a


theorem charged (w : OpenPrice s D C c J V S K) (a b : Point → Point)
    (failed : Point → Set Sample)
    (f : ∀ ω ∈ X, ∃ F : Finset Point, h ≤ F.card ∧ ∀ u ∈ F,
      ω ∈ failed u ∨ ω ∈ S ∧ Action s D C c V (a u) (b u) (nearbyAt s D C c U N Y u)
        (data s D C c ω)) :
    h * law s X ≤ (∑' u, law s (failed u)) + K*(N*law s Y) := by
  let E (u) := {ω | ω ∈ S ∧ Action s D C c V (a u) (b u) (nearbyAt s D C c U N Y u)
        (data s D C c ω)}
  have j : h * law s X ≤ ∑' u, law s (failed u ∪ E u) := Many.charge _ f
  have k (u) : law s (failed u ∪ E u) ≤
      law s (failed u) + K * law s (nearbyAt s D C c U N Y u) :=
    (measure_union_le ..).trans (add_le_add le_rfl (w.bound (a := a u) (b := b u) (fun _ t => t)))
  refine (j.trans (tsum_le_tsum k)).trans ?_
  rw [tsum_add,ENNReal.tsum_mul_left]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (count_nearby ..) bot_le)

theorem failed_total {δ : ℝ≥0∞} {failed : Point → Set Sample}
    {want : Point → Finset Point → (Point → Point ⊕ Point) → Prop}
    (a b : Point → Point) (w : ∀ u, Seal.Repairs s D C c (a u) (b u) (want u) K (failed u))
    (v : (∑' u, law s (outcome s D C c (want u))) ≤ δ) :
    (∑' u, law s (failed u)) ≤ K * δ := by
  refine (tsum_le_tsum fun i => (w i).pay).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_of_nonneg_left v bot_le

end Account
end Room
end Trace
end Toth
