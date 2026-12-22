module

public import Toth.Adds

/-! Labelled reports across all time slices. Empty or inconsistent reports and null sets are treated explicitly. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Slots
namespace Cuts

open Real Function

namespace Named


variable {s : ℝ} {J : Block s → Type} [∀ i, Fintype (J i)]
  {F : Finset Edge} {D : (i : Block s) → J i → Set unitInterval}

abbrev File (F : Finset Edge) (J : Block s → Type) := ∀ i : Block s, Report F (J i)

def file (F : Finset Edge) (D : (i : Block s) → J i → Set unitInterval)
    (ω : Sample) : File F J := fun i => tell F (D i) (ω i)

def Valid (u : File F J) := ∀ i, Sound (u i)
def atom (D : (i : Block s) → J i → Set unitInterval) (u : File F J) :=
  {ω | file F D ω = u}
def sector (D : (i : Block s) → J i → Set unitInterval) (u : File F J) :=
  {ω : Sample | ∀ i : Block s, ω i ∈ scene (D i) (u i)}

omit [∀ i, Fintype (J i)] in
theorem valid_file (a : Division D) (F : Finset Edge) (ω : Sample) :
    Valid (file F D ω) :=
  fun i => reported (a.separate i) (a.full i) _ _

variable {u v w : File F J}

omit [∀ i, Fintype (J i)] in
theorem Valid.sector_eq (h : Valid u) (a : Division D) :
    atom D u =ᵐ[law s] sector D u := by
  filter_upwards [Reversal.no_ties s] with ω hw
  change file F D ω = u ↔ ∀ i : Block s, _
  rw [funext_iff]
  exact forall_congr' fun i => (h i).eq_iff (a.separate i) (hw i)

theorem null_meas (a : Division D) (u : File F J) : NullMeasurableSet (atom D u) (law s) := by
  by_cases h : Valid u
  · have m : MeasurableSet (sector D u) :=
      (Measurable.forall fun i => measurableSet_setOfPred.mp
        ((scene_meas (a.measurable i) (u i)).preimage (measurable_pi_apply (i : ℕ)))).setOf
    exact m.nullMeasurableSet.congr (h.sector_eq a).symm
  rw [show atom D u = ∅ from Set.eq_empty_of_forall_notMem fun ω e =>
    h ((show file F D ω = u from e) ▸ valid_file a F ω)]
  exact MeasurableSet.empty.nullMeasurableSet

theorem Valid.price (h : Valid u) (a : Division D) :
    (law s).real (atom D u) = ∏ i, massOf s (D i) (u i) := by
  rw [measureReal_def,measure_congr (h.sector_eq a),← measureReal_def,sector,law,
    finite_eval _ _ (fun i => scene (D i) (u i)) (fun i => scene_meas (a.measurable i) _)]
  exact Finset.prod_congr rfl fun i _ => (h i).mass (a.measurable i) s

structure Plant (D : (i : Block s) → J i → Set unitInterval) (B : ℝ)
    (u v : File F J) (e : Block s × F) : Prop where
  ready : Valid u
  untouched : ∀ i, i ≠ e.1 → u i = v i
  edits : ∃ j, Adds (u e.1) (v e.1) e.2 j ∧ 0 < mass s (D e.1 j) ∧
    ((u e.1).1 e.2 + 1:ℝ) * (lens (u e.1) j+1:ℝ) ≤ B * mass s (D e.1 j)

namespace Plant

variable {B : ℝ} {e : Block s × F}

omit [∀ i, Fintype (J i)] in
theorem valid (k : Plant D B u v e) : Valid v := by
  obtain ⟨j,h,_⟩ := k.edits
  intro i
  by_cases eq : i = e.1
  · subst i; exact h.sound
  rw [← k.untouched i eq]
  exact k.ready i

omit [∀ i, Fintype (J i)] in
theorem recover (k : Plant D B u v e) (l : Plant D B w v e) : u = w := by
  funext i
  by_cases p : i = e.1
  · subst i
    obtain ⟨j,h,_⟩ := k.edits
    obtain ⟨i,b,_⟩ := l.edits
    exact h.recover b
  rw [k.untouched i p,l.untouched i p]

theorem price (k : Plant D B u v e) (a : Division D) :
    law s (atom D u) ≤ ENNReal.ofReal B * law s (atom D v) := by
  obtain ⟨j,h,m,l⟩ := k.edits
  have t := h.bound m l
  have g : (law s).real (atom D u) ≤ B * (law s).real (atom D v) := by
    rw [k.ready.price a,k.valid.price a,Fintype.prod_eq_mul_prod_compl e.1,
      Fintype.prod_eq_mul_prod_compl e.1 (fun i => massOf s (D i) (v i)),← mul_assoc]
    have y : (∏ i ∈ ({e.1}ᶜ : Finset (Block s)), massOf s (D i) (u i)) =
        ∏ i ∈ ({e.1}ᶜ : Finset (Block s)), massOf s (D i) (v i) :=
      Finset.prod_congr rfl fun i z => by rw [k.untouched i (by simpa using z)]
    rw [y]
    exact mul_le_mul_of_nonneg_right t (Finset.prod_nonneg fun i _ => by
      rw [← (k.valid i).mass (a.measurable i)]
      exact measureReal_nonneg)
  have y := ENNReal.ofReal_le_ofReal g
  rwa [ofReal_measureReal,ENNReal.ofReal_mul' measureReal_nonneg,ofReal_measureReal] at y

end Plant

end Named
end Cuts
end Slots
end Toth
