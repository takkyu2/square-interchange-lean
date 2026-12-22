module

public import Toth.Agenda
public import Toth.Reversal

/-! Joint product law for any finite partition of each slab. The numbers of pieces may differ. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Slots
namespace Cuts

open Real Function

open Panel

abbrev Block (s : ℝ) := ↥(Finset.range (pieces s))

variable {s : ℝ} {J : Block s → Type} [∀ i, Fintype (J i)]
  {F : Finset Edge} {D : (i : Block s) → J i → Set unitInterval}

structure Division (D : (i : Block s) → J i → Set unitInterval) : Prop where
  measurable : ∀ i j, MeasurableSet (D i j)
  separate : ∀ i, Pairwise (onFun Disjoint (D i))
  full : ∀ i t, ∃ j, t ∈ D i j

def reading (D : (i : Block s) → J i → Set unitInterval) (F : Finset Edge) (ω : Sample)
    (v : Sigma J) : List F := observe (D v.1) F (ω v.1) v.2

def rates (D : (i : Block s) → J i → Set unitInterval) (v : Sigma J) :=
  mass s (D v.1 v.2)

def constant (s : ℝ) (F : Finset Edge) : ℝ≥0∞ :=
  ∏ _i : Block s, ENNReal.ofReal (exp (-(rate s:ℝ))^F.card)

def depicts (D : (i : Block s) → J i → Set unitInterval) (w : Sigma J → List F) :=
  {ω : Sample | ∀ i : Block s, ω i ∈ shows (D i) (fun j => w ⟨i,j⟩)}

theorem Division.visible (h : Division D) (w : Sigma J → List F) : MeasurableSet (depicts D w) :=
  (Measurable.forall fun i => measurableSet_setOfPred.mp
    ((measurable_shows (h.measurable i) (fun j => w ⟨i,j⟩)).preimage
      (measurable_pi_apply (i : ℕ)))).setOf

theorem Division.eq (h : Division D) (w : Sigma J → List F) :
    {ω | reading D F ω = w} =ᵐ[law s] depicts D w := by
  filter_upwards [Reversal.no_ties s] with ω hw
  change reading D F ω = w ↔ ∀ i, _
  constructor
  · intro e i
    exact (readout_iff (h.separate i) (h.full i) (hw i)).mp (funext fun j => congrFun e ⟨i,j⟩)
  intro k
  funext v
  exact congrFun ((readout_iff (h.separate v.1) (h.full v.1) (hw _)).mpr (k v.1)) v.2

theorem Division.mass (h : Division D) (w : Sigma J → List F) :
    law s {ω | reading D F ω = w} = constant s F * ∏ i, price (rates D i) (w i) := by
  rw [measure_congr (h.eq w),← ofReal_measureReal (μ := law s),depicts,law,
    finite_eval _ _ (fun i => shows (D i) (fun j => w ⟨i,j⟩))
      (fun i => measurable_shows (h.measurable i) _),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => measureReal_nonneg),constant,
    Fintype.prod_sigma,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofReal_measureReal]
  have a : shows (D i) (fun j => w ⟨i,j⟩) =ᵐ[layerLaw s]
      {c | observe (D i) F c = fun j => w ⟨i,j⟩} := by
    filter_upwards [no_ties s] with c hc
    exact (readout_iff (h.separate i) (h.full i) hc).symm
  rw [measure_congr a]
  exact subword_law (h.measurable i) (h.separate i) (h.full i) _ _

theorem Division.event (h : Division D) (P : (Sigma J → List F) → Prop) :
    law s {ω | P (reading D F ω)} = constant s F * series (rates D) P := by
  let A (w : Sigma J → List F) := {ω | P w ∧ reading D F ω = w}
  have e : {ω | P (reading D F ω)} = ⋃ w, A w := by ext; simp [A]
  have m (w) : NullMeasurableSet (A w) (law s) := by
    by_cases l : P w
    · simp only [A,l,true_and]
      exact (h.visible w).nullMeasurableSet.congr (h.eq w).symm
    simp [A,l]
  have k : Pairwise (onFun Disjoint A) :=
    fun _ _ a => Set.disjoint_left.mpr fun _ c d => a (c.2.symm.trans d.2)
  rw [e,measure_iUnion₀ (fun _ _ a => (k a).aedisjoint) m,series,← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  by_cases l : P w
  · simpa only [A,l,true_and,ite_true,mul_assoc] using h.mass w
  simp [A,l]


theorem Division.switch {S : Type*} [Fintype S]
    {U : Finset S} {f : Sigma J → Equiv.Perm S} {L : List (Sigma J)}
    {g : F → S × S} {x y : S} {d : ℕ} {i j : Sigma J} {K : ℝ≥0∞}
    (a : Division D) (h : Pulses U f L) (n : Network g U d)
    (o : L.Nodup) (hx : Triggers U f x i) (hy : Triggers U f y j)
    (mi : i ∈ L) (mj : j ∈ L) (size : 2 * U.card + 1 < Fintype.card S)
    (ti : Within F S (rates D i) d K) (tj : Within F S (rates D j) d K)
    (hk : 1 ≤ K) (z : S → S) :
    law s {ω | agreement g f L U z (reading D F ω)} ≤ K^2 *
      law s {ω | agreement g f L U (z ∘ Equiv.swap x y) (reading D F ω)} := by
  rw [a.event (agreement g f L U z),a.event (agreement g f L U (z ∘ Equiv.swap x y)),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (agenda_switch h n o hx hy mi mj size ti tj hk z) bot_le


end Cuts
end Slots
end Toth
