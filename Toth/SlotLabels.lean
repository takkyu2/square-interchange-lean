module

public import Toth.OrderMass
public import Toth.Ranks

/-! The labels of all rings over several slots. Uniqueness uses the relative order within each slot. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Slots
namespace Cuts

open Real Function

variable {J : Type*} [Fintype J] {F : Finset Edge} {D : J → Set unitInterval}
  {v : J → List F} {c : Layer}

abbrev sizes (v : J → List F) (j : J) := (v j).length
abbrev places (v : J → List F) := Pos (sizes v)

def bond (v : J → List F) (a : places v) : F := (v a.1).get a.2

abbrev fiber (v : J → List F) (e : F) := {a // bond v a = e}
def count (v : J → List F) (e : F) := Fintype.card (fiber v e)
abbrev Labels (v : J → List F) := ∀ e : F, fiber v e ≃ Fin (count v e)

theorem total (v : J → List F) :
    (∑ e : F, count v e) = ∑ j, sizes v j := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (bond v))
  rw [Fintype.card_sigma,Fintype.card_sigma] at h
  simp only [Fintype.card_fin] at h
  exact h

theorem multiplicity (v : J → List F) :
    Fintype.card (Labels v) = ∏ e : F, (count v e).factorial := by
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun e _ => ?_
  let f := Fintype.equivFin (fiber v e)
  let g : (fiber v e ≃ Fin (count v e)) ≃ Equiv.Perm (Fin (count v e)) :=
    Equiv.equivCongr f (Equiv.refl _)
  rw [Fintype.card_congr g,Fintype.card_perm,Fintype.card_fin]

def assign (σ : Labels v) (a : places v) : Tick :=
  (bond v a,(σ _ ⟨a,rfl⟩).val)

theorem assign_spec (σ : Labels v) {e : F} (a : fiber v e) :
    assign σ a.val = (e.val,(σ _ a).val) := by
  rcases a with ⟨a,rfl⟩
  rfl

theorem assign_inj (σ : Labels v) : Injective (assign σ) := by
  intro a b h
  have e : bond v a = bond v b := Subtype.ext (congrArg Prod.fst h)
  rw [assign_spec σ (e := bond v b) ⟨a,e⟩,assign_spec σ ⟨b,rfl⟩] at h
  exact congrArg Subtype.val ((σ _).injective (Fin.ext (Prod.mk.inj h).2))

theorem labels_inj : Injective (assign (v := v)) := by
  intro σ τ h
  funext e
  apply Equiv.ext
  intro a
  have k := congrFun h a.val
  rw [assign_spec σ a,assign_spec τ a] at k
  exact Fin.ext (Prod.mk.inj k).2

def tallies (v : J → List F) (c : Layer) : Prop :=
  ∀ e : F, (c e).1 = count v e

theorem assign_mem (h : tallies v c) (σ : Labels v) (t : Tick) :
    t ∈ word F c ↔ ∃ a, assign σ a = t := by
  rw [mem_word]
  constructor
  · rintro ⟨ht,k⟩
    let e : F := ⟨t.1,ht⟩
    rw [h e] at k
    obtain ⟨a,ha⟩ := (σ e).surjective ⟨t.2,k⟩
    exact ⟨a.val,by rw [assign_spec σ a,ha]⟩
  rintro ⟨a,rfl⟩
  refine ⟨(bond v a).property,?_⟩
  change (σ (bond v a) ⟨a,rfl⟩).val < (c (bond v a)).1
  rw [h]
  exact Fin.isLt _

def written (D : J → Set unitInterval) (σ : Labels v) : Set Layer :=
  {c | tallies v c ∧ time c ∘ assign σ ∈ sorted D (sizes v)}

def line (σ : Labels v) (j : J) :=
  List.ofFn fun i : Fin (sizes v j) => assign σ ⟨j,i⟩

theorem line_nodup (σ : Labels v) (j : J) : (line σ j).Nodup :=
  List.nodup_ofFn.mpr fun _ _ e => eq_of_heq (Sigma.mk.inj (assign_inj σ e)).2

theorem line_mem (hd : Pairwise (onFun Disjoint D)) {σ : Labels v}
    (h : c ∈ written D σ) (j : J) (t : Tick) :
    t ∈ line σ j ↔ t ∈ word F c ∧ time c t ∈ D j := by
  rw [line,List.mem_ofFn,assign_mem h.1 σ]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,rfl⟩,h.2.1 ⟨j,i⟩⟩
  rintro ⟨⟨⟨k,i⟩,rfl⟩,ht⟩
  have e : k = j := by
    by_contra ne
    exact Set.disjoint_left.mp (hd ne) (h.2.1 ⟨k,i⟩) ht
  subst k
  exact ⟨i,rfl⟩

theorem line_order {σ : Labels v} (h : c ∈ written D σ) (j : J) :
    (line σ j).Pairwise (fun t u => time c t < time c u) :=
  List.pairwise_ofFn.mpr (h.2.2 j)

theorem written_disjoint (hd : Pairwise (onFun Disjoint D)) :
    Pairwise (onFun Disjoint (written (v := v) D)) := by
  intro σ τ ne
  apply Set.disjoint_left.mpr
  intro c h k
  apply ne
  apply labels_inj
  funext ⟨j,i⟩
  have perm := (List.perm_ext_iff_of_nodup (line_nodup σ j) (line_nodup τ j)).mpr
    fun t => (line_mem hd h j t).trans (line_mem hd k j t).symm
  have e := List.Perm.eq_of_pairwise (fun _ _ _ _ u w => (lt_asymm u w).elim)
    (line_order h j) (line_order k j) perm
  exact congrFun (List.ofFn_injective e) i


def shows (D : J → Set unitInterval) (v : J → List F) := ⋃ σ : Labels v, written D σ

theorem measurable_written (m : ∀ j, MeasurableSet (D j)) (σ : Labels v) :
    MeasurableSet (written D σ) := by
  have h : Measurable fun c : Layer => time c ∘ assign σ := by
    apply Measurable.of_eval
    intro a
    simp only [comp_apply,time]
    fun_prop
  have k : Measurable fun c : Layer => tallies v c :=
    Measurable.forall fun e : F => Measurable.eq (by fun_prop) measurable_const
  exact k.setOf.inter ((measurable_sorted m _).preimage h)

theorem measurable_shows (m : ∀ j, MeasurableSet (D j)) (v : J → List F) :
    MeasurableSet (shows D v) := MeasurableSet.iUnion (measurable_written m)

theorem written_mass (m : ∀ j, MeasurableSet (D j)) (s : ℝ) (σ : Labels v) :
    (layerLaw s).real (written D σ) =
      (∏ e : F, (poissonMeasure (rate s)).real {count v e}) *
      ∏ j, volume.real (D j) ^ sizes v j / (sizes v j).factorial := by
  let T := {x : Edge → ℕ | ∀ e : F, x e = count v e}
  let A := (fun x : Tick → unitInterval => x ∘ assign σ) ⁻¹' sorted D (sizes v)
  have k : (countsLaw s).real T = (∏ e : F, (poissonMeasure (rate s)).real {count v e}) :=
    finite_eval _ F (fun e => {count v e}) fun e => measurableSet_singleton _
  have e : assemble ⁻¹' written D σ = T ×ˢ A := rfl
  rw [← (measure_assemble s).measureReal_preimage (measurable_written m σ).nullMeasurableSet,
    e,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,← measureReal_def,
    ← measureReal_def,k]
  have h : marksLaw.real A = (iid _).real (sorted D (sizes v)) :=
    (extract (assign_inj σ)).measureReal_preimage (measurable_sorted m _).nullMeasurableSet
  rw [h,order_mass m]

theorem shows_mass (m : ∀ j, MeasurableSet (D j)) (hd : Pairwise (onFun Disjoint D))
    (s : ℝ) (v : J → List F) :
    (layerLaw s).real (shows D v) = exp (-(rate s:ℝ))^F.card *
      ∏ j, ((rate s:ℝ) * volume.real (D j))^sizes v j / (sizes v j).factorial := by
  rw [shows,measureReal_iUnion_fintype (written_disjoint hd) (measurable_written m),
    Finset.sum_congr rfl (fun σ _ => written_mass m s σ),Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,multiplicity,Nat.cast_prod,← mul_assoc,← Finset.prod_mul_distrib]
  simp_rw [poissonMeasure_real_singleton]
  have a (e : F) (_ : e ∈ Finset.univ) :
      ((count v e).factorial : ℝ) * (exp (-(rate s:ℝ)) * (rate s:ℝ) ^ count v e /
      (count v e).factorial) = exp (-(rate s:ℝ)) * (rate s:ℝ) ^ count v e :=
    mul_div_cancel₀ _ (by positivity)
  rw [Finset.prod_congr rfl a]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe,
    Finset.prod_pow_eq_pow_sum,total,mul_assoc,← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [← mul_div_assoc,← mul_pow]

end Cuts
end Slots
end Toth
