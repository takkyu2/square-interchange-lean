module

public import Toth.Bundle

/-! The ordered clock law before summing over arrival names. Slots may be chosen after fixing an independent exterior. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Slots
namespace Cuts

open Real Function

namespace Named


abbrev Report (F : Finset Edge) (J : Type) := (F → ℕ) × (J → List Tick)

variable {J : Type} [Fintype J] {F : Finset Edge} {D : J → Set unitInterval}
  {w : Report F J} {c : Layer} {t : Tick}

def tell (F : Finset Edge) (D : J → Set unitInterval) (c : Layer) : Report F J :=
  (fun e => (c e).1,fun j => portion (D j) F c)

def live (F : Finset Edge) (n : F → ℕ) (t : Tick) := ∃ e : F, e.val = t.1 ∧ t.2 < n e

structure Sound (w : Report F J) : Prop where
  noDup : ∀ j, (w.2 j).Nodup
  disjoint : ∀ j k, j ≠ k → (w.2 j).Disjoint (w.2 k)
  complete : ∀ t, live F w.1 t ↔ ∃ j, t ∈ w.2 j

def lens (w : Report F J) (j : J) := (w.2 j).length
def showAt (w : Report F J) (p : Pos (lens w)) : Tick := (w.2 p.1).get p.2

omit [Fintype J] in
theorem reported (d : Pairwise (onFun Disjoint D)) (a : ∀ x, ∃ j, x ∈ D j)
    (F : Finset Edge) (c : Layer) : Sound (tell F D c) := by
  refine ⟨fun _ => List.Nodup.filter _ (nodup_word F c),?_,?_⟩
  · intro j k h
    exact List.disjoint_left.mpr fun _ u v =>
      Set.disjoint_left.mp (d h) (portion_mem.mp u).2 (portion_mem.mp v).2
  intro t
  simp only [tell,live,portion_mem,mem_word]
  constructor
  · rintro ⟨e,h,g⟩
    obtain ⟨j,m⟩ := a (time c t)
    exact ⟨j,⟨h ▸ e.property,by rwa [← h]⟩,m⟩
  rintro ⟨j,⟨e,u⟩,_⟩
  exact ⟨⟨_,e⟩,rfl,u⟩

omit [Fintype J] in
theorem Sound.inj (h : Sound w) : Injective (showAt w) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ e
  have z : i = j := by
    by_contra ne
    exact List.disjoint_left.mp (h.disjoint i j ne) (List.get_mem _ u)
      ((show (w.2 i).get u = (w.2 j).get v from e).symm ▸ (List.get_mem _ v))
  subst j
  rw [show u = v from (List.nodup_iff_injective_get.mp (h.noDup i)) e]

def scene (D : J → Set unitInterval) (w : Report F J) :=
  {c : Layer | (∀ e : F, (c e).1 = w.1 e) ∧ time c ∘ showAt w ∈ sorted D (lens w)}

theorem scene_meas (m : ∀ j, MeasurableSet (D j)) (w : Report F J) :
    MeasurableSet (scene D w) := by
  have h : Measurable fun c : Layer => time c ∘ showAt w := by
    apply Measurable.of_eval
    intro a
    simp only [comp_apply,time]
    fun_prop
  have k : Measurable fun c : Layer => ∀ e : F, (c e).1 = w.1 e :=
    Measurable.forall fun e : F => Measurable.eq (by fun_prop) measurable_const
  exact k.setOf.inter ((measurable_sorted m _).preimage h)

def massOf (s : ℝ) (D : J → Set unitInterval) (w : Report F J) :=
  (∏ e : F, (poissonMeasure (rate s)).real {w.1 e}) *
    ∏ j, volume.real (D j) ^ lens w j / (lens w j).factorial

theorem Sound.mass (h : Sound w) (m : ∀ j, MeasurableSet (D j)) (s : ℝ) :
    (layerLaw s).real (scene D w) = massOf s D w := by
  let T := {x : Edge → ℕ | ∀ e : F, x e = w.1 e}
  let A := (fun x : Tick → unitInterval => x ∘ showAt w) ⁻¹' sorted D (lens w)
  have k : (countsLaw s).real T = (∏ e : F, (poissonMeasure (rate s)).real {w.1 e}) :=
    finite_eval _ F (fun e => {w.1 e}) fun e => measurableSet_singleton _
  have e : assemble ⁻¹' scene D w = T ×ˢ A := rfl
  rw [← (measure_assemble s).measureReal_preimage (scene_meas m w).nullMeasurableSet,
    e,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,← measureReal_def,
    ← measureReal_def,k]
  have g : marksLaw.real A = (iid _).real (sorted D (lens w)) :=
    (extract h.inj).measureReal_preimage (measurable_sorted m _).nullMeasurableSet
  rw [g,order_mass m]
  rfl


omit [Fintype J] in
theorem Sound.eq_iff (h : Sound w) (d : Pairwise (onFun Disjoint D))
    (a : Injective (time c)) :
    tell F D c = w ↔ c ∈ scene D w := by
  constructor
  · rintro rfl
    refine ⟨fun _ => rfl,fun p => ?_,fun j _ _ k => ?_⟩
    · exact (portion_mem.mp (List.get_mem (portion (D p.1) F c) p.2)).2
    exact (List.pairwise_iff_get.mp (portion_order a (D j) F)) _ _ k
  rintro ⟨k,m,t⟩
  have f (e : Tick) : e ∈ word F c ↔ live F w.1 e := by
    rw [mem_word]
    constructor
    · rintro ⟨b,l⟩
      exact ⟨⟨e.1,b⟩,rfl,k ⟨_,b⟩ ▸ l⟩
    rintro ⟨u,g,l⟩
    rw [← g,k]
    exact ⟨u.property,l⟩
  apply Prod.ext (funext k)
  funext j
  have o (j) (z) (e : z ∈ w.2 j) : time c z ∈ D j := by
    obtain ⟨i,rfl⟩ := List.get_of_mem e
    exact m ⟨j,i⟩
  have b (z) : z ∈ w.2 j ↔ z ∈ portion (D j) F c := by
    rw [portion_mem,f,h.complete]
    refine ⟨fun e => ⟨⟨j,e⟩,o j z e⟩,?_⟩
    rintro ⟨⟨l,u⟩,v⟩
    obtain rfl : j = l := by_contra fun ne => Set.disjoint_left.mp (d ne) v (o _ _ u)
    exact u
  exact (List.Perm.eq_of_pairwise (fun _ _ _ _ u v => (lt_asymm u v).elim)
    (show List.Pairwise (fun u v => time c u < time c v) (w.2 j) from
      List.pairwise_iff_get.mpr fun _ _ e => t j e) (portion_order a _ _)
    ((List.perm_ext_iff_of_nodup (h.noDup j) (List.Nodup.filter _ (nodup_word F c))).mpr b)).symm

theorem Sound.law (h : Sound w) (m : ∀ j, MeasurableSet (D j))
    (d : Pairwise (onFun Disjoint D)) (s : ℝ) :
    (layerLaw s).real {c | tell F D c = w} = massOf s D w := by
  have e : {c | tell F D c = w} =ᵐ[layerLaw s] scene D w := by
    filter_upwards [no_ties s] with c a
    exact h.eq_iff d a
  rw [measureReal_def,measure_congr e,← measureReal_def,h.mass m s]


end Named
end Cuts
end Slots
end Toth
