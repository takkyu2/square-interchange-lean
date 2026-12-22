module

public import Toth.SlotLabels
public import Toth.Strings

/-! The exact law of the ordered subwords obtained by cutting a slab into time classes. -/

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

theorem recover (f : places v → Tick) (a : Injective f)
    (m : ∀ t, t ∈ word F c ↔ ∃ p, f p = t) (b : ∀ p, (f p).1 = (bond v p).val)
    (o : time c ∘ f ∈ sorted D (sizes v)) : c ∈ shows D v := by
  have l (e : F) (z : fiber v e) : (f z).1 = e.val := by rw [b,z.property]
  let g (e : F) (z : fiber v e) : Fin (c e).1 :=
    ⟨(f z).2,by rw [← l e z]; exact (mem_word.mp ((m _).mpr ⟨z,rfl⟩)).2⟩
  have h (e : F) : Bijective (g e) := by
    constructor
    · intro z w h
      exact Subtype.ext (a (Prod.ext ((l _ z).trans (l _ w).symm) (congrArg Fin.val h)))
    intro i
    obtain ⟨p,h⟩ := (m (e.val,i.val)).mp (mem_word.mpr ⟨e.property,i.isLt⟩)
    have he : bond v p = e := Subtype.ext ((b p).symm.trans (congrArg Prod.fst h))
    exact ⟨⟨p,he⟩,Fin.ext (congrArg Prod.snd h)⟩
  have t : tallies v c := by
    intro e
    have hh := Fintype.card_congr (Equiv.ofBijective (g e) (h e))
    rw [Fintype.card_fin] at hh
    exact hh.symm
  let σ : Labels v := fun e => (Equiv.ofBijective (g e) (h e)).trans (finCongr (t e))
  have eq : assign σ = f := by
    funext p
    exact Prod.ext (b _).symm rfl
  exact mem_iUnion.mpr ⟨σ,t,by rwa [eq]⟩

def portion (D : Set unitInterval) (F : Finset Edge) (c : Layer) :=
  (word F c).filter fun t => decide (time c t ∈ D)

omit [Fintype J] in
theorem portion_mem {t : Tick} {U : Set unitInterval} :
    t ∈ portion U F c ↔ t ∈ word F c ∧ time c t ∈ U := by
  simp only [portion,List.mem_filter,decide_eq_true_eq]

def observe (D : J → Set unitInterval) (F : Finset Edge) (c : Layer) (j : J) : List F :=
  (portion (D j) F c).attach.map fun t =>
    ⟨t.val.1,(mem_word.mp (portion_mem.mp t.property).1).1⟩

omit [Fintype J] in
theorem observe_val (D : J → Set unitInterval) (F : Finset Edge) (c : Layer) (j : J) :
    (observe D F c j).map Subtype.val = (portion (D j) F c).map Prod.fst := by
  unfold observe
  rw [List.map_map]
  exact List.attach_map_val (l := portion (D j) F c) (f := Prod.fst)

omit [Fintype J] in
theorem portion_order (h : Injective (time c)) (U : Set unitInterval) (F : Finset Edge) :
    (portion U F c).Pairwise (fun t u => time c t < time c u) :=
  List.Pairwise.filter _ ((strict_order h (nodup_word _ _)).mp (pairwise_word _ _))

theorem readout (hd : Pairwise (onFun Disjoint D)) (hc : Injective (time c))
    (h : c ∈ shows D v) : observe D F c = v := by
  obtain ⟨σ,h⟩ := mem_iUnion.mp h
  funext j
  have perm := (List.perm_ext_iff_of_nodup (line_nodup σ j)
    (List.Nodup.filter _ (nodup_word F c))).mpr
      fun t => (line_mem hd h j t).trans (portion_mem (U := D j)).symm
  have e := List.Perm.eq_of_pairwise (fun _ _ _ _ u w => (lt_asymm u w).elim)
    (line_order h j) (portion_order hc _ _) perm
  have val : (observe D F c j).map Subtype.val = (v j).map Subtype.val := by
    rw [observe_val,← e,line,List.map_ofFn]
    exact (List.map_ofFn (g := Subtype.val) (f := (v j).get)).symm.trans
      (by rw [List.ofFn_get])
  apply List.ext_getElem
  · simpa using congrArg List.length val
  intro i hi _
  have k := List.getElem_of_eq val (i := i) (by simpa)
  rw [List.getElem_map,List.getElem_map] at k
  exact Subtype.ext k


theorem readout_iff (hd : Pairwise (onFun Disjoint D)) (ha : ∀ x, ∃ j, x ∈ D j)
    (hc : Injective (time c)) : observe D F c = v ↔ c ∈ shows D v := by
  refine ⟨?_,readout hd hc⟩
  intro e
  have h (j) : (v j).map Subtype.val = (portion (D j) F c).map Prod.fst := by
    rw [← e,observe_val]
  have len (j) : sizes v j = (portion (D j) F c).length := by
    simpa [sizes] using congrArg List.length (h j)
  let f (p : places v) := (portion (D p.1) F c).get (Fin.cast (len p.1) p.2)
  have d (p) : f p ∈ word F c ∧ time c (f p) ∈ D p.1 :=
    portion_mem.mp (List.get_mem _ _)
  have r (j) : StrictMono (row (time c ∘ f) j) :=
    fun _ _ l => (List.pairwise_iff_get.mp (portion_order hc (D j) F)) _ _ l
  apply recover f _ _ _ ⟨fun p => (d p).2,r⟩
  · rintro ⟨j,i⟩ ⟨k,l⟩ a
    have eq : j = k := by
      by_contra ne
      have b := (d ⟨j,i⟩).2
      rw [a] at b
      exact Set.disjoint_left.mp (hd ne) b (d ⟨k,l⟩).2
    subst k
    rw [(r j).injective (show row (time c ∘ f) j i = row (time c ∘ f) j l from
      congrArg (time c) a)]
  · intro t
    refine ⟨fun ht => ?_,by rintro ⟨p,rfl⟩; exact (d p).1⟩
    obtain ⟨j,hj⟩ := ha (time c t)
    obtain ⟨i,hi⟩ := List.get_of_mem (portion_mem.mpr ⟨ht,hj⟩)
    exact ⟨⟨j,Fin.cast (len j).symm i⟩,hi⟩
  rintro ⟨j,i⟩
  have k := List.getElem_of_eq (h j) (i := i.val) (by rw [List.length_map]; exact i.isLt)
  rw [List.getElem_map,List.getElem_map] at k
  exact k.symm

theorem subword_law (m : ∀ j, MeasurableSet (D j)) (hd : Pairwise (onFun Disjoint D))
    (ha : ∀ x, ∃ j, x ∈ D j) (s : ℝ) (v : J → List F) :
    layerLaw s {c | observe D F c = v} = ENNReal.ofReal (exp (-(rate s:ℝ))^F.card) *
      ∏ j, Panel.price ((rate s:ℝ) * volume.real (D j)) (v j) := by
  have e : {c | observe D F c = v} =ᵐ[layerLaw s] shows D v := by
    filter_upwards [no_ties s] with c hc
    exact readout_iff hd ha hc
  rw [measure_congr e,← ofReal_measureReal (μ := layerLaw s),shows_mass m hd,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_prod_of_nonneg (by
      intro j _
      exact div_nonneg (pow_nonneg (mul_nonneg (by positivity) measureReal_nonneg) _)
        (by positivity))]
  rfl

end Cuts
end Slots
end Toth
