module

public import Toth.Orbits
public import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! Resampling arbitrary sets of edges and approximating measurable events by finite supports. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


def pick {I X : Type*} (J : Set I) (z : (I → X) × (I → X)) (i : I) : X :=
  if i ∈ J then z.2 i else z.1 i

theorem measure_pick {I X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (J : Set I) :
    let ν := Measure.infinitePi fun _ : I => μ
    MeasurePreserving (pick J) (ν.prod ν) ν := by
  intro ν
  have mp : Measurable (pick (X := X) J) := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i ∈ J
    · simp only [pick,hi,↓reduceIte]
      exact (measurable_pi_apply i).comp measurable_snd
    simp only [pick,hi,↓reduceIte]
    exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨mp,Measure.eq_infinitePi _ ?_⟩
  intro F U hu
  have eq : pick J ⁻¹' (F : Set I).pi U =
      ((↑(F.filter (· ∉ J)) : Set I).pi U) ×ˢ ((↑(F.filter (· ∈ J)) : Set I).pi U) := by
    ext z
    simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,mem_prod,Finset.mem_filter,pick]
    constructor
    · intro h
      exact ⟨fun i hi => by simpa [hi.2] using h i hi.1,fun i hi => by simpa [hi.2] using h i hi.1⟩
    rintro ⟨h,k⟩ i hi
    split
    next hy => exact k i ⟨hi,hy⟩
    next hn => exact h i ⟨hi,hn⟩
  rw [Measure.map_apply mp ((measurableSet_pi (Finset.countable_toSet F)).mpr
    (.inl fun i _ => hu i)),eq,Measure.prod_prod]
  unfold ν
  rw [Measure.infinitePi_pi _ (fun i _ => hu i),Measure.infinitePi_pi _ (fun i _ => hu i),
    mul_comm]
  exact F.prod_filter_mul_prod_filter_not (· ∈ J) _

def replace (J : Set Edge) (ω ζ : Sample) (i : ℕ) (e : Edge) :=
  if e ∈ J then ζ i e else ω i e

abbrev pairLaw (s : ℝ) := (law s).prod (law s)

theorem measure_replace (s : ℝ) (J : Set Edge) :
    MeasurePreserving (Function.uncurry (replace J)) (pairLaw s) (law s) := by
  let e := MeasurableEquiv.curry ℕ Edge Clock
  let ν := Measure.infinitePi fun _ : ℕ × Edge => clockLaw s
  have h₁ : MeasurePreserving e.symm (law s) ν :=
    ⟨e.symm.measurable,Measure.infinitePi_map_curry_symm (fun _ _ => clockLaw s)⟩
  have h₂ : MeasurePreserving e ν (law s) :=
    ⟨e.measurable,Measure.infinitePi_map_curry (fun _ _ => clockLaw s)⟩
  exact h₂.comp ((measure_pick (clockLaw s) (Prod.snd ⁻¹' J)).comp (h₁.prod h₁))

def OnEdges {X : Type*} (J : Finset Edge) (f : Sample → X) : Prop :=
  ∀ ω ζ, (∀ i, ∀ e ∈ J, ω i e = ζ i e) → f ω = f ζ

def cylinders := {D : Set Sample | MeasurableSet D ∧ ∃ J, OnEdges J (· ∈ D)}

theorem cylinders_univ : univ ∈ cylinders :=
  ⟨MeasurableSet.univ,∅,fun _ _ _ => rfl⟩

theorem cylinders_ring : IsSetRing cylinders := by
  refine ⟨⟨MeasurableSet.empty,∅,fun _ _ _ => rfl⟩,?_,?_⟩
  · rintro A B ⟨ha,J,h⟩ ⟨hb,K,k⟩
    refine ⟨ha.union hb,J ∪ K,fun ω ζ e => ?_⟩
    simp only [mem_union]
    exact congrArg₂ Or (h ω ζ (fun i u hu => e _ _ (Finset.mem_union_left _ hu)))
      (k ω ζ (fun i u hu => e _ _ (Finset.mem_union_right _ hu)))
  · rintro A B ⟨ha,J,h⟩ ⟨hb,K,k⟩
    refine ⟨ha.diff hb,J ∪ K,fun ω ζ e => ?_⟩
    exact congrArg₂ (fun p q : Prop => p ∧ ¬ q)
      (h ω ζ (fun i u hu => e _ _ (Finset.mem_union_left _ hu)))
      (k ω ζ (fun i u hu => e _ _ (Finset.mem_union_right _ hu)))

theorem cylinders_generate :
    (inferInstance : MeasurableSpace Sample) = MeasurableSpace.generateFrom cylinders := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ h => h.1)
  apply iSup_le
  intro i
  apply Measurable.comap_le
  refine @Measurable.of_eval Sample Edge (fun _ => Clock) (MeasurableSpace.generateFrom cylinders) _ (fun ω => ω i) fun e => ?_
  intro D hD
  refine MeasurableSpace.measurableSet_generateFrom
    ⟨hD.preimage ((measurable_pi_apply e).comp (measurable_pi_apply i)),{e},?_⟩
  intro ω ζ h
  exact congrArg (· ∈ D) (h i e (Finset.mem_singleton_self _))

theorem cylinder_approx (s : ℝ) {D : Set Sample} (hd : MeasurableSet D) {ε : ℝ} (he : 0 < ε) :
    ∃ A ∈ cylinders, (law s).real (symmDiff A D) < ε := by
  have hu : ∃ H : Set (Set Sample), H.Countable ∧ H ⊆ cylinders ∧ law s (⋃₀ H)ᶜ = 0 :=
    ⟨{univ},countable_singleton _,singleton_subset_iff.mpr cylinders_univ,by simp⟩
  obtain ⟨A,ha,g⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    cylinders_ring hu cylinders_generate hd (ENNReal.ofReal_pos.mpr he)
  refine ⟨A,ha,?_⟩
  rwa [measureReal_def,← ENNReal.toReal_ofReal he.le,
    ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top]

theorem coupling_approx (s : ℝ) {D : Set Sample} (hd : MeasurableSet D) {ε : ℝ} (he : 0 < ε) :
    ∃ J : Finset Edge, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {f g : Ω → Sample}, MeasurePreserving f μ (law s) → MeasurePreserving g μ (law s) →
      (∀ ω i, ∀ e ∈ J, f ω i e = g ω i e) →
      μ.real {ω | f ω ∈ D ∧ g ω ∉ D} < ε := by
  obtain ⟨A,⟨ha,J,h⟩,p⟩ := cylinder_approx s hd (half_pos he)
  refine ⟨J,?_⟩
  intro Ω _ μ _ f g hf hg e
  have le : {ω | f ω ∈ D ∧ g ω ∉ D} ⊆ (f ⁻¹' symmDiff A D) ∪ (g ⁻¹' symmDiff A D) := by
    rintro ω ⟨hu,hv⟩
    have eq := h (f ω) (g ω) (e ω)
    simp only [mem_union,mem_preimage,mem_symmDiff]
    by_cases hh : f ω ∈ A
    · exact .inr (.inl ⟨Eq.mp eq hh,hv⟩)
    exact .inl (.inr ⟨hu,hh⟩)
  have hm := (ha.symmDiff hd).nullMeasurableSet (μ := law s)
  apply lt_of_le_of_lt ((measureReal_mono le).trans (measureReal_union_le _ _))
  rw [hf.measureReal_preimage hm,hg.measureReal_preimage hm]
  linarith


theorem real_mono_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A B : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ B) :
    μ.real A ≤ μ.real B :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

theorem real_split {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A B C : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ B ∨ ω ∈ C) :
    μ.real A ≤ μ.real B + μ.real C :=
  (real_mono_ae (B := B ∪ C) h).trans (measureReal_union_le _ _)

def edgeMove (v : Site) (J : Finset Edge) : Finset Edge := J.image (edgeShift v)

theorem separate_edges (J K : Finset Edge) :
    ∃ v, Disjoint J (edgeMove v K) := by
  obtain ⟨v,hv⟩ := ((J ×ˢ K).finite_toSet.image (fun p => p.1.1 - p.2.1)).exists_notMem
  refine ⟨v,Finset.disjoint_left.mpr ?_⟩
  intro e he h
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
  apply hv
  refine ⟨(edgeShift v a,a),Finset.mem_product.mpr ⟨he,ha⟩,?_⟩
  exact add_sub_cancel_left a.1 v

theorem ergodic_event (s : ℝ) {D : Set Sample} (hd : MeasurableSet D)
    (hp : 0 < (law s).real D)
    (inv : ∀ v, ∀ᵐ ω ∂law s, shift v ω ∈ D ↔ ω ∈ D) :
    ∀ᵐ ω ∂law s, ω ∈ D := by
  rw [ae_iff]
  change law s Dᶜ = 0
  rw [← measureReal_eq_zero_iff (measure_ne_top _ _)]
  by_contra hn
  have h : 0 < (law s).real D * (law s).real Dᶜ :=
    mul_pos hp (lt_of_le_of_ne measureReal_nonneg (Ne.symm hn))
  obtain ⟨J,hJ⟩ := coupling_approx s hd (half_pos h)
  obtain ⟨v,hv⟩ := separate_edges J J
  let g := Function.uncurry (replace (J : Set Edge)ᶜ)
  have mg : MeasurePreserving g (pairLaw s) (law s) := measure_replace s _
  have mf : MeasurePreserving Prod.fst (pairLaw s) (law s) := measurePreserving_fst
  have mk : MeasurePreserving Prod.snd (pairLaw s) (law s) := measurePreserving_snd
  have a := hJ mf mg (by intro z i e he; simp [g,Function.uncurry,replace,he])
  have b := hJ ((measure_shift s v).comp mg) ((measure_shift s v).comp mk) (by
    intro z i e he
    have ho : edgeShift v e ∉ J := fun hh =>
      Finset.disjoint_left.mp hv hh (Finset.mem_image_of_mem _ he)
    simp [g,Function.uncurry,shift,pull,replace,ho])
  have le : (pairLaw s).real (D ×ˢ Dᶜ) ≤
      (pairLaw s).real {z | z.1 ∈ D ∧ g z ∉ D} +
      (pairLaw s).real {z | shift v (g z) ∈ D ∧ shift v z.2 ∉ D} := by
    refine real_split ?_
    filter_upwards [mg.quasiMeasurePreserving.ae (inv v),
      mk.quasiMeasurePreserving.ae (inv v)] with z hg hz
    rintro ⟨h₁,h₂⟩
    by_cases he : g z ∈ D
    · exact .inr ⟨hg.mpr he,fun h => h₂ (hz.mp h)⟩
    exact .inl ⟨h₁,he⟩
  rw [measureReal_prod_prod] at le
  exact (le.trans_lt (add_lt_add a b)).ne (add_halves _).symm

theorem translated_infinite {v : Site} {ω : Sample} (s : ℝ)
    (h : ∀ i, Regular (shift v ω i)) (x : Site) :
    InfiniteAt (plane s (shift v ω)) x ↔ InfiniteAt (plane s ω) (x+v) :=
  forall_congr' fun i => not_congr (by rw [← translated_iterate h,add_left_inj])

theorem somewhere (s : ℝ) (hs : 0 < s) (ht : 0 < theta s) :
    ∀ᵐ ω ∂law s, ∃ x, InfiniteAt (plane s ω) x := by
  have me : MeasurableSet {ω | ∃ x, InfiniteAt (plane s ω) x} :=
    (Measurable.exists (measurable_inf (measurable_plane s))).setOf
  apply ergodic_event s me (ht.trans_le (measureReal_mono fun _ h => ⟨0,h⟩))
  intro v
  filter_upwards [(measure_shift s v).quasiMeasurePreserving.ae (ae_regular s hs)] with ω h
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x+v,(translated_infinite s h x).mp hx⟩
  rintro ⟨x,hx⟩
  exact ⟨x-v,(translated_infinite s h _).mpr (by rwa [sub_add_cancel])⟩

theorem translated_reps {v : Site} {ω : Sample} (s : ℝ)
    (h : ∀ i, Regular (shift v ω i)) {A : Finset Site}
    (ha : Reps (plane s (shift v ω)) A) :
    Reps (plane s ω) (moveSet v A) := by
  constructor
  · intro x hx
    obtain ⟨a,he,rfl⟩ := Finset.mem_image.mp hx
    exact (translated_infinite s h a).mp (ha.live a he)
  · intro x hx y hy hxy
    obtain ⟨a,he,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hf,rfl⟩ := Finset.mem_image.mp hy
    rw [ha.unique a he b hf ((translated_reach s h a b).mpr hxy)]
  · intro x hx
    have hh := (translated_infinite s h (x-v)).mpr (by rwa [sub_add_cancel])
    obtain ⟨a,he,hab⟩ := ha.covers _ hh
    refine ⟨a+v,Finset.mem_image_of_mem _ he,?_⟩
    simpa only [sub_add_cancel] using hab.imp
      (translated_reach s h _ _).mp (translated_reach s h _ _).mp

end Toth
