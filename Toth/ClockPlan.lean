module

public import Toth.CompleteChange
public import Toth.Refresh

/-! A local kernel on clock records. Marks are only inspected after the clock operation is planned. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

abbrev Kernel := Sample × Sample → ℝ≥0∞
abbrev JointDraw := World × Sample

def draft (s t : ℝ) := (joint s t).prod (law s)

instance (s t : ℝ) : IsProbabilityMeasure (draft s t) := by unfold draft; infer_instance

def fresh (J : Finset Edge) (z : JointDraw) : JointDraw :=
  ((replace J z.1.1 z.2,z.1.2),replace J z.2 z.1.1)

def result (J : Finset Edge) (z : JointDraw) : Pair := (z.1,(fresh J z).1)

theorem fresh_mp (s t : ℝ) (J : Finset Edge) :
    MeasurePreserving (fresh J) (draft s t) (draft s t) :=
  Refresh.retain (ν := fieldLaw t) (Refresh.swap_mp s J)

theorem fresh_meas (J : Finset Edge) : Measurable (fresh J) := (fresh_mp 1 1 J).measurable

theorem result_meas (J : Finset Edge) : Measurable (result J) :=
  measurable_fst.prodMk (measurable_fst.comp (fresh_meas J))

def dark (W : Finset Site) : Set Mask := {ξ | ∀ x ∈ W, ξ x = false}

theorem dark_meas (W : Finset Site) : MeasurableSet (dark W) :=
  (Measurable.forall fun x => measurable_const.imp ((measurable_pi_apply x).eq_const false)).setOf

def keep (W : Finset Site) (K : Kernel) (z : JointDraw) : ℝ≥0∞ :=
  if z.1.2 ∈ dark W then K (z.1.1,z.2) else 0

def row (s : ℝ) (K : Kernel) (ω : Sample) := ∫⁻ ζ, K (ω,ζ) ∂law s

def fraction (s : ℝ) (W : Finset Site) (K : Kernel) (w : World) :=
  if w.2 ∈ dark W then row s K w.1 else 0

def success (s t : ℝ) (J : Finset Edge) (W : Finset Site) (K : Kernel) :=
  ((draft s t).withDensity (keep W K)).map (result J)

variable {s t B : ℝ} {J A : Finset Edge} {W : Finset Site} {K G : Kernel}

theorem row_meas (s : ℝ) (m : Measurable K) : Measurable (row s K) :=
  m.lintegral_prod_right'

theorem fraction_meas (s : ℝ) (W : Finset Site) (m : Measurable K) :
    Measurable (fraction s W K) :=
  Measurable.ite ((dark_meas W).preimage measurable_snd) ((row_meas s m).comp measurable_fst)
    measurable_const

theorem keep_meas (W : Finset Site) (m : Measurable K) : Measurable (keep W K) :=
  Measurable.ite ((dark_meas W).preimage (measurable_snd.comp measurable_fst))
    (m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) measurable_const

theorem first_marginal (s t : ℝ) (W : Finset Site) (m : Measurable K) :
    ((draft s t).withDensity (keep W K)).map Prod.fst = (joint s t).withDensity (fraction s W K) := by
  rw [draft,Refresh.project_density _ _ (keep_meas W m)]
  congr 1
  funext w
  by_cases e : w.2 ∈ dark W <;> simp [keep,fraction,row,e]

def Internal (J : Finset Edge) (K : Kernel) :=
  (∀ ζ, OnEdges J fun ω => K (ω,ζ)) ∧
  (∀ ω, OnEdges J fun ζ => K (ω,ζ))

theorem second_marginal (s t : ℝ) (W : Finset Site) (m : Measurable G)
    (h : ∀ z, K z = G (Refresh.swap J z)) :
    (success s t J W K).map Prod.snd = (joint s t).withDensity (fraction s W G) := by
  have v : ∀ z, keep W K z = keep W G (fresh J z) := by
    rintro ⟨⟨ω,ξ⟩,ζ⟩
    have e := h (ω,ζ)
    by_cases u : ξ ∈ dark W <;> simp [keep,fresh,e,u,Refresh.swap]
  have l := Refresh.change_density (fresh_mp s t J) (keep_meas W m) v
  have e : Prod.snd ∘ result J = Prod.fst ∘ fresh J := rfl
  rw [success,Measure.map_map measurable_snd (result_meas J),e,
    ← Measure.map_map measurable_fst (fresh_meas J),l,first_marginal s t W m]

theorem activated_mp (s t : ℝ) :
    MeasurePreserving (fun z : JointDraw => (z.1.1,z.2)) (draft s t) (pairLaw s) :=
  (show MeasurePreserving Prod.fst (joint s t) (law s) from measurePreserving_fst).prod
    (MeasurePreserving.id (law s))

theorem separated {R : ℕ} (sub : J ⊆ A) (r : ∀ e ∈ A, e.1 ∈ square R) (v : Site) (hv : v ∉ square (2*R))
    (z : JointDraw) (i : ℕ) (e : Edge) (he : e ∈ A) :
    (translate v (result J z).1).1 i e = (translate v (result J z).2).1 i e := by
  have h : edgeShift v e ∉ J := by
    intro b
    have p := r e he
    have q : e.1 + v ∈ square R := r _ (sub b)
    simp only [square,Finset.mem_product,Finset.mem_Icc,Prod.fst_add,Prod.snd_add] at p q hv
    omega
  change z.1.1 i (edgeShift v e) = replace J z.1.1 z.2 i (edgeShift v e)
  simp [replace,h]

theorem fraction_fixed {R : ℕ} (sub : J ⊆ A) (r : ∀ e ∈ A, e.1 ∈ square R)
    (h : ∀ ζ, OnEdges A fun ω => K (ω,ζ)) (s : ℝ) (W : Finset Site)
    (v : Site) (hv : v ∉ square (2*R)) (z : JointDraw) :
    fraction s W K (translate v (result J z).1) =
    fraction s W K (translate v (result J z).2) := by
  have e : row s K (translate v (result J z).1).1 =
      row s K (translate v (result J z).2).1 :=
    lintegral_congr fun ζ => h ζ _ _ (separated sub r v hv z)
  rw [fraction,fraction,e]
  by_cases u : draw v z.1.2 ∈ dark W <;> simp [result,fresh,translate,u]

def Implements (s : ℝ) (x y : Site) (J : Finset Edge) (W : Finset Site)
    (K : Kernel) : Prop :=
  ∀ᵐ z ∂pairLaw s, K z ≠ 0 → ∀ ξ ∈ dark W, ∀ a,
    point (plane s (replace J z.1 z.2)) ξ a true =
    point (switched (plane s z.1) x y) ξ a true

structure Plan (s : ℝ) (x y : Site) (J : Finset Edge) (W : Finset Site)
    (K : Kernel) (B : ℝ) : Prop where
  internal : Internal J K
  measurable : Measurable K
  cap : ∀ ω, row s K ω ≤ 1
  large : 1 ≤ B
  density : ∀ ω, row s (K ∘ Prod.swap) ω ≤ ENNReal.ofReal B
  xy : x ∈ W ∧ y ∈ W
  effect : Implements s x y J W K

/-- A refresh may depend on an unchanged collar. The two kernels are related by swapping
only the refreshed coordinates between independent copies. -/
structure GivenPlan (s : ℝ) (x y : Site) (A J : Finset Edge) (W : Finset Site)
    (K G : Kernel) (B : ℝ) : Prop where
  subset : J ⊆ A
  left : ∀ ζ, OnEdges A fun ω => K (ω,ζ)
  right : ∀ ζ, OnEdges A fun ω => G (ω,ζ)
  flip : ∀ z, K z = G (Refresh.swap J z)
  measurable : Measurable K
  opposite : Measurable G
  cap : ∀ ω, row s K ω ≤ 1
  large : 1 ≤ B
  density : ∀ ω, row s G ω ≤ ENNReal.ofReal B
  xy : x ∈ W ∧ y ∈ W
  effect : Implements s x y J W K

theorem Plan.given {x y : Site} (a : Plan s x y J W K B) :
    GivenPlan s x y J J W K (K ∘ Prod.swap) B := by
  refine ⟨Finset.Subset.refl J,a.internal.1,a.internal.2,?_,a.measurable,
    a.measurable.comp measurable_swap,a.cap,a.large,a.density,a.xy,a.effect⟩
  rintro ⟨ω,ζ⟩
  refine (a.internal.1 ζ ω (replace J ζ ω) (by intro i e he;simp [replace,he])).trans ?_
  exact a.internal.2 (replace J ζ ω) ζ (replace J ω ζ) (by intro i e he;simp [replace,he])

theorem GivenPlan.part {x y : Site} (a : GivenPlan s x y A J W K G B) (t : ℝ) {R : ℕ}
    (r : ∀ e ∈ A, e.1 ∈ square R) :
    PartChange s t x y (success s t J W K) (fraction s W K) (fraction s W G)
      (2*R) B := by
  have m := fraction_meas s W a.measurable
  have n := fraction_meas s W a.opposite
  refine ⟨?_,second_marginal _ _ _ a.opposite a.flip,m,n,?_,a.large,?_,?_,?_⟩
  · rw [success,Measure.map_map measurable_fst (result_meas _)]
    exact first_marginal s t W a.measurable
  · intro w
    unfold fraction
    split
    · exact a.cap _
    simp
  · intro w
    unfold fraction
    split
    · exact a.density _
    simp
  · apply (ae_map_iff (result_meas J).aemeasurable (matches_meas s x y)).mpr
    apply (ae_withDensity_iff (keep_meas W a.measurable)).mpr
    filter_upwards [(activated_mp s t).quasiMeasurePreserving.ae a.effect] with z h
    intro e
    have d : z.1.2 ∈ dark W := by by_contra b; simp [keep,b] at e
    have u : K (z.1.1,z.2) ≠ 0 := by simpa [keep,d] using e
    exact ⟨d x a.xy.1,d y a.xy.2,h u _ d⟩
  intro v hv
  let f := fun (P : World → ℝ≥0∞) (z : Pair) => P (translate v z.1) = P (translate v z.2)
  have l {P : World → ℝ≥0∞} (h : Measurable P) : Measurable (f P) :=
    measurableSet_setOfPred.mp (measurableSet_eq_fun
      ((h.comp (measure_translate s t v).measurable).comp measurable_fst)
      ((h.comp (measure_translate s t v).measurable).comp measurable_snd))
  apply (ae_map_iff (result_meas J).aemeasurable ((l m).and (l n)).setOf).mpr
  exact ae_of_all _ fun z => ⟨fraction_fixed a.subset r a.left s W v hv z,
    fraction_fixed (K := G) a.subset r a.right s W v hv z⟩

theorem mark_risk (ht : 1 ≤ t) (W : Finset Site) :
    fieldLaw t (dark W)ᶜ ≤ ENNReal.ofReal (W.card * t⁻¹) := by
  have h (x : Site) : fieldLaw t {ξ | ξ x = true} = ENNReal.ofReal t⁻¹ := by
    have e := (measurePreserving_eval_infinitePi (fun _ : Site => coin t) x).measureReal_preimage
      (measurableSet_singleton true).nullMeasurableSet
    have k : (fieldLaw t).real {ξ | ξ x = true} = t⁻¹ := e.trans (coin_prob ht true)
    rw [← k,ofReal_measureReal]
  have e : (dark W)ᶜ = ⋃ x ∈ W, {ξ : Mask | ξ x = true} := by
    ext
    simp [dark]
  rw [e]
  apply (measure_biUnion_finset_le _ _).trans
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  simp [h,ENNReal.ofReal_mul (Nat.cast_nonneg _)]

theorem missing (s : ℝ) (ht : 1 ≤ t) (J : Finset Edge) (W : Finset Site)
    (m : Measurable K) (h : ∀ ω, row s K ω ≤ 1) :
    (∫⁻ z, K z ∂pairLaw s) ≤ success s t J W K Set.univ + ENNReal.ofReal (W.card * t⁻¹) := by
  let E : Set World := Prod.snd ⁻¹' (dark W)ᶜ
  have he : MeasurableSet E := (dark_meas W).compl.preimage measurable_snd
  have mf : MeasurePreserving Prod.fst (joint s t) (law s) := measurePreserving_fst
  have ms : MeasurePreserving Prod.snd (joint s t) (fieldLaw t) := measurePreserving_snd
  have bound : joint s t E ≤ ENNReal.ofReal (W.card * t⁻¹) :=
    (ms.measure_preimage (dark_meas W).compl.nullMeasurableSet).le.trans (mark_risk ht W)
  have e : (∫⁻ w, fraction s W K w ∂joint s t) = success s t J W K Set.univ := by
    have a := first_marginal s t W m
    rw [success,Measure.map_apply (result_meas J) MeasurableSet.univ,preimage_univ,
      ← preimage_univ (f := (Prod.fst : JointDraw → World)),
      ← Measure.map_apply measurable_fst MeasurableSet.univ,a,withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ]
  have p (w : World) : row s K w.1 ≤ fraction s W K w + E.indicator 1 w := by
    by_cases b : w.2 ∈ dark W
    · simp [fraction,b]
    simpa [fraction,b,indicator,E] using h w.1
  rw [pairLaw,lintegral_prod _ m.aemeasurable]
  change (∫⁻ ω, row s K ω ∂law s) ≤ _
  rw [← mf.lintegral_comp (row_meas s m)]
  apply (lintegral_mono p).trans
  rw [lintegral_add_left (fraction_meas s W m),lintegral_indicator_one he,e]
  exact add_le_add le_rfl bound

theorem GivenPlan.realize {x y : Site} (a : GivenPlan s x y A J W K G B) (ht : 1 ≤ t) {R : ℕ}
    (r : ∀ e ∈ A, e.1 ∈ square R) {e δ : ℝ}
    (p : 0 ≤ δ) (mass : 1 ≤ (∫⁻ z, K z ∂pairLaw s) + ENNReal.ofReal δ)
    (err : W.card * t⁻¹ + δ ≤ e^2)
    (cost : (2*(2*R:ℕ)+1 : ℝ)*B*Real.sqrt t⁻¹ ≤ e) : Realizes s t x y e := by
  refine (a.part t r).realize (mass.trans ?_) cost
  apply (add_le_add (missing s ht J W a.measurable a.cap) le_rfl).trans
  have h := zero_lt_one.trans_le ht
  rw [add_assoc,← ENNReal.ofReal_add (by positivity) p]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal err)

theorem Plan.realize {x y : Site} (a : Plan s x y J W K B) (ht : 1 ≤ t) {R : ℕ}
    (r : ∀ e ∈ J, e.1 ∈ square R) {e δ : ℝ}
    (p : 0 ≤ δ) (mass : 1 ≤ (∫⁻ z, K z ∂pairLaw s) + ENNReal.ofReal δ)
    (err : W.card * t⁻¹ + δ ≤ e^2)
    (cost : (2*(2*R:ℕ)+1 : ℝ)*B*Real.sqrt t⁻¹ ≤ e) : Realizes s t x y e :=
  a.given.realize ht r p mass err cost

end Marks
end Toth
