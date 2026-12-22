module

public import Toth.ClockTimes
public import Toth.Stabilization

/-! Nonsingular one-coordinate modifications in infinite products. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Insertion

open Function

variable {I X A : Type*} [MeasurableSpace X] [MeasurableSpace A] [DecidableEq I]
  (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure A) [IsProbabilityMeasure ν]

theorem resample (i : I) :
    MeasurePreserving (fun z : (I → X) × X => update z.1 i z.2)
      ((Measure.infinitePi fun _ : I => μ).prod μ) (Measure.infinitePi fun _ : I => μ) := by
  refine ⟨measurable_update',Measure.eq_infinitePi _ ?_⟩
  intro F D hD
  rw [Measure.map_apply measurable_update' ((measurableSet_pi
    (Finset.countable_toSet F)).mpr (.inl fun j _ => hD j))]
  by_cases hi : i ∈ F
  · have eq : (fun z : (I → X) × X => update z.1 i z.2) ⁻¹' (↑F : Set I).pi D =
        ((↑(F.erase i) : Set I).pi D) ×ˢ D i := by
      ext z
      simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,mem_prod,Finset.mem_erase]
      constructor
      · intro h
        exact ⟨fun j hj => by simpa [update_of_ne hj.1] using h j hj.2,
          by simpa using h i hi⟩
      rintro ⟨h,k⟩ j hj
      by_cases he : j = i
      · subst j; simpa using k
      simpa [update_of_ne he] using h j ⟨he,hj⟩
    rw [eq,Measure.prod_prod,Measure.infinitePi_pi _ (fun j _ => hD j)]
    exact F.prod_erase_mul _ hi
  have eq : (fun z : (I → X) × X => update z.1 i z.2) ⁻¹' (↑F : Set I).pi D =
      ((↑F : Set I).pi D) ×ˢ univ := by
    ext z
    simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,mem_prod,mem_univ,and_true]
    exact forall_congr' fun j => forall_congr' fun hj => by
      rw [update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
  rw [eq,Measure.prod_prod,Measure.infinitePi_pi _ (fun j _ => hD j),measure_univ,mul_one]

omit [IsProbabilityMeasure μ] in
theorem product_right {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {η : Measure Y} {ξ : Measure Z} [IsProbabilityMeasure η] [IsProbabilityMeasure ξ]
    {g : Y → Z} (mg : Measurable g) (hg : QuasiMeasurePreserving g η ξ) :
    QuasiMeasurePreserving (Prod.map (id : X → X) g) (μ.prod η) (μ.prod ξ) := by
  refine ⟨(measurable_id.prodMap mg).aemeasurable,?_⟩
  rw [← Measure.map_prod_map _ _ measurable_id mg,Measure.map_id]
  exact (Measure.AbsolutelyContinuous.refl μ).prod hg.absolutelyContinuous

def modify (i : I) (g : X × A → X) (z : (I → X) × A) :=
  update z.1 i (g (z.1 i,z.2))

theorem modify_measurable (i : I) {g : X × A → X} (mg : Measurable g) :
    Measurable (modify i g) := measurable_update'.comp
      (measurable_fst.prodMk (mg.comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)))

theorem modify_qmp (i : I) {g : X × A → X} (mg : Measurable g) (hg : QuasiMeasurePreserving g (μ.prod ν) μ) :
    QuasiMeasurePreserving (modify i g) ((Measure.infinitePi fun _ : I => μ).prod ν)
      (Measure.infinitePi fun _ : I => μ) := by
  let P := Measure.infinitePi fun _ : I => μ
  have hμ := modify_measurable i mg
  have hr := resample μ i
  have h₁ := hr.prod (MeasurePreserving.id ν)
  have h₂ := ((hr.quasiMeasurePreserving.comp (product_right P mg hg)).comp
    (measurePreserving_prodAssoc P μ ν).quasiMeasurePreserving)
  have he : modify i g ∘ Prod.map (fun z : (I → X) × X => update z.1 i z.2) id =
      (fun z : (I → X) × X => update z.1 i z.2) ∘ Prod.map id g ∘
        (MeasurableEquiv.prodAssoc : ((I → X) × X) × A ≃ᵐ (I → X) × X × A) := by
    ext ⟨⟨x,u⟩,a⟩
    simp [modify]
    rfl
  refine ⟨hμ.aemeasurable,?_⟩
  change (P.prod ν).map (modify i g) ≪ P
  rw [← h₁.map_eq,Measure.map_map hμ h₁.measurable,he]
  exact h₂.absolutelyContinuous

def extra (z : Clock × unitInterval) : Clock :=
  (z.1.1+1,update z.1.2 z.1.1 z.2)

theorem measurable_extra : Measurable extra := by
  unfold extra
  apply Measurable.prodMk
  · fun_prop
  apply Measurable.of_eval
  intro j
  have hm : MeasurableSet {z : Clock × unitInterval | j = z.1.1} :=
    (measurable_const.eq (measurable_fst.comp measurable_fst)).setOf
  simp only [update_apply]
  exact Measurable.ite hm measurable_snd
    ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))

theorem poisson_pos (s : ℝ) (hs : 0 < s) (n : ℕ) : poissonMeasure (rate s) {n} ≠ 0 := by
  suffices 0 < (poissonMeasure (rate s)).real {n} from
    fun he => this.ne' (by simp [measureReal_def,he])
  rw [poissonMeasure_real_singleton,rate_eq s hs]
  have : 0 < n.factorial := Nat.factorial_pos _
  unfold pieces
  positivity

theorem extra_qmp (s : ℝ) (hs : 0 < s) :
    QuasiMeasurePreserving extra ((clockLaw s).prod volume) (clockLaw s) := by
  refine ⟨measurable_extra.aemeasurable,Measure.AbsolutelyContinuous.mk ?_⟩
  intro E hm h0
  rw [Measure.map_apply measurable_extra hm]
  suffices ∀ᵐ p ∂(clockLaw s).prod volume, extra p ∉ E by simpa [ae_iff] using! this
  let P := poissonMeasure (rate s)
  let U := Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)
  have hp : ∀ᵐ c ∂P.prod U, c ∉ E := (ae_iff.mpr (by simpa using! h0))
  have he (n : ℕ) : ∀ᵐ v ∂U, (n+1,v) ∉ E :=
    ae_iff_of_countable.mp (Measure.ae_ae_of_ae_prod hp) (n+1) (poisson_pos s hs _)
  let D : Set (ℕ × (ℕ → unitInterval) × unitInterval) :=
    {p | (p.1+1,update p.2.1 p.1 p.2.2) ∈ E}
  have hD : MeasurableSet D := hm.preimage
    (measurable_extra.comp MeasurableEquiv.prodAssoc.symm.measurable)
  have hd : ∀ᵐ p ∂P.prod (U.prod volume), p ∉ D := by
    refine (Measure.ae_prod_iff_ae_ae (p := fun p => p ∉ D) hD.compl).mpr
      (ae_of_all _ fun n => ?_)
    exact (resample volume n).quasiMeasurePreserving.ae (he n)
  exact (measurePreserving_prodAssoc P U volume).quasiMeasurePreserving.ae hd

def add (e : Edge) : Sample × unitInterval → Sample := modify 0 (modify e extra)

theorem measurable_add (e : Edge) : Measurable (add e) :=
  modify_measurable _ (modify_measurable _ measurable_extra)

theorem add_qmp (s : ℝ) (hs : 0 < s) (e : Edge) :
    QuasiMeasurePreserving (add e) ((law s).prod volume) (law s) :=
  modify_qmp (layerLaw s) volume 0 (modify_measurable e measurable_extra)
    (modify_qmp (clockLaw s) volume e measurable_extra (extra_qmp s hs))


end Insertion
end Toth
