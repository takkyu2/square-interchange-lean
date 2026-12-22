module

public import Toth.Resampling
public import Toth.ClockFactors

/-! Exchange the entire clock arrays on a set of edges between two independent worlds. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Function Set

namespace Toth
namespace Refresh

open scoped ENNReal

variable {I X : Type*} [MeasurableSpace X]

def unzip (z : I → X × X) := (Prod.fst ∘ z,Prod.snd ∘ z)

theorem unzip_mp (μ : Measure X) [IsProbabilityMeasure μ] :
    let ν := Measure.infinitePi fun _ : I => μ
    MeasurePreserving unzip (Measure.infinitePi fun _ : I => μ.prod μ) (ν.prod ν) := by
  intro ν
  have m : Measurable (unzip (I := I) (X := X)) :=
    (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
  refine ⟨m,?_⟩
  have z := Slots.measure_zip (I := I) μ μ
  rw [← z.map_eq,Measure.map_map m z.measurable]
  exact Measure.map_id

def componentwise (f : I → X × X → X × X) (z : (I → X) × (I → X)) :=
  unzip fun i => f i (z.1 i,z.2 i)

theorem componentwise_mp {μ : Measure X} [IsProbabilityMeasure μ]
    {f : I → X × X → X × X} (h : ∀ i, MeasurePreserving (f i) (μ.prod μ) (μ.prod μ)) :
    let ν := Measure.infinitePi fun _ : I => μ
    MeasurePreserving (componentwise f) (ν.prod ν) (ν.prod ν) := by
  intro ν
  let ν₂ := Measure.infinitePi fun _ : I => μ.prod μ
  have m : MeasurePreserving (fun w : I → X × X => fun i => f i (w i)) ν₂ ν₂ := by
    refine ⟨Measurable.of_eval fun i => (h i).measurable.comp (measurable_pi_apply i),?_⟩
    rw [Measure.infinitePi_map_pi _ (fun i => (h i).measurable)]
    simp only [(h _).map_eq]
    rfl
  exact (unzip_mp μ).comp (m.comp (Slots.measure_zip μ μ))

def swap (J : Set Edge) (z : Sample × Sample) :=
  (replace J z.1 z.2,replace J z.2 z.1)

theorem swap_mp (s : ℝ) (J : Set Edge) :
    MeasurePreserving (swap J) (pairLaw s) (pairLaw s) := by
  let f := fun e : Edge => if e ∈ J then (Prod.swap : Clock × Clock → _) else id
  have m (e : Edge) : MeasurePreserving (f e) ((clockLaw s).prod (clockLaw s))
      ((clockLaw s).prod (clockLaw s)) := by
    unfold f
    split
    · exact Measure.measurePreserving_swap
    exact .id _
  have e : swap J = componentwise (fun _ : ℕ => componentwise f) := by
    funext z
    apply Prod.ext <;> funext i a <;>
      by_cases ha : a ∈ J <;> simp [componentwise,f,unzip,swap,replace,ha]
  rw [e]
  exact componentwise_mp fun _ => componentwise_mp m

theorem project_density {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure D) [SFinite ν] {K : A × D → ℝ≥0∞} (m : Measurable K) :
    ((μ.prod ν).withDensity K).map Prod.fst = μ.withDensity
      (fun a => ∫⁻ d, K (a,d) ∂ν) := by
  ext S h
  rw [Measure.map_apply measurable_fst h,withDensity_apply _ (measurable_fst h),
    withDensity_apply _ h,← lintegral_indicator h,← lintegral_indicator (measurable_fst h),
    lintegral_prod _ (m.indicator (measurable_fst h)).aemeasurable]
  apply lintegral_congr
  intro x
  by_cases e : x ∈ S <;> simp [e,indicator]

theorem change_density {A : Type*} [MeasurableSpace A] {μ : Measure A} {σ : A → A}
    (p : MeasurePreserving σ μ μ) {K P : A → ℝ≥0∞} (m : Measurable P)
    (e : ∀ x, K x = P (σ x)) :
    (μ.withDensity K).map σ = μ.withDensity P := by
  ext S h
  rw [Measure.map_apply p.measurable h,withDensity_apply _ (p.measurable h),
    withDensity_apply _ h,← lintegral_indicator h,← lintegral_indicator (p.measurable h),
    ← p.lintegral_comp (m.indicator h)]
  exact lintegral_congr fun x => by simp [indicator,e]

theorem retain {I X : Type*} [MeasurableSpace I] [MeasurableSpace X]
    {μ : Measure I} {ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : I × I → I × I} (h : MeasurePreserving f (μ.prod μ) (μ.prod μ)) :
    let ρ := (μ.prod ν).prod μ
    MeasurePreserving (fun z : (I × X) × I =>
      (((f (z.1.1,z.2)).1,z.1.2),(f (z.1.1,z.2)).2)) ρ ρ := by
  have p : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  have q : MeasurePreserving Prod.swap (μ.prod ν) (ν.prod μ) := Measure.measurePreserving_swap
  have j := MeasurePreserving.symm _ (measurePreserving_prodAssoc μ μ ν)
  have k := MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ν μ)
  intro ρ
  exact k.comp (((MeasurePreserving.id μ).prod q).comp
    ((measurePreserving_prodAssoc μ μ ν).comp ((h.prod (.id ν)).comp
      (j.comp (((MeasurePreserving.id μ).prod p).comp (measurePreserving_prodAssoc μ ν μ))))))

end Refresh
end Toth
