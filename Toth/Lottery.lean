module

public import Toth.Mixture

/-! A mixture of local records with frozen exterior, using the original joint conditional law at the output. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Records
namespace Given

open Marks Function

namespace Selection

open ENNReal

abbrev Draw (D : Type*) := Sample → D → ℝ≥0∞
abbrev Mass (D : Type*) := Sample → D → D → ℝ≥0∞

variable {D : Type*} {r : Draw D} {a : Mass D} {s B : ℝ} {A J : Finset Edge}

def prior (s : ℝ) (r : Draw D) (J : Finset Edge) (ω : Sample) :=
  marginal (law s) (read r J ω)

def pay (s : ℝ) (r : Draw D) (J : Finset Edge) (a : Mass D) : Kernel :=
  fun z => mix (prior s r J z.1) (a z.1) (r z.1) (read r J z.1 z.2)

def dual (a : Mass D) := fun ω => swapRows (a ω)

structure Chart (r : Draw D) (A J : Finset Edge) : Prop where
  subset : J ⊆ A
  localize : OnEdges A r
  visible : ∀ i, Measurable fun ω => r ω i
  prob : ∀ ω, ∑' i, r ω i ≤ 1

structure KernelData (s : ℝ) (r : Draw D) (A J : Finset Edge) (a : Mass D) : Prop extends Chart r A J where
  fixed : OnEdges (A \ J) a
  know : ∀ i j, Measurable fun ω => a ω i j

structure Balance (s : ℝ) (r : Draw D) (A J : Finset Edge) (a : Mass D) (B : ℝ)
    : Prop extends KernelData s r A J a where
  table : ∀ ω, Table (prior s r J ω) (a ω) (ENNReal.ofReal B)

theorem KernelData.rev (h : KernelData s r A J a) : KernelData s r A J (dual a) := by
  refine ⟨h.toChart,?_,fun i j => h.know j i⟩
  intro ω ζ e
  simp only [dual,h.fixed _ _ e]

theorem Chart.localP (h : Chart r A J) (s : ℝ) : OnEdges (A \ J) (prior s r J) :=
  fun _ _ e => congrArg (marginal (law s)) (read_local h.localize e)

theorem Chart.readM (h : Chart r A J) (ω) (i) : Measurable fun z => read r J ω z i :=
  given_meas (r := fun w => r w i) (h.visible i) J ω

theorem Chart.priorM (h : Chart r A J) (s : ℝ) (i) : Measurable fun ω => prior s r J ω i :=
  (read_meas (r := fun w => r w i) (h.visible i) J).lintegral_prod_right'

theorem Chart.finite (h : Chart r A J) (s : ℝ) (ω i) : prior s r J ω i ≠ ∞ := by
  have e : prior s r J ω i ≤ 1 := marginal_le (μ := law s) (r := read r J ω)
    (fun _ => h.prob _) i
  exact ne_top_of_le_ne_top one_ne_top e

theorem KernelData.localized (h : KernelData s r A J a) (u) :
    OnEdges A fun ω => pay s r J a (ω,u) := by
  intro ω ζ e
  have g : ∀ i, ∀ f ∈ A \ J, ω i f = ζ i f :=
    fun i f k => e i f (Finset.mem_sdiff.mp k).1
  simp only [pay,h.fixed _ _ g,h.localize _ _ e,read_local h.localize g,h.localP s _ _ g]

theorem KernelData.flip (h : KernelData s r A J a) (z) :
    pay s r J a z = pay s r J (dual a) (Refresh.swap J z) := by
  rcases z with ⟨ω,ζ⟩
  have m : read r J (replace J ω ζ) (replace J ζ ω) = r ω := by
    unfold read
    congr 1
    funext i e
    by_cases b : e ∈ J <;> simp [replace,b]
  simp only [pay,Refresh.swap,dual,body h.fixed,body (h.localP s),m]
  exact mix_reverse ..

variable [Countable D]

theorem KernelData.visible_pay (h : KernelData s r A J a) :
    Measurable (pay s r J a) := by
  unfold pay
  exact mix_meas (fun i => (h.priorM s i).comp measurable_fst)
    (fun i j => (h.know i j).comp measurable_fst)
    (fun i => (h.visible i).comp measurable_fst)
    (fun i => read_meas (r := fun w => r w i) (h.visible i) J)

theorem KernelData.cost (h : KernelData s r A J a) (ω) :
    row s (pay s r J a) ω = mix (prior s r J ω) (a ω) (r ω) (prior s r J ω) :=
  mix_mean (μ := law s) (p := prior s r J ω) (r := read r J ω) (h.readM ω) (a ω) (r ω)

theorem Balance.cap (h : Balance s r A J a B) (ω) : row s (pay s r J a) ω ≤ 1 :=
  (h.cost ω).le.trans (mix_input (h.table ω) (h.finite s ω) (h.prob ω))

theorem Balance.density (h : Balance s r A J a B) (ω) :
    row s (pay s r J (dual a)) ω ≤ ENNReal.ofReal B :=
  (h.rev.cost ω).le.trans (mix_output (h.table ω) (h.finite s ω) (h.prob ω))

theorem Balance.plan (h : Balance s r A J a B) {x y : Site} {W : Finset Site}
    (b : 1 ≤ B) (xy : x ∈ W ∧ y ∈ W) (k : Implements s x y J W (pay s r J a)) :
    GivenPlan s x y A J W (pay s r J a) (pay s r J (dual a)) B :=
  ⟨h.subset,h.localized,h.rev.localized,h.flip,h.visible_pay,h.rev.visible_pay,h.cap,b,
    h.density,xy,k⟩


theorem Balance.total (h : Balance s r A J a B) :
    ∫⁻ z, pay s r J a z ∂pairLaw s = ∫⁻ ω, ∑' i, ∑' j, a ω i j ∂law s := by
  have m := row_meas s h.visible_pay
  rw [pairLaw,lintegral_prod _ h.visible_pay.aemeasurable]
  change (∫⁻ x, row s (pay s r J a) x ∂law s) = _
  rw [← (measure_replace s J).lintegral_comp m,pairLaw,lintegral_prod _
    (show Measurable (fun z : Sample × Sample => row s (pay s r J a)
        (uncurry (replace J) z)) from m.comp (measure_replace s J).measurable).aemeasurable]
  apply lintegral_congr
  intro ω
  have e (z) : row s (pay s r J a) (uncurry (replace J) (ω,z)) =
      mix (prior s r J ω) (dual a ω) (prior s r J ω) (read r J ω z) := by
    rw [h.cost,uncurry,body (h.localP s),body h.fixed]
    exact mix_reverse ..
  simp_rw [e]
  rw [mix_mean (r := read r J ω) (h.readM ω),mix_reverse]
  exact mix_full (h.table ω) (h.finite s ω)

omit [Countable D] in
theorem active {z : Sample × Sample} (h : pay s r J a z ≠ 0) :
    ∃ i j, r z.1 i ≠ 0 ∧ r (replace J z.1 z.2) j ≠ 0 ∧ a z.1 i j ≠ 0 :=
  mix_active h

end Selection
end Given
end Records
end Toth
