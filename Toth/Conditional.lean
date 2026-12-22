module

public import Toth.Transition

/-! Conditional transition tables with an unchanged collar of boundary clocks. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Records
namespace Given

open Marks Function

variable {D : Type*} {r : Sample → D} {J A : Finset Edge} {s B : ℝ}
    {a : Sample → D → D → ℝ≥0∞} {ω ζ : Sample}

def read (r : Sample → D) (J : Finset Edge) (ω ζ : Sample) := r (replace J ω ζ)

def chance (s : ℝ) (r : Sample → D) (J : Finset Edge) (ω : Sample) :=
  weight (law s) (read r J ω)

def applyTo (s : ℝ) (r : Sample → D) (J : Finset Edge)
    (a : Sample → D → D → ℝ≥0∞) : Kernel :=
  fun z => factor (chance s r J z.1) (a z.1) (r z.1) (read r J z.1 z.2)

theorem read_local (h : OnEdges A r) (m : ∀ i, ∀ e ∈ A \ J, ω i e = ζ i e) :
    read r J ω = read r J ζ := by
  funext y
  apply h
  intro i e he
  by_cases d : e ∈ J
  · simp [replace,d]
  simp [replace,d,m _ e (Finset.mem_sdiff.mpr ⟨he,d⟩)]

theorem chance_local (s : ℝ) (h : OnEdges A r) :
    OnEdges (A \ J) (chance s r J) :=
  fun _ _ e => congrArg (weight (law s)) (read_local h e)

theorem body {X : Type*} {v : Sample → X} (h : OnEdges (A \ J) v) (ω ζ : Sample) :
    v (replace J ω ζ) = v ω := by
  apply h
  intro i e k
  simp [replace,(Finset.mem_sdiff.mp k).2]

theorem apply_local (s : ℝ) (hr : OnEdges A r) (ha : OnEdges (A \ J) a) (u) :
    OnEdges A fun ω => applyTo s r J a (ω,u) := by
  intro ω ζ e
  have g : ∀ i, ∀ f ∈ A \ J, ω i f = ζ i f :=
    fun i f h => e i f (Finset.mem_sdiff.mp h).1
  simp only [applyTo,ha _ _ g,hr _ _ e,read_local hr g,chance_local s hr _ _ g]

theorem apply_flip (s : ℝ) (hr : OnEdges A r) (ha : OnEdges (A \ J) a) (z) :
    applyTo s r J a z = applyTo s r J (fun ω i j => a ω j i) (Refresh.swap J z) := by
  rcases z with ⟨ω,ζ⟩
  have m : read r J (replace J ω ζ) (replace J ζ ω) = r ω := by
    unfold read
    congr 1
    funext i e
    by_cases b : e ∈ J <;> simp [replace,b]
  simp only [applyTo,Refresh.swap,body ha,body (chance_local s hr),m]
  unfold read factor
  rw [mul_comm]

variable [MeasurableSpace D]

theorem read_meas (h : Measurable r) (J : Finset Edge) :
    Measurable (uncurry (read r J)) := h.comp (measure_replace 1 J).measurable

theorem given_meas (h : Measurable r) (J : Finset Edge) (ω : Sample) :
    Measurable (read r J ω) := (read_meas h J).comp measurable_prodMk_left

variable [MeasurableSingletonClass D]

theorem chance_meas (s : ℝ) (h : Measurable r) (J : Finset Edge) (i : D) :
    Measurable fun ω => chance s r J ω i :=
  measurable_measure_prodMk_left ((measurableSet_singleton i).preimage (read_meas h J))

variable [Countable D]

theorem apply_meas (s : ℝ) (h : Measurable r) (J : Finset Edge)
    (ma : ∀ i j, Measurable fun ω => a ω i j) : Measurable (applyTo s r J a) := by
  have e : Measurable fun z : Sample × (D × D) =>
      factor (chance s r J z.1) (a z.1) z.2.1 z.2.2 :=
    measurable_from_prod_countable_left fun ij =>
      (ma ij.1 ij.2).div ((chance_meas s h J ij.1).mul (chance_meas s h J ij.2))
  exact e.comp (measurable_fst.prodMk ((h.comp measurable_fst).prodMk (read_meas h J)))

structure Family (s : ℝ) (r : Sample → D) (A J : Finset Edge)
    (a : Sample → D → D → ℝ≥0∞) (B : ℝ) : Prop where
  subset : J ⊆ A
  readOn : OnEdges A r
  readM : Measurable r
  fixed : OnEdges (A \ J) a
  visible : ∀ i j, Measurable fun ω => a ω i j
  table : ∀ ω, Table (chance s r J ω) (a ω) (ENNReal.ofReal B)

theorem Family.plan (h : Family s r A J a B) {x y : Site} {W : Finset Site}
    (b : 1 ≤ B) (xy : x ∈ W ∧ y ∈ W) (k : Implements s x y J W (applyTo s r J a)) :
    GivenPlan s x y A J W (applyTo s r J a) (applyTo s r J (fun ω i j => a ω j i)) B := by
  refine ⟨h.subset,apply_local _ h.readOn h.fixed,apply_local _ h.readOn ?_,
    apply_flip _ h.readOn h.fixed,apply_meas _ h.readM _ h.visible,
    apply_meas _ h.readM _ (fun i j => h.visible j i),?_,b,?_,xy,k⟩
  · intro ω ζ e
    simp only [h.fixed _ _ e]
  · intro ω
    exact (rows (law s) (given_meas h.readM J ω)
      (factor (chance s r J ω) (a ω) (r ω))).le.trans
      ((h.table ω).row (fun _ => measure_ne_top _ _) _)
  intro ω
  apply (rows (law s) (given_meas h.readM J ω)
    (fun i => factor (chance s r J ω) (fun i j => a ω j i) (r ω) i)).le.trans
  have eq (i) : factor (chance s r J ω) (fun i j => a ω j i) (r ω) i =
      factor (chance s r J ω) (a ω) i (r ω) := by unfold factor;rw [mul_comm]
  simp_rw [eq]
  exact (h.table ω).column (fun _ => measure_ne_top _ _) _


theorem Family.total (h : Family s r A J a B) :
    ∫⁻ z, applyTo s r J a z ∂pairLaw s = ∫⁻ ω, ∑' i, ∑' j, a ω i j ∂law s := by
  have eq (ω x y : Sample) : applyTo s r J a (replace J ω x,y) =
      Records.density (law s) (read r J ω) (a ω) (x,y) := by
    have t : read r J (replace J ω x) y = read r J ω y := by
      unfold read
      congr 1
      funext i e
      by_cases b : e ∈ J <;> simp [replace,b]
    simp only [applyTo,body h.fixed,body (chance_local s h.readOn),t]
    rfl
  have m := apply_meas s h.readM J h.visible
  rw [pairLaw,lintegral_prod _ m.aemeasurable]
  change (∫⁻ x, row s (applyTo s r J a) x ∂law s) = _
  rw [← (measure_replace s J).lintegral_comp
    (row_meas s m),pairLaw,lintegral_prod _
      (show Measurable (fun z : Sample × Sample => row s (applyTo s r J a)
        (uncurry (replace J) z)) from (row_meas s m).comp (measure_replace s J).measurable).aemeasurable]
  apply lintegral_congr
  intro ω
  rw [← density_total (given_meas h.readM J ω) (h.table ω),lintegral_prod _
    (density_meas _ (given_meas h.readM J ω) (a ω)).aemeasurable]
  exact lintegral_congr fun x => lintegral_congr fun y => eq ω x y

end Given
end Records
end Toth
