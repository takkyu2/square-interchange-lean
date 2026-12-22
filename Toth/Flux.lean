module

public import Toth.StripShift
public import Toth.ClockBounds
import Mathlib.Tactic.FieldSimp

/-! The mean number of successful excursions across a strip, per boundary site and period. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Trace

open Real

theorem count_sum_poisson (r : ℝ≥0) :
    HasSum (fun n : ℕ => exp (-↑r) * (r:ℝ)^n / n.factorial * n) (r:ℝ) := by
  have h : HasSum (fun n : ℕ => exp (-↑r) * (r:ℝ)^(n+1) / (n+1).factorial * (n+1 : ℕ)) (r:ℝ) := by
    have e := (NormedSpace.expSeries_div_hasSum_exp (r:ℝ)).mul_left ((r:ℝ) * exp (-↑r))
    rw [← Real.exp_eq_exp_ℝ,mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one] at e
    refine e.congr fun F => Finset.sum_congr rfl fun n _ => ?_
    dsimp only
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    have hn : 0 < (n.factorial:ℝ) := by positivity
    field_simp
  simpa using (hasSum_nat_add_iff
    (f := fun n : ℕ => exp (-↑r) * (r:ℝ)^n / n.factorial * n) 1).mp h

theorem mean_rings (s : ℝ) (i : ℕ) (e : Edge) :
    Integrable (fun ω : Sample => ((ω i e).1 : ℝ)) (law s) ∧
    (∫ ω, ((ω i e).1 : ℝ) ∂law s) = (rate s : ℝ) := by
  have hc : MeasurePreserving (fun c : Clock => c.1) (clockLaw s) (poissonMeasure (rate s)) :=
    ⟨measurable_fst,by simp [clockLaw,Measure.map_fst_prod]⟩
  have mp : MeasurePreserving (fun ω : Sample => (ω i e).1) (law s) (poissonMeasure (rate s)) :=
    (hc.comp (measurePreserving_eval_infinitePi (fun _ : Edge => clockLaw s) e)).comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ => layerLaw s) i)
  have h := count_sum_poisson (rate s)
  have hi : Integrable (fun m : ℕ => (m:ℝ)) (poissonMeasure (rate s)) := by
    rw [integrable_poissonMeasure_iff]
    simpa using h.summable
  refine ⟨mp.integrable_comp_of_integrable hi,?_⟩
  rw [← integral_map mp.measurable.aemeasurable
    (f := fun m : ℕ => (m:ℝ)) (by rw [mp.map_eq]; exact hi.aestronglyMeasurable),
    mp.map_eq,integral_poissonMeasure]
  simpa only [smul_eq_mul] using h.tsum_eq

def ports (s : ℝ) (ω : Sample) (x : Site) (d : Dir) : Finset Index :=
  (Finset.range (pieces s)).biUnion fun i =>
    (Finset.range (ω i (leg x d)).1).image (fun j => (i,j))

@[simp] theorem mem_ports {s : ℝ} {ω : Sample} {x : Site} {d : Dir} {k : Index} :
    k ∈ ports s ω x d ↔ Active s ω x d k := by
  rcases k with ⟨i,j⟩
  simp [ports,Active]

def passes (s : ℝ) (ω : Sample) (x : Site) (d : Dir) (n : ℕ) :=
  (ports s ω x d).filter (Through s ω x d n)

@[simp] theorem mem_passes {s : ℝ} {ω : Sample} {x : Site} {d : Dir} {n : ℕ} {k : Index} :
    k ∈ passes s ω x d n ↔ Through s ω x d n k := by
  simp only [passes,Finset.mem_filter,mem_ports]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

def count (s : ℝ) (x : Site) (d : Dir) (n : ℕ) (ω : Sample) : ℝ :=
  (passes s ω x d n).card

theorem measurable_count (s : ℝ) (x : Site) (d : Dir) (n : ℕ) :
    Measurable (count s x d n) := by
  have eq : count s x d n =
      fun ω => ∑' k, if Through s ω x d n k then (1:ℝ) else 0 := by
    funext ω
    rw [tsum_eq_sum (s := ports s ω x d) (fun k h => ite_eq_right (fun a => h (mem_ports.mpr a.1))),
      Finset.sum_boole]
    rfl
  rw [eq]
  exact Measurable.tsum fun k => Measurable.ite (measurable_through s x d n k).setOf
    measurable_const measurable_const

theorem coord_move (x : Site) (d : Dir) : coord d (move x d) = coord d x + 1 := by
  rcases d with ⟨_|_,_|_⟩ <;> simp [coord,move,axis,step] <;> omega

theorem ports_card (s : ℝ) (ω : Sample) (x : Site) (d : Dir) :
    (ports s ω x d).card = ∑ i ∈ Finset.range (pieces s), (ω i (leg x d)).1 := by
  rw [ports,Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ => (Finset.card_image_of_injective _
      (fun a b h => (Prod.mk.inj h).2)).trans (Finset.card_range _)
  intro i _ j _ ne
  rw [Function.onFun,Finset.disjoint_left]
  intro k hi hj
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨b,_,h⟩ := Finset.mem_image.mp hj
  exact ne (Prod.mk.inj h).1.symm

theorem count_one (s : ℝ) (x : Site) (d : Dir) (ω : Sample) :
    count s x d 1 ω = ∑ i ∈ Finset.range (pieces s), ((ω i (leg x d)).1 : ℝ) := by
  have eq : passes s ω x d 1 = ports s ω x d := by
    ext k
    rw [mem_passes,mem_ports]
    exact ⟨And.left,fun h => ⟨h,_,.refl,by simp [landing,coord_move]⟩⟩
  rw [count,eq,ports_card]
  push_cast
  rfl

theorem count_nonneg (s : ℝ) (x : Site) (d : Dir) (n : ℕ) (ω : Sample) :
    0 ≤ count s x d n ω := Nat.cast_nonneg _

theorem count_anti (s : ℝ) (x : Site) (d : Dir) (ω : Sample) : Antitone fun n => count s x d n ω :=
  fun _ _ h => Nat.cast_le.mpr (Finset.card_le_card
    fun _ e => mem_passes.mpr ((mem_passes.mp e).shorten h))

theorem integrable_count (s : ℝ) (x : Site) (d : Dir) (n : ℕ) :
    Integrable (count s x d n) (law s) := by
  apply (integrable_finsetSum (Finset.range (pieces s)) fun i _ =>
    (mean_rings s i (leg x d)).1).mono' (measurable_count ..).aestronglyMeasurable
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_of_nonneg (count_nonneg ..)]
  unfold count passes
  exact (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans (by rw [ports_card]; push_cast; exact le_rfl)

def intensity (s : ℝ) (d : Dir) (n : ℕ) := ∫ ω, count s 0 d n ω ∂law s

theorem mean_count (s : ℝ) (x : Site) (d : Dir) (n : ℕ) :
    (∫ ω, count s x d n ω ∂law s) = intensity s d n := by
  have e (ω : Sample) : passes s (shift x ω) 0 d n = passes s ω x d n := by
    ext k
    rw [mem_passes,mem_passes,offset_through,zero_add]
  have mp := measure_shift s x
  unfold intensity
  conv_rhs => rw [← mp.map_eq,integral_map mp.measurable.aemeasurable
    (measurable_count ..).aestronglyMeasurable]
  simp only [count,e]

theorem intensity_one (s : ℝ) (hs : 0 < s) (d : Dir) : intensity s d 1 = s := by
  unfold intensity
  simp_rw [count_one]
  rw [integral_finsetSum _ fun i _ => (mean_rings s i (leg 0 d)).1]
  have pos : 0 < pieces s := Nat.succ_pos _
  simp only [(mean_rings s _ _).2,Finset.sum_const,Finset.card_range,nsmul_eq_mul,rate,
    Real.coe_toNNReal _ (by positivity : 0 ≤ s / (pieces s : ℝ))]
  field_simp

end Trace

def flux (s : ℝ) (n : ℕ) := (∑ d, Trace.intensity s d n) / 4

def conductance (s : ℝ) (n : ℕ) := n * flux s n

def scale (s : ℝ) (i : ℕ) := conductance s (2^i)

theorem flux_one (s : ℝ) (hs : 0 < s) : flux s 1 = s := by
  simp [flux,Trace.intensity_one s hs,Dir,Fintype.card_prod]

theorem flux_nonneg (s : ℝ) (n : ℕ) : 0 ≤ flux s n :=
  div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg (fun _ => Trace.count_nonneg ..)) (by norm_num)

theorem flux_antitone (s : ℝ) : Antitone (flux s) :=
  fun _ _ h => div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => integral_mono
    (Trace.integrable_count ..) (Trace.integrable_count ..) (fun ω => Trace.count_anti _ _ _ ω h))
      (by norm_num)

end Toth
