module

public import Toth.ClockMesh

/-! Integrable domination by the original number of rings in the fixed window. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Slots

open Real

theorem poisson_exp (r : ℝ≥0) (a : ℝ) :
    Integrable (fun n : ℕ => exp (a * n)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  apply ((NormedSpace.expSeries_div_hasSum_exp ((r:ℝ) * exp a)).mul_left
    (exp (-(r:ℝ)))).summable.congr
  intro n
  rw [Real.norm_eq_abs,abs_exp, mul_comm a,exp_nat_mul,mul_pow]
  ring

theorem exp_sum {I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (F : Finset I) (Y : I → Ω → ℝ) (hY : ∀ i ∈ F, Measurable (Y i))
    (he : ∀ i ∈ F, ∀ a : ℝ, Integrable (fun x => exp (a * Y i x)) μ) (a : ℝ) :
    Integrable (fun x => exp (a * ∑ i ∈ F, Y i x)) μ := by
  by_cases hn : F.Nonempty
  · have hi := integrable_finsetSum F fun i h => he i h (F.card * a)
    have hm : Measurable (fun x => exp (a * ∑ i ∈ F, Y i x)) :=
      (measurable_const.mul (Finset.measurable_fun_sum F hY)).exp
    apply hi.mono' hm.aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    obtain ⟨i,hf,hmax⟩ := F.exists_max_image (fun j => a * Y j x) hn
    have hl := F.sum_le_card_nsmul (fun j => a * Y j x) (a * Y i x) hmax
    rw [← Finset.mul_sum,nsmul_eq_mul,← mul_assoc] at hl
    rw [Real.norm_eq_abs,abs_exp]
    exact (Real.exp_le_exp.mpr hl).trans (Finset.single_le_sum
      (f := fun j => exp (F.card * a * Y j x)) (fun j _ => (exp_pos _).le) hf)
  rw [Finset.not_nonempty_iff_eq_empty.mp hn]
  simp

def total (s : ℝ) (F : Finset Edge) (ω : Sample) : ℝ :=
  ∑ i : ↥(Finset.range (pieces s)), ∑ e ∈ F, ((ω i e).1 : ℝ)

theorem total_exp (s : ℝ) (F : Finset Edge) (a : ℝ) :
    Integrable (fun ω => exp (a * total s F ω)) (law s) := by
  refine exp_sum Finset.univ (fun i : ↥(Finset.range (pieces s)) =>
    fun ω : Sample => ∑ e ∈ F, ((ω i e).1 : ℝ)) (by intros; fun_prop) ?_ a
  intro i _ b
  refine exp_sum F (fun e (ω : Sample) => ((ω i e).1 : ℝ)) (by intros; fun_prop) ?_ b
  intro e _ z
  have hc : MeasurePreserving (fun c : Clock => c.1) (clockLaw s) (poissonMeasure (rate s)) :=
    ⟨measurable_fst,by simp [clockLaw,Measure.map_fst_prod]⟩
  exact ((hc.comp (measurePreserving_eval_infinitePi (fun _ : Edge => clockLaw s) e)).comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ => layerLaw s) i.val)).integrable_comp_of_integrable
    (poisson_exp (rate s) z)

def size (s : ℝ) (w : Words s) : ℝ := ∑ i, ((w i).length : ℝ)

theorem size_nonneg (s : ℝ) (w : Words s) : 0 ≤ size s w :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem record_le_total (s : ℝ) (F : Finset Edge) (ω : Sample) :
    size s (record s F ω) ≤ total s F ω := by
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [record,List.length_map,word,Finset.length_sort]
  have ht : (ticks F (ω i)).card ≤ ∑ e ∈ F, (ω i e).1 := by
    apply Finset.card_biUnion_le.trans
    exact Finset.sum_le_sum fun e _ => Finset.card_image_le.trans (by simp)
  exact_mod_cast ht

theorem approx_size (s : ℝ) (F : Finset Edge) (n : ℕ) (ω : Sample) :
    size s (approx s F n (input s F (bin n) ω)) ≤ size s (record s F ω) := by
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [approx,record,List.length_map,Finset.length_sort,meshSet_eq]
  exact Nat.cast_le.mpr ((List.toFinset_card_le _).trans (by simp))

def ExpBound (s : ℝ) (Y : Words s → ℝ) : Prop :=
  ∃ a C : ℝ, 0 ≤ a ∧ 0 ≤ C ∧ ∀ w, |Y w| ≤ C * exp (a * size s w)

theorem ExpBound.limit {s : ℝ} {Y : Words s → ℝ} (h : ExpBound s Y) (F : Finset Edge) :
    Tendsto (fun n => trial s F n Y) atTop (𝓝 (∫ ω, Y (record s F ω) ∂law s)) := by
  obtain ⟨a,C,ha,hC,h⟩ := h
  refine trial_limit s F Y ((total_exp s F a).const_mul C) fun n => ae_of_all _ fun ω => ?_
  exact (h _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((approx_size s F n ω).trans (record_le_total s F ω)) ha)) hC)

theorem ExpBound.integrable {s : ℝ} {Y : Words s → ℝ} (h : ExpBound s Y) (F : Finset Edge) :
    Integrable (fun ω => Y (record s F ω)) (law s) := by
  obtain ⟨a,C,ha,hC,h⟩ := h
  refine ((total_exp s F a).const_mul C).mono'
    (measurable_record s F Y).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact (h _).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (record_le_total s F ω) ha)) hC)

variable {s : ℝ} {Y : Words s → ℝ}

theorem ExpBound.sq (h : ExpBound s Y) : ExpBound s (fun w => Y w ^ 2) := by
  obtain ⟨a,C,ha,hC,h⟩ := h
  refine ⟨a+a,C^2,by positivity,by positivity, fun w => ?_⟩
  rw [abs_pow,add_mul,exp_add,← pow_two,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h w) 2

theorem linear_bound {C : ℝ} (hc : 0 ≤ C) (h : ∀ w, |Y w| ≤ C * (size s w + 1)) :
    ExpBound s Y :=
  ⟨1,C,one_pos.le,hc, fun w => (h w).trans (by
    rw [one_mul]; exact mul_le_mul_of_nonneg_left (add_one_le_exp _) hc)⟩

theorem ExpBound.plus {Z : Words s → ℝ} (h : ExpBound s Y) (g : ExpBound s Z) :
    ExpBound s (fun w => Y w + Z w) := by
  obtain ⟨a,C,ha,hC,h⟩ := h
  obtain ⟨b,D,hb,hD,g⟩ := g
  refine ⟨a+b,C+D,by positivity,by positivity,fun w => ?_⟩
  have e := size_nonneg s w
  apply (abs_add_le _ _).trans
  rw [add_mul C D]
  exact add_le_add ((h w).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) e)) hC))
    ((g w).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) e)) hD))

theorem ExpBound.sum {I : Type*} (d : Finset I) (X : I → Words s → ℝ)
    (h : ∀ i ∈ d, ExpBound s (X i)) : ExpBound s (fun w => ∑ i ∈ d, X i w) := by
  induction d using Finset.induction_on with
  | empty => exact ⟨0,0,le_rfl,le_rfl,by simp⟩
  | @insert i d hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).plus (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Slots
end Toth
