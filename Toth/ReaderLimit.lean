module

public import Toth.ReaderCircuit
public import Toth.ClockBounds
public import Toth.Limits

/-! Remove the finite Boolean approximation before any volume or length limit. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Slots

open Readers Real

def mean (s : ℝ) (F : Finset Edge) (Y : Words s → ℝ) :=
  ∫ ω, Y (record s F ω) ∂law s

def var (s : ℝ) (F : Finset Edge) (Y : Words s → ℝ) :=
  mean s F (fun w => Y w ^ 2) - (mean s F Y)^2

abbrev At (s : ℝ) (F : Finset Edge) (n : ℕ) := Gate s F (Fin (n+1))

variable {s : ℝ} {Y : Words s → ℝ} {F : Finset Edge}

theorem variance_limit (h : ExpBound s Y) (F : Finset Edge) :
    Tendsto (fun n => variance (joint (prior s F (bin n))) (fun b => Y (approx s F n b)))
      atTop (𝓝 (var s F Y)) :=
  (h.sq.limit F).sub ((h.limit F).pow 2)

/-- At each resolution each individual reader returns the same observable of
the approximating word. This covers, for example, a fixed set of starts. -/
def ByReaders {I : Type*} [Fintype I] (s : ℝ) (F : Finset Edge) (X : I → Words s → ℝ) : Prop :=
  ∀ n, ∃ T : I → (At s F n → Bool) → Finset (At s F n),
    ReadTwo T ∧ ∀ i, Reads (T i) (fun b => X i (approx s F n b))

theorem poisson_variance {I : Type*} [Fintype I] {X : I → Words s → ℝ}
    (h : ByReaders s F X) (hb : ∀ i, ExpBound s (X i)) :
    var s F (fun w => ∑ i, X i w) ≤ 16 * ∑ i, var s F (X i) := by
  have hh := variance_limit (ExpBound.sum Finset.univ X (fun i _ => hb i)) F
  have hv := tendsto_finsetSum Finset.univ fun i _ => variance_limit (hb i) F
  refine le_of_tendsto_of_tendsto hh (hv.const_mul 16) (Eventually.of_forall fun n => ?_)
  obtain ⟨T,ht,hr⟩ := h n
  exact Readers.variance_sum _ hr ht

/-- Boundary slots create a varying number of potential readers. The number
of actual qualifying passages, as a function of the word, is held fixed. -/
def Counted (s : ℝ) (F : Finset Edge) (N : Words s → ℝ) : Prop :=
  ∀ n, ∃ (I : Type) (_ : Fintype I) (X : I → (At s F n → Bool) → ℝ)
    (T : I → (At s F n → Bool) → Finset (At s F n)),
    Binary X ∧ ReadTwo T ∧ (∀ i, Reads (T i) (X i)) ∧ ∀ b, count X b = N (approx s F n b)

theorem Counted.variance_le (h : Counted s F Y) (hb : ExpBound s Y) :
    var s F Y ≤ 16 * mean s F Y := by
  apply le_of_tendsto_of_tendsto (variance_limit hb F) ((hb.limit F).const_mul 16)
  refine Eventually.of_forall fun n => ?_
  obtain ⟨I,inst,X,T,hx,ht,hr,eq⟩ := h n
  let P := joint (prior s F (bin n))
  have hi (i : I) : variance P (X i) ≤ P.E (X i) := by
    have he : (fun b => X i b ^ 2) = X i := by
      funext b
      rcases hx i b with hz|hz <;> simp [hz]
    rw [Readers.variance,he]
    exact sub_le_self _ (sq_nonneg _)
  change variance P (fun b => Y (approx s F n b)) ≤ 16 * P.E (fun b => Y (approx s F n b))
  simp_rw [← eq]
  apply (Readers.variance_sum (prior s F (bin n)) hr ht).trans
  change 16 * ∑ i, Readers.variance P (X i) ≤ 16 * P.E (fun b => ∑ i, X i b)
  rw [Law.sum _ _ X]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hi i) (by norm_num)

def chance (s : ℝ) (F : Finset Edge) (A : Words s → Prop) :=
  (law s).real {ω | A (record s F ω)}

theorem prob_limit (s : ℝ) (F : Finset Edge) (A : Words s → Prop) :
    Tendsto (fun n => (joint (prior s F (bin n))).prob (fun b => A (approx s F n b)))
      atTop (𝓝 (chance s F A)) := by
  let E := {ω | A (record s F ω)}
  let f (w : Words s) := if A w then (1:ℝ) else 0
  have hm : MeasurableSet E := by
    have eq : E = (fun ω => f (record s F ω)) ⁻¹' {1} := by ext ω; simp [E,f]
    rw [eq]
    exact (measurable_record s F f) (measurableSet_singleton _)
  have h := bounded_trial_limit s F f (C := 1) (by intro w; unfold f; split <;> simp)
  have he : (fun ω => f (record s F ω)) = E.indicator 1 := rfl
  rw [he,integral_indicator_one hm] at h
  exact h

theorem Counted.event (h : Counted s F Y) (hb : ExpBound s Y)
    (A : Words s → Prop) (z t : ℝ)
    (ha : ∀ w, A w → z * t ≤ z * Y w) :
    chance s F A ≤ exp (((exp z - 1) * mean s F Y - z * t) / 16) := by
  refine le_of_tendsto_of_tendsto (prob_limit s F A)
    ((((hb.limit F).const_mul (exp z - 1)).sub_const (z*t)).div_const 16).rexp ?_
  refine Eventually.of_forall fun n => ?_
  obtain ⟨I,inst,X,T,hx,ht,hr,eq⟩ := h n
  have e := binary_event (prior s F (bin n)) hr ht hx (fun b => A (approx s F n b)) z t
    (fun b hv => by rw [eq]; exact ha _ hv)
  unfold trial
  simp_rw [← eq]
  exact e

theorem Counted.upper (h : Counted s F Y) (hb : ExpBound s Y)
    {y : ℝ} (hy : 1 ≤ y) :
    chance s F (fun w => y * mean s F Y ≤ Y w) ≤ exp (-mean s F Y * entropy y / 16) := by
  apply (h.event hb _ (log y) _ (fun w hw => mul_le_mul_of_nonneg_left hw
    (log_nonneg hy))).trans
  rw [exp_log (one_pos.trans_le hy),Readers.entropy]
  exact le_of_eq (by ring_nf)

theorem Counted.lower (h : Counted s F Y) (hb : ExpBound s Y)
    {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1) :
    chance s F (fun w => Y w ≤ y * mean s F Y) ≤ exp (-mean s F Y * entropy y / 16) := by
  apply (h.event hb _ (log y) _ (fun w hw => mul_le_mul_of_nonpos_left hw
    (log_nonpos hy.le hy'))).trans
  rw [exp_log hy,Readers.entropy]
  exact le_of_eq (by ring_nf)

theorem Counted.zero (h : Counted s F Y) (hb : ExpBound s Y) :
    chance s F (fun w => Y w ≤ 0) ≤ exp (-mean s F Y / 16) := by
  apply le_of_tendsto_of_tendsto (prob_limit s F (fun w => Y w ≤ 0))
    (((hb.limit F).neg.div_const 16).rexp)
  refine Eventually.of_forall fun n => ?_
  obtain ⟨I,inst,X,T,hx,ht,hr,eq⟩ := h n
  have e := binary_lower (prior s F (bin n)) hr ht hx le_rfl zero_le_one
  simp only [zero_mul,Readers.entropy,sub_zero,zero_add,mul_one] at e
  unfold trial
  simp_rw [← eq]
  exact e

theorem Counted.of_circuit {I S W : ℕ → Type} [∀ n, Fintype (I n)]
    (c : ∀ n, Circuit (At s F n) Bool (I n) (S n) (W n)) (fuel : ℕ → ℕ)
    (good : ∀ n, I n → List (S n × W n) → Prop)
    (eq : ∀ n b, (∑ i, if good n i ((c n).run (fuel n) i b) then (1:ℝ) else 0) =
      Y (approx s F n b)) : Counted s F Y := by
  intro n
  let out (i : I n) (p : List (S n × W n)) := if good n i p then (1:ℝ) else 0
  refine ⟨I n,inferInstance,_,_,?_,(c n).two (fuel n),(c n).reads (fuel n) out,eq n⟩
  intro i b
  dsimp only [out]
  split <;> simp

end Slots
end Toth
