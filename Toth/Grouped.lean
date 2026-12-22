module

public import Toth.ArcSplit

/-! Sum endpoint coordinates by the preceding marks and estimate the self-products. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

variable {s t : ℝ} {w : World}

def coordPay (F : Finset Site) (p d : Bool) : Pay := fun a _ b M =>
  (F.expect fun x => if x ∈ M then (1:ℝ) else 0) * co d (if p then b else a)

def unitValue (s : ℝ) (p d : Bool) (a : Site) (w : World) :=
  co d (if p then forward s true a w else a)

def subtotal (s : ℝ) (F : Finset Site) (p d : Bool) (a : Site) :=
  payout s Set.univ Set.univ (coordPay F p d) a

theorem subtotal_eq (F : Finset Site) (p d : Bool) (a : Site) (h : Proper s w) :
    subtotal s F p d a w = share s F a w * unitValue s p d a w := by
  rw [subtotal,payout,select_univ,unitValue,forward]
  by_cases k : ∃ n, Arc (plane s w.1) w.2 a n
  · obtain ⟨n,k⟩ := k
    have e (x : Site) : starts s a x w ↔ x ∈ middle (plane s w.1) a n := by
      rw [starts_iff h]
      exact ⟨fun ⟨_,u,v⟩ => (u.unique k) ▸ v,fun v => ⟨n,k,v⟩⟩
    simp only [k.reward_eq (mem_univ n),k.end_eq,coordPay,share,e]
  have e (x : Site) : ¬ starts s a x w := fun v =>
    let ⟨n,u,_⟩ := (starts_iff h).mp v; k ⟨n,u⟩
  rw [reward_zero (fun ⟨n,_,v⟩ => k ⟨n,v⟩)]
  simp [share,e]

theorem unit_eq (h : Proper s w) (p d : Bool) {a x : Site} (u : starts s a x w) :
    unitValue s p d a w = field s p d x w := by
  simp [unitValue,field,z,u.1,endpt,ite_apply,end_starts h u,u.2]

theorem zero_inactive (s : ℝ) (p d : Bool) (x : Site) (w : World) (u : ¬active s x w) :
    field s p d x w = 0 := by simp [field,z,u]

def restricted (s : ℝ) (p d : Bool) (A : Finset Site) (x : Site) (w : World) :=
  if previous s false x w ∈ A then field s p d x w else 0

theorem subtotal_sum (F A : Finset Site) (p d : Bool) (h : Proper s w) :
    ∑ a ∈ A, subtotal s F p d a w = avg F (restricted s p d A) w := by
  simp only [subtotal_eq _ _ _ _ h]
  exact shares_sum F A s w _ (fun x => field s p d x w)
    (fun _ _ => unit_eq h p d) (fun x => zero_inactive _ _ _ _ _)

theorem subtotal_square (F A : Finset Site) (p d : Bool) (h : Proper s w) (H e : ℝ) :
    (2*H*e) * ∑ a ∈ A, subtotal s F p d a w ^ 2 ≤
      H^2 * avg F (portion s F) w + e^2 * (F.expect fun x => field s p d x w ^ 4) := by
  have up := shares_le F A s w (fun a => unitValue s p d a w ^ 4)
    (fun x => field s p d x w ^ 4) (fun _ _ u => by rw [unit_eq h p d u])
    (fun x u => by simp [zero_inactive s p d x w u]) (fun _ => by positivity)
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left (share_cube_le F A s w) (sq_nonneg H))
    (mul_le_mul_of_nonneg_left up (sq_nonneg e)))
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [subtotal_eq _ _ _ _ h]
  linarith only [mul_nonneg (share_nonneg s F a w)
    (sq_nonneg (H * share s F a w - e * unitValue s p d a w ^ 2))]

theorem restricted_meas (s : ℝ) (p d : Bool) (A : Finset Site) (x : Site) :
    Measurable (restricted s p d A x) :=
  Measurable.ite ((measurable_previous s false x) (Finset.measurableSet _))
    (measurable_field s p d x) measurable_const

theorem subtotal_mem (hs : 0 < s) (ht : 1 ≤ t) (F : Finset Site) (p d : Bool) (a : Site) :
    MemLp (subtotal s F p d a) 2 (joint s t) := by
  have m : MemLp (avg F (restricted s p d {a})) 2 (joint s t) := by
    apply avg_lp
    intro x _
    apply (field_mem hs ht p d x).abs.mono' (restricted_meas _ _ _ _ _).aestronglyMeasurable
    filter_upwards with w
    unfold restricted
    split <;> simp
  apply m.ae_eq
  filter_upwards [proper hs t] with w h
  simpa using (subtotal_sum F {a} p d h).symm

theorem abs_expect {I : Type*} (F : Finset I) (g : I → ℝ) :
    |F.expect g| ≤ F.expect fun x => |g x| := by
  rw [Finset.expect_eq_sum_div_card,Finset.expect_eq_sum_div_card,abs_div,
    abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ F.card)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (Nat.cast_nonneg _)

theorem subtotal_limit (hs : 0 < s) (ht : 1 ≤ t) (F : Finset Site) (p d : Bool) :
    Tendsto (fun n => Readers.Var (joint s t)
      (fun w => ∑ a ∈ square n, subtotal s F p d a w)) atTop
      (𝓝 (Readers.Var (joint s t) (avg F (field s p d)))) := by
  have h : MemLp (avg F (fun x w => |field s p d x w|)) 2 (joint s t) :=
    avg_lp fun x _ => (field_mem hs ht p d x).abs
  refine Readers.Var.limit (fun n =>
    Finset.measurable_fun_sum _ fun a _ => payout_meas ..) h (fun n => ?_) ?_
  · filter_upwards [proper hs t] with w hw
    rw [subtotal_sum F _ _ _ hw]
    apply (abs_expect F _).trans
    apply Finset.expect_le_expect
    intro x _
    unfold restricted
    split <;> simp
  filter_upwards [proper hs t] with w hw
  have e : ∀ᶠ n in atTop, ∀ x ∈ F, previous s false x w ∈ square n :=
    (F.eventually_all).mpr fun x _ =>
      (eventually_ge_atTop (span 0 (previous s false x w))).mono fun _ h => within_square h
  filter_upwards [e] with n hn
  rw [subtotal_sum _ _ _ _ hw]
  exact Finset.expect_congr rfl fun x hx => ite_eq_left (hn x hx)

end Marks
end Toth
