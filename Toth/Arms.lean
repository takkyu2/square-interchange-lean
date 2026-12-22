module

public import Toth.Marginal

/-! Unmarked, length-restricted ordered pairs obtained by integrating out the auxiliary cuts. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Arms


def route (π : Site → Site) (D : Set Site) (N : ℕ) (x y : Site) (n : ℕ) :=
  n < N ∧ Long π x (n+1) ∧ π^[n+1] x = y ∧ (middle π x n : Set Site) ⊆ D

def connects (π : Site → Site) (D : Set Site) (N : ℕ) (x y : Site) :=
  ∃ n, route π D N x y n

def pairs (π : Site → Site) (D : Set Site) (N : ℕ) (A B : Finset Site) :=
  (A ×ˢ B).filter fun p => connects π D N p.1 p.2

def cut (π : Site → Site) (D : Set Site) (N : ℕ) (x y : Site) (ξ : Mask) :=
  ∃ n, route π D N x y n ∧ First π ξ x true n

def pay (D : Set Site) (B : Finset Site) : Pay :=
  fun x _ y M => if y ≠ x ∧ y ∈ B ∧ (M : Set Site) ⊆ D then 1 else 0

def value (s : ℝ) (D : Set Site) (N : ℕ) (B : Finset Site) :=
  payout s univ (Iio N) (pay D B)

def awards (s : ℝ) (D : Set Site) (N : ℕ) (A B : Finset Site) (w : World) :=
  ∑ x : ↥A, value s D N B x.val w

def mass (s t : ℝ) (D : Set Site) (N : ℕ) (A B : Finset Site) (ω : Sample) :=
  ∫ ξ, awards s D N A B (ω,ξ) ∂fieldLaw t

variable {π : Site → Site} {D : Set Site} {N : ℕ} {A B : Finset Site} {ξ : Mask}
    {x y : Site} {i j : ℕ} {s t : ℝ}

theorem route.ne (h : route π D N x y i) : y ≠ x :=
  fun he => h.2.1 i (by omega) (h.2.2.1.trans he)

theorem route.unique (hf : Injective π) (h : route π D N x y i) (k : route π D N x y j) :
    i = j := by
  have aux {n m : ℕ} (a : route π D N x y n) (b : route π D N x y m) (e : n ≤ m) :
      n = m := by
    exact Nat.succ.inj (long_distinct hf b.2.1
      (Finset.mem_range.mpr (by omega : n+1 < m+1+1))
      (Finset.mem_range.mpr (by omega : m+1 < m+1+1))
      (a.2.2.1.trans b.2.2.1.symm))
  exact (le_total i j).elim (aux h k) fun a => (aux k h a).symm

theorem route_meas (s : ℝ) (D : Set Site) (N : ℕ) (x y : Site) (n : ℕ) :
    Measurable fun ω => route (plane s ω) D N x y n := by
  have hm : Measurable (fun ω => middle (plane s ω) x n) := middle_meas (measurable_plane s) x n
  exact measurable_const.and ((measurableSet_setOfPred.mp
    (measurable_long (measurable_plane s) x (n+1))).and
    (((measurable_iterate (measurable_plane s) x (n+1)).eq_const y).and
      ((Measurable.of_discrete (f := fun m : Finset Site => (m : Set Site) ⊆ D)).comp hm)))

theorem connects_meas (s : ℝ) (D : Set Site) (N : ℕ) (x y : Site) :
    Measurable fun ω => connects (plane s ω) D N x y :=
  Measurable.exists (route_meas s D N x y)

theorem cut_meas (π : Site → Site) (D : Set Site) (N : ℕ) (x y : Site) :
    Measurable (cut π D N x y) := Measurable.exists fun n =>
  measurable_const.and (first_meas (f := fun _ => π) (fun _ => measurable_const) measurable_id x true n)

theorem route.cut_mass (h : route π D N x y i) (hf : Injective π) (ht : 1 ≤ t) :
    (fieldLaw t).real {ξ | cut π D N x y ξ} = t⁻¹^2 * (1-t⁻¹)^i := by
  have eq : {ξ | cut π D N x y ξ} = {ξ | First π ξ x true i} := by
    ext ξ
    exact ⟨fun ⟨_,k,e⟩ => h.unique hf k ▸ e,fun e => ⟨i,h,e⟩⟩
  rw [eq,first_prob ht hf h.2.1]
  simp [prob]
  ring

theorem pay_bound (D : Set Site) (B : Finset Site) (x : Site) (n : ℕ) (y : Site)
    (M : Finset Site) : |pay D B x n y M| ≤ 1 := by
  unfold pay
  split <;> simp

theorem value_binary (s : ℝ) (D : Set Site) (N : ℕ) (B : Finset Site) (x : Site) (w : World) :
    value s D N B x w = 0 ∨ value s D N B x w = 1 := by
  unfold value payout reward pay
  split
  · split <;> simp
  exact .inl rfl

theorem awards_concentrated (hs : 0 < s) (ht : 1 ≤ t) (D : Set Site) (N : ℕ)
    (A B : Finset Site) : Concentrated (joint s t) (awards s D N A B) :=
  Concentrated.of_bits (X := fun x : A => value s D N B x.val)
    (fun _ => payout_meas ..) (fun x => value_binary s D N B x.val)
    (reader_volume hs ht N univ A zero_le_one (pay_bound D B))

theorem mass_concentrated (hs : 0 < s) (ht : 1 ≤ t) (D : Set Site) (N : ℕ)
    (A B : Finset Site) : Concentrated (law s) (mass s t D N A B) :=
  Concentrated.marginal (ν := fieldLaw t) (awards_concentrated hs ht D N A B)

theorem value_eq (s : ℝ) (D : Set Site) (N : ℕ) (B : Finset Site) (x : Site) (w : World) :
    value s D N B x w = ∑ y ∈ B, if cut (plane s w.1) D N x y w.2 then (1:ℝ) else 0 := by
  unfold value payout
  rw [select_univ]
  by_cases e : ∃ y ∈ B, cut (plane s w.1) D N x y w.2
  · obtain ⟨y,hy,z⟩ := e
    obtain ⟨i,hi,hf⟩ := z
    rw [Finset.sum_eq_single_of_mem y hy,hf.arc.reward_eq (show i ∈ Iio N from hi.1),hi.2.2.1]
    · have u : cut (plane s w.1) D N x y w.2 := ⟨i,hi,hf⟩
      simp [u,pay,hi.ne,hy,hi.2.2.2]
    intro v _ hv
    exact ite_eq_right fun ⟨j,h,he⟩ => hv (h.2.2.1.symm.trans (by
      rw [he.unique hf]; exact hi.2.2.1))
  rw [Finset.sum_eq_zero (fun y hy => ite_eq_right fun h => e ⟨y,hy,h⟩)]
  unfold reward
  split
  · rename_i he
    obtain ⟨hi,ha⟩ := he.choose_spec
    unfold pay
    refine ite_eq_right (fun ⟨hn,hb,hd⟩ => ?_)
    have hf := of_marked ha.1.1 ha.1.2 ha.2 hn
    exact e ⟨_,hb,he.choose,⟨hi,hf.1,rfl,hd⟩,hf⟩
  rfl

theorem awards_eq (s : ℝ) (D : Set Site) (N : ℕ) (A B : Finset Site) (w : World) :
    awards s D N A B w =
      ∑ p ∈ pairs (plane s w.1) D N A B,
        if cut (plane s w.1) D N p.1 p.2 w.2 then (1:ℝ) else 0 := by
  rw [awards,Finset.sum_coe_sort A (fun x => value s D N B x w),pairs,Finset.sum_filter,
    Finset.sum_product]
  simp_rw [value_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : connects (plane s w.1) D N x y
  · simp [h]
  have k : ¬cut (plane s w.1) D N x y w.2 := fun ⟨i,hi,_⟩ => h ⟨i,hi⟩
  simp [h,k]


theorem mass_eq (s t : ℝ) (D : Set Site) (N : ℕ) (A B : Finset Site) (ω : Sample) :
    mass s t D N A B ω =
      ∑ p ∈ pairs (plane s ω) D N A B, (fieldLaw t).real {ξ | cut (plane s ω) D N p.1 p.2 ξ} := by
  let Z (p : Site × Site) : Set Mask := {ξ | cut (plane s ω) D N p.1 p.2 ξ}
  have hm p : MeasurableSet (Z p) := (cut_meas ..).setOf
  have eq (ξ : Mask) : awards s D N A B (ω,ξ) =
      ∑ p ∈ pairs (plane s ω) D N A B, (Z p).indicator (1 : Mask → ℝ) ξ :=
    awards_eq s D N A B (ω,ξ)
  unfold mass
  simp_rw [eq]
  have hi (p : Site × Site) : Integrable ((Z p).indicator (1 : Mask → ℝ)) (fieldLaw t) :=
    (integrable_const (1:ℝ)).indicator (hm p)
  rw [integral_finsetSum _ (fun p _ => hi p)]
  exact Finset.sum_congr rfl fun p _ => integral_indicator_one (hm p)

theorem sandwich (ht : 1 ≤ t) (D : Set Site) (N : ℕ) (A B : Finset Site)
    {ω : Sample} (hf : Injective (plane s ω)) :
    let M := (pairs (plane s ω) D N A B).card
    (t⁻¹^2 * (1-t⁻¹)^N) * M ≤ mass s t D N A B ω ∧
      mass s t D N A B ω ≤ t⁻¹^2 * M := by
  dsimp only
  rw [mass_eq]
  have h0 : 0 ≤ 1-t⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ ht)
  have h1 : 1-t⁻¹ ≤ 1 := sub_le_self _ (inv_nonneg.mpr (zero_le_one.trans ht))
  have eq (c : ℝ) : c * (pairs (plane s ω) D N A B).card =
      ∑ _ ∈ pairs (plane s ω) D N A B, c := by simp [mul_comm]
  rw [eq,eq]
  constructor
  · refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨i,h⟩ := (Finset.mem_filter.mp hp).2
    rw [h.cut_mass hf ht]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1 h.1.le) (sq_nonneg _)
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨i,h⟩ := (Finset.mem_filter.mp hp).2
  rw [h.cut_mass hf ht]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ h0 h1)


def number (s : ℝ) (D : Set Site) (N : ℕ) (A B : Finset Site) (ω : Sample) : ℝ :=
  (pairs (plane s ω) D N A B).card

theorem number_eq (s : ℝ) (D : Set Site) (N : ℕ) (A B : Finset Site) (ω : Sample) :
    number s D N A B ω =
      ∑ p ∈ A ×ˢ B, {w | connects (plane s w) D N p.1 p.2}.indicator (1 : Sample → ℝ) ω := by
  change _ = ∑ p ∈ A ×ˢ B, if connects (plane s ω) D N p.1 p.2 then (1:ℝ) else 0
  rw [Finset.sum_boole]
  rfl

theorem number_meas (s : ℝ) (D : Set Site) (N : ℕ) (A B : Finset Site) :
    Measurable (number s D N A B) := by
  rw [funext (number_eq s D N A B)]
  exact Finset.measurable_fun_sum _ fun p _ =>
    (measurable_const (a := (1:ℝ))).indicator (connects_meas s D N p.1 p.2).setOf

theorem mean_pairs (s : ℝ) (D : Set Site) (N : ℕ) (A B : Finset Site) :
    Integrable (number s D N A B) (law s) ∧
    (∫ w, number s D N A B w ∂law s) =
      ∑ p ∈ A ×ˢ B, (law s).real {ω | connects (plane s ω) D N p.1 p.2} := by
  let E (p : Site × Site) := {ω | connects (plane s ω) D N p.1 p.2}
  have hm p : MeasurableSet (E p) := (connects_meas ..).setOf
  have hi (p : Site × Site) : Integrable ((E p).indicator (1 : Sample → ℝ)) (law s) :=
    (integrable_const (1:ℝ)).indicator (hm p)
  rw [funext (number_eq s D N A B)]
  refine ⟨integrable_finsetSum _ (fun p _ => hi p),?_⟩
  rw [integral_finsetSum _ (fun p _ => hi p)]
  exact Finset.sum_congr rfl fun p _ => integral_indicator_one (hm p)

theorem many_pairs (hs : 0 < s) (ht : 1 ≤ t) (D : Set Site) (N : ℕ) (A B : Finset Site)
    {z : ℝ} (h : z ≤ t⁻¹^2 * (1-t⁻¹)^N * (∫ w, number s D N A B w ∂law s)) :
    (law s).real {ω | t⁻¹^2 * number s D N A B ω ≤ z/4} ≤ Real.exp (-z/64) := by
  have hb := mass_concentrated hs ht D N A B
  have f := (mean_pairs s D N A B).1
  have h' : z ≤ ∫ w, mass s t D N A B w ∂law s := by
    apply h.trans
    rw [← integral_const_mul]
    refine integral_mono_ae (f.const_mul _) hb.finite ?_
    filter_upwards [ae_regular s hs] with ω hω
    exact (sandwich ht D N A B (stable_plane (s := s) hω).1.1).1
  refine le_trans (b := (law s).real {ω | mass s t D N A B ω ≤ z/4}) ?_ (hb.lower h')
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_regular s hs] with ω hω
  exact fun e => (sandwich ht D N A B (stable_plane (s := s) hω).1.1).2.trans e


open Real

theorem no_cut_prob {C : ℝ} (ht : 2 ≤ t) (hn : (N:ℝ) ≤ C*t) :
    exp (-2*C) ≤ (1-t⁻¹)^N := by
  have hp : 0 < t := by linarith
  have hq : 0 < 1-t⁻¹ := by
    rw [sub_pos,inv_lt_one₀ hp]
    linarith
  have h : -log (1-t⁻¹) ≤ 2/t := by
    rw [← log_inv]
    apply (log_le_sub_one_of_pos (inv_pos.mpr hq)).trans
    have ht' : 0 < t - 1 := by linarith
    field_simp
    nlinarith
  rw [← log_le_log_iff (exp_pos _) (pow_pos hq _),log_exp,log_pow]
  have e : (N:ℝ) * (2/t) ≤ 2*C := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N)]

theorem internal_arms (hs : 0 < s) (ht : 2 ≤ t) (D : Set Site) (N : ℕ) (A B : Finset Site)
    {a C Z : ℝ} (ha : 0 ≤ a) (hz : 0 < Z) (hn : (N:ℝ) ≤ C*t)
    (size : (Z*t)^2 ≤ (A.card : ℝ)*B.card)
    (h : ∀ x ∈ A, ∀ y ∈ B, a / Z ≤ (law s).real {ω | connects (plane s ω) D N x y}) :
    let c := a * exp (-2*C)
    (law s).real {ω | t⁻¹^2 * number s D N A B ω ≤ c*Z/4} ≤ exp (-(c*Z)/64) := by
  dsimp only
  refine many_pairs hs (by linarith) D N A B ?_
  have hp : 0 < t := by linarith
  have low : (Z*t)^2 * (a/Z) ≤ ∫ w, number s D N A B w ∂law s := by
    rw [(mean_pairs ..).2]
    apply (mul_le_mul_of_nonneg_right size (div_nonneg ha hz.le)).trans
    have eq : (A.card:ℝ)*B.card * (a/Z) = ∑ _ ∈ A ×ˢ B, a/Z := by simp [Finset.card_product]
    rw [eq]
    exact Finset.sum_le_sum fun p hp => h _ (Finset.mem_product.mp hp).1 _ (Finset.mem_product.mp hp).2
  have he : a * exp (-2*C) * Z = t⁻¹^2 * exp (-2*C) * ((Z*t)^2 * (a/Z)) := by
    field_simp
  rw [he]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (no_cut_prob ht hn) (sq_nonneg _)) low
    (by positivity) (mul_nonneg (sq_nonneg _) ((exp_pos _).le.trans (no_cut_prob ht hn)))


end Arms
end Marks
end Toth
