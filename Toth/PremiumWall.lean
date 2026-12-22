module

public import Toth.Imbalance

/-! Bookkeeping for the coarse redraw. Only cells on the boundary pay for a previously short fixed gap. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

namespace Account

open Slots Slots.Cuts MeasureTheory Wiring Records Records.Given
open scoped ENNReal

namespace Renewal

open Real Filter

variable {s : ℝ} {D A B : Finset Site} {ω ζ ξ η : Sample} {X : Finset Edge}
  {C : Set Site} {H W : Group} {p v : Score} {k : ℝ≥0∞} {d b : ℕ}

open Toth.Change
variable {c e : Layer} {F V : Finset Edge} {u t : Tick}
  {T : Finset U} {n N : ℕ} {a r : ℝ}

open Shell
variable {m L j : ℕ} {Y : Finset Site → ℕ}


variable {R T Q : ℝ} {G : Group}

theorem expFee_add (x y : ℝ) : expFee (x+y) = expFee x * expFee y := by
  unfold expFee
  rw [exp_add,ENNReal.ofReal_mul (exp_pos _).le]

theorem expFee_mono {x y : ℝ} (e : x ≤ y) : expFee x ≤ expFee y :=
  ENNReal.ofReal_le_ofReal (exp_le_exp.mpr e)

theorem expFee_pow (x : ℝ) (n : ℕ) : (expFee x)^n = expFee (n*x) := by
  unfold expFee
  rw [exp_nat_mul,ENNReal.ofReal_pow (exp_pos _).le]

theorem expFee_sum {X : Type*} (F : Finset X) (f : X → ℝ) :
    expFee (∑ i ∈ F, f i) = ∏ i ∈ F, expFee (f i) := by
  unfold expFee
  rw [Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]

theorem expFee_factor (x : ℝ) : expFee x + expFee x ≤ expFee (x+1) := by
  have k : (2:ℝ≥0∞) ≤ expFee 1 := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp 1])
  rw [← mul_two,expFee_add]
  exact mul_le_mul_of_nonneg_left k bot_le

def denomination (R y : ℝ) := ⌈exp (R+y)⌉₊

theorem denom_cap (r : 0 ≤ R) (u : 0 ≤ Q) :
    (denomination R Q:ℝ) ≤ exp (R+Q+1) := by
  rw [denomination,exp_add _ 1]
  have p : 1 ≤ exp (R+Q) := one_le_exp_iff.mpr (by positivity)
  nlinarith [Nat.ceil_lt_add_one (exp_pos (R+Q)).le,add_one_le_exp 1]

theorem denom_low (R : ℝ) (u : 0 ≤ Q) : exp R ≤ (denomination R Q:ℝ) :=
  (exp_le_exp.mpr (le_add_of_nonneg_right u)).trans (Nat.le_ceil _)

def exponent (s : ℝ) (A : Finset Site) (C : Set Site) (ω : Sample) (d : ℕ) :=
  max (89*d*A.card)
    (pieces s*(core A).card + ticksTotal s A ω * (2*effort s A C ω d))

theorem expensive (r : 0 ≤ R) (u : 0 ≤ T) (j : (exponent s A C ω d:ℝ) ≤ Q) :
    fullFee s A C ω d (denomination R T) ≤ expFee (Q*(R+T+1)+1) := by
  have o (i : ℕ) (k : i ≤ exponent s A C ω d) :
      ENNReal.ofReal ((denomination R T:ℝ)^i) ≤ expFee (Q*(R+T+1)) := by
    refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (denom_cap r u) i)).trans ?_
    rw [← exp_nat_mul]
    exact expFee_mono (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr k).trans j)
      (by positivity))
  exact (add_le_add (o _ (le_max_left ..)) (o _ (le_max_right ..))).trans (expFee_factor _)

def wallLoss (s : ℝ) (G : Group) (a : ℝ) (L : ℕ) (ω : Sample) (A : Finset Site) : ℝ :=
  if A ∈ G then 0 else deficit s A a L ω

theorem loss_nn (s : ℝ) (G : Group) (a : ℝ) (L : ℕ) (ω : Sample) (A : Finset Site) :
    0 ≤ wallLoss s G a L ω A := by unfold wallLoss;split <;> positivity

theorem relief (u : G ⊆ H) (s : ℝ) (a : ℝ) (L : ℕ) (ω : Sample) :
    ∑ A ∈ H, wallLoss s G a L ω A = load s H a L ω - load s G a L ω := by
  have e : (∑ A ∈ H, wallLoss s G a L ω A) =
      ∑ A ∈ H \ G, (deficit s A a L ω:ℝ) := by
    rw [show H \ G = H.filter (fun A => A ∉ G) by ext;simp,Finset.sum_filter]
    exact Finset.sum_congr rfl fun A _ => by by_cases t : A ∈ G <;> simp [wallLoss,t]
  rw [e,eq_sub_iff_add_eq,load,load,Finset.sum_sdiff u]

structure Allowance (s : ℝ) (A : Finset Site) (C : Set Site) (ω : Sample) (d : ℕ)
    (R Q : ℝ) : Prop where
  short : Short A d
  diam : 1 ≤ d
  base : 8 ≤ exp R
  room : (d:ℝ) ≤ exp R
  cap : (↑(A.card*2 : ℕ) : ℝ) ≤ exp R
  edges : ((core A).card:ℝ) ≤ exp R
  work : (effort s A C ω d:ℝ) ≤ exp R
  price : (exponent s A C ω d:ℝ) ≤ Q

theorem Allowance.pay (h : Allowance s A C ω d R Q)
    (g : ∀ A ∈ G, walls A ⊆ F) (q : Quota s F V n (exp R) a ω) (ea : a ≤ 1)
    (t : A ∉ G → (gates s ω A C).card + 1 < A.card ∧ Separated s A ω (width a L)) :
    let u := wallLoss s G a L ω A
    let y := a * exp (-u)
    let b := denomination R u
    Budget s A C F ω d y b ∧ (effort s A C ω d:ℝ) ≤ b ∧ y ≤ a := by
  intro u y b
  have m : exp R ≤ (b:ℝ) := denom_low R (loss_nn ..)
  have ly : y ≤ a := mul_le_of_le_one_right q.pos.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (loss_nn ..)))
  refine ⟨⟨ly.trans ea,h.base.trans m,q.fee.trans m,h.diam,Nat.cast_le.mp (h.room.trans m),
    Nat.cast_le.mp (h.cap.trans m),Nat.cast_le.mp (h.edges.trans m),?_,h.short,?_,?_⟩,
    h.work.trans m,ly⟩
  · have e : exp (R+u) ≤ (b:ℝ) := Nat.le_ceil _
    apply q.width.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right e (mul_nonneg (by positivity)
      (mul_nonneg q.pos.le (exp_pos _).le)) : _ ≤ (b:ℝ)*((rate s:ℝ)*y))
    change _ ≤ exp (R+u)*((rate s:ℝ)*(a*exp (-u)))
    rw [exp_add,exp_neg]
    field_simp
    exact le_rfl
  · exact or_iff_not_imp_left.mpr fun e => (t fun w => e (g A w)).1
  · intro i k
    by_cases e : A ∈ G
    · have h0 : ticks (walls A \ F) (ω i) = ∅ := by
        ext x
        simp [mem_ticks,Finset.sdiff_eq_empty_iff_subset.mpr (g A e)]
      simp [Gapped,h0]
    have h0 : ticks (walls A \ F) (ω i) ⊆ ticks (walls A) (ω i) :=
      fun _ v => mem_ticks.mpr ⟨(Finset.mem_sdiff.mp (mem_ticks.mp v).1).1,(mem_ticks.mp v).2⟩
    have f := deficit_best (t e).2 i k
    have j : y = width a (deficit s A a L ω) := by simp [y,u,wallLoss,e,width]
    rw [j]
    exact ⟨fun _ z => f.1 _ (h0 z),fun _ v _ w => f.2 _ (h0 v) _ (h0 w)⟩



variable {P₀ : ℝ}

theorem price_product (h : G ⊆ H) (r : 0 ≤ R)
    (z : ∀ A ∈ H, Allowance s A C ω d R P₀)
    (w : ∀ A ∈ H, A ∉ G → (exponent s A C ω d:ℝ) ≤ Q) :
    (∏ A ∈ H, fullFee s A C ω d (denomination R (wallLoss s G a L ω A))) ≤
    expFee (H.card*(P₀*(R+1)+1)+Q*(load s H a L ω - load s G a L ω)) := by
  rw [← relief h,Finset.mul_sum,← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib,
    expFee_sum]
  refine Finset.prod_le_prod fun A e => (expensive r (loss_nn s G a L ω A)
    (le_refl (exponent s A C ω d:ℝ))).trans (expFee_mono ?_)
  have u : (exponent s A C ω d:ℝ)*wallLoss s G a L ω A ≤ Q*wallLoss s G a L ω A := by
    by_cases b : A ∈ G
    · simp [wallLoss,b]
    exact mul_le_mul_of_nonneg_right (w A e b) (loss_nn ..)
  linarith [mul_le_mul_of_nonneg_right (z A e).price (by positivity : 0 ≤ R+1)]



def basePrice (s : ℝ) (F : Finset Edge) (n : ℕ) (H : Group) (R Q X : ℝ) :=
  ((↑((2*n+1)*(pieces s*F.card) : ℕ) : ℝ)*R + H.card*(Q*(R+1)+1)) +
  H.card*R + X

theorem price_total {X : ℝ} (h : G ⊆ H) (r : 0 ≤ R)
    (z : ∀ A ∈ H, Allowance s A C ω d R P₀)
    (w : ∀ A ∈ H, A ∉ G → (exponent s A C ω d:ℝ) ≤ Q) (o : (W.card:ℝ)+1 ≤ exp R) :
    reserveFee s F n (exp R) *
      ((∏ A ∈ H, fullFee s A C ω d (denomination R (wallLoss s G a L ω A))) *
        size W^H.card * expFee X) ≤
    expFee (basePrice s F n H R P₀ X + Q*(load s H a L ω - load s G a L ω)) := by
  have l : size W ≤ expFee R := by
    unfold size expFee
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by simpa using o)
  refine (mul_le_mul_right (mul_le_mul_left (mul_le_mul' (price_product h r z w)
    (pow_le_pow_left₀ bot_le l H.card)) _) _).trans ?_
  rw [reserveFee,← exp_nat_mul,expFee_pow]
  change expFee _ * _ ≤ _
  rw [← expFee_add,← expFee_add,← expFee_add]
  apply expFee_mono
  unfold basePrice
  exact le_of_eq (by ring)


end Renewal
end Account
end Room
end Trace
end Toth
