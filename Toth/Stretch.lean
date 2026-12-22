module

public import Toth.Dilation

/-! An order-preserving family of time changes, acting from either end and controlling the total likelihood. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Change

open Function Real


abbrev Knob := Icc (1:ℝ) 2
structure Stretch (I J : Set U) (q : ℝ) where
  f : Knob → U → U
  g : Knob → U → ℝ≥0∞
  rate : U → ℝ
  pos : 0 ≤ q
  small : 4*q ≤ 1
  law : ∀ t, Rule volume (f t) (g t)
  affine : ∀ t x, (f t x).val = x.val + t.val * rate x
  away : ∀ t x, x ∉ J → f t x = x
  gap : ∀ t x y, x ≤ y → y.val-x.val ≤ 2*((f t y).val-(f t x).val)
  bound : ∀ t x, ENNReal.ofReal (1-2*q) * 2^(if x ∈ I then 1 else 0 : ℕ) ≤ g t x

variable {I J : Set U} {q : ℝ} {a b c : U}


variable {L : ℝ}

theorem amplify (l : 1 ≤ L) (p : 4*(L*q) ≤ 1) (x : 0 ≤ q) (t : Knob) :
    1 ≤ t.val*L ∧ 2*(t.val*L)*q ≤ 1 := by
  refine ⟨one_le_mul_of_one_le_of_one_le t.property.1 l,?_⟩
  have i := mul_le_mul_of_nonneg_right t.property.2 (mul_nonneg (zero_le_one.trans l) x)
  linarith

def Shape.surge (h : Shape a b c q) (l : 1 ≤ L) (p : 4*(L*q) ≤ 1) :
    Stretch (Ioo a b) (Ioo a c) (L*q) where
  f t := h.warp (amplify l p h.pos t)
  g t := slope a b c q (t.val*L)
  rate x := L * height a b c q x
  pos := mul_nonneg (zero_le_one.trans l) h.pos
  small := p
  law t := h.rule (amplify l p h.pos t)
  affine t x := by unfold Shape.warp shift;simp [mul_assoc]
  away t x j := by
    apply Subtype.ext
    change x.val+t.val*L*height a b c q x = x.val
    rcases le_or_gt x a with v|v
    · rw [h.low v,mul_zero,add_zero]
    rw [h.high (le_of_not_gt fun u => j ⟨v,u⟩),mul_zero,add_zero]
  gap t _ _ k := h.gap (amplify l p h.pos t) k
  bound t x := by
    have u := amplify l p h.pos t
    have z := mul_nonneg (zero_le_one.trans l) h.pos
    have v : ENNReal.ofReal (1-2*(L*q)) ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
    by_cases w : x ∈ Ioc a b
    · rw [slope,ite_eq_left w]
      have j : (2:ℝ≥0∞) ≤ ENNReal.ofReal (1+t.val*L) := by
        rw [← ENNReal.ofReal_ofNat (n := 2)]
        exact ENNReal.ofReal_le_ofReal (by linarith [u.1])
      refine le_trans (mul_le_of_le_one_left' v) (le_trans ?_ j)
      split <;> norm_num
    rw [slope,ite_eq_right w,ite_eq_right (show x ∉ Ioo a b from fun e => w ⟨e.1,e.2.le⟩),
      pow_zero,mul_one]
    split
    · exact ENNReal.ofReal_le_ofReal (by linarith [mul_le_mul_of_nonneg_right t.property.2 z])
    exact v

def Shape.stretch (h : Shape a b c q) : Stretch (Ioo a b) (Ioo a c) q :=
  (one_mul q) ▸ h.surge (le_refl 1) (by simpa using h.small)

def Bonus (z : Stretch I J q) (L : ℝ) :=
  ∀ t x, x ∈ I → ENNReal.ofReal L ≤ z.g t x

theorem Shape.bonus (h : Shape a b c q) (l : 1 ≤ L) (p : 4*(L*q) ≤ 1) :
    Bonus (h.surge l p) L := by
  intro t x v
  change _ ≤ slope a b c q (t.val*L) x
  rw [slope,ite_eq_left (show x ∈ Ioc a b from ⟨v.1,v.2.le⟩)]
  exact ENNReal.ofReal_le_ofReal (by
    linarith [mul_le_mul_of_nonneg_right t.property.1 (zero_le_one.trans l)])

theorem reflect_rule : Rule volume unitInterval.symm (fun _ => 1) := by
  have t := unitInterval.measurePreserving_symm
  exact ⟨t.measurable,measurable_const,fun f k => by simpa using t.lintegral_comp k⟩

def Stretch.flip (z : Stretch I J q) :
    Stretch (unitInterval.symm ⁻¹' I) (unitInterval.symm ⁻¹' J) q where
  f t x := unitInterval.symm (z.f t (unitInterval.symm x))
  g t x := z.g t (unitInterval.symm x)
  rate x := -z.rate (unitInterval.symm x)
  pos := z.pos
  small := z.small
  law t := by
    simpa [Function.comp_def] using (reflect_rule.next (z.law t)).next reflect_rule
  affine t x := by
    change 1 - _ = _
    rw [z.affine]
    change 1 - (1-x.val+t.val*_) = _
    ring
  away t x h := by rw [z.away t _ h,unitInterval.symm_symm]
  gap t x y h := by
    have l := z.gap t _ _ (unitInterval.strictAnti_symm.antitone h)
    change 1-x.val-(1-y.val) ≤ 2*(_-_) at l
    change _ ≤ 2*(1-_- (1-_))
    linarith
  bound t x := z.bound t _

theorem Stretch.strict (z : Stretch I J q) (t : Knob) : StrictMono (z.f t) := by
  intro x y i
  change (z.f t x).val < (z.f t y).val
  linarith [z.gap t x y i.le,show x.val < y.val from i]

theorem tick_prod {M : Type*} [CommMonoid M] (F : Finset Edge) (u : Layer) (g : Tick → M) :
    (∏ t ∈ ticks F u, g t) = ∏ e ∈ F, ∏ j ∈ Finset.range (u e).1, g (e,j) := by
  rw [ticks,Finset.prod_biUnion]
  · exact Finset.prod_congr rfl fun e _ =>
      Finset.prod_image (fun _ _ _ _ i => (Prod.mk.inj i).2)
  intro i _ j _ d
  refine Finset.disjoint_left.mpr ?_
  intro x h k
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨_,_,eq⟩ := Finset.mem_image.mp k
  exact d (Prod.mk.inj eq).1.symm

open Slots
def active (I : Set U) (F : Finset Edge) (u : Layer) :=
  (ticks F u).filter fun t => time u t ∈ I

theorem Stretch.factor (z : Stretch I J q) (t : Knob)
    (F : Finset Edge) (ω : Sample) (i : ℕ) :
    ENNReal.ofReal (1-2*q)^(ticks F (ω i)).card * 2^(active I F (ω i)).card ≤
      factorAt i F (z.g t) ω := by
  let E := ticks F (ω i)
  have eq : factorAt i F (z.g t) ω = ∏ x ∈ E, z.g t (time (ω i) x) := by
    unfold E
    rw [tick_prod]
    rfl
  rw [eq]
  have k := Finset.prod_le_prod (s := E) (fun x _ => z.bound t (time (ω i) x))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow_eq_pow_sum] at k
  simpa [active,E,← Finset.sum_filter] using k


theorem Stretch.gain (z : Stretch I J q) (t : Knob)
    {F : Finset Edge} {ω : Sample} {i n : ℕ}
    (h : 4*q*(ticks F (ω i)).card ≤ 1)
    (k : n+1 ≤ (active I F (ω i)).card) :
    2^n ≤ factorAt i F (z.g t) ω := by
  have a : 0 ≤ 1-2*q := by linarith [z.small]
  have b : 1 ≤ (1-2*q)^(ticks F (ω i)).card * 2 := by
    have e := one_add_mul_le_pow (show -2 ≤ -(2*q) by linarith) (ticks F (ω i)).card
    rw [← sub_eq_add_neg] at e
    linarith
  have r := ENNReal.ofReal_le_ofReal b
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow a,ENNReal.ofReal_ofNat,
    ENNReal.ofReal_one] at r
  refine le_trans ?_ (z.factor t F ω i)
  calc
    _ ≤ _ := le_mul_of_one_le_left' r
    _ = ENNReal.ofReal (1-2*q)^(ticks F (ω i)).card * 2^(n+1) := by rw [mul_assoc,pow_succ']
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) k) bot_le


variable {z : Stretch I J q}

theorem Bonus.flip (h : Bonus z L) : Bonus z.flip L :=
  fun t x e => h t (unitInterval.symm x) e

theorem Bonus.atTime (h : Bonus z L) (t : Knob) (x : U) :
    ENNReal.ofReal (1-2*q) * ENNReal.ofReal L^(if x ∈ I then 1 else 0 : ℕ) ≤ z.g t x := by
  by_cases w : x ∈ I
  · rw [ite_eq_left w,pow_one]
    exact (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (by linarith [z.pos]))).trans
      (h _ _ w)
  simpa [w] using z.bound t x

theorem Bonus.gain (h : Bonus z L) (t : Knob) {F : Finset Edge} {ω : Sample} {i n : ℕ}
    (l : 1 ≤ L) (k : n ≤ (active I F (ω i)).card)
    (p : 4*q*(ticks F (ω i)).card ≤ 1) :
    ENNReal.ofReal L ^ n ≤ 2 * factorAt i F (z.g t) ω := by
  let E := ticks F (ω i)
  have e := Finset.prod_le_prod (s := E) (fun x _ => h.atTime t (time (ω i) x))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow_eq_pow_sum] at e
  have e' : ENNReal.ofReal (1-2*q)^E.card * ENNReal.ofReal L^(active I F (ω i)).card ≤
      factorAt i F (z.g t) ω := by
    have eq : factorAt i F (z.g t) ω = ∏ x ∈ E, z.g t (time (ω i) x) := by
      unfold E
      rw [tick_prod]
      rfl
    rw [eq]
    simpa [active,E,← Finset.sum_filter] using e
  have a : 0 ≤ 1-2*q := by linarith [z.small]
  have b : 1 ≤ 2 * (1-2*q)^E.card := by
    have u := one_add_mul_le_pow (show -2 ≤ -(2*q) by linarith) E.card
    rw [← sub_eq_add_neg] at u
    change 4*q*(E.card:ℝ) ≤ _ at p
    linarith
  have r := ENNReal.ofReal_le_ofReal b
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow a,ENNReal.ofReal_ofNat,
    ENNReal.ofReal_one] at r
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e' bot_le)
  rw [← mul_assoc]
  exact (pow_le_pow_right₀ (ENNReal.one_le_ofReal.mpr l) k).trans (le_mul_of_one_le_left' r)


end Change
end Toth
