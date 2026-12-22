module

public import Toth.ClosedCells
public import Toth.OpenCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Input estimates at a single width, and the two separate contraction arguments. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit


/-- Cost bounds common to the two local comparisons. The real d bounds
a period band mass and carries the error of a local modification. -/
structure Inputs (s η d g : ℝ) (r b : ℕ) : Prop where
  eta : 0 < η
  small : η ≤ 1
  pos : 0 < d
  power : η ≤ d^3
  error : g ≤ d
  mass : Cycles.lengths s (Cycles.band (η^2*vol r) b) ≤ d

def ClosedStep (s q C : ℝ) (L H : ℕ) (g : ℕ → ℝ) (r : ℕ) :=
  ∀ (η d : ℝ) (b b' : ℕ), 1 ≤ b → b + H*2^(2*(r+L)) ≤ b' →
    Inputs s η d (g r) (r+L) b' →
    S s (r+L) b ≤ q*S s (r-1) b' + C*d^3

def OpenStep (s q C : ℝ) (L H : ℕ) (g : ℕ → ℝ) (r : ℕ) :=
  ∀ (t η d : ℝ) (b b' : ℕ), 2 ≤ t → 4 ≤ b → b + H*2^(2*(r+L)) ≤ b' →
    Inputs s η d (g r) (r+L) b' → vol (r+L)/t ≤ η → 2*t/b ≤ η →
    S s (r-1) b' ≤ d^3 → T s t (r+L) ≤ q*T s t (r-1) + C*d^2

/-- The hypotheses here are local at a single spatial scale. -/
structure Steps (s q C : ℝ) (u w L H : ℕ) (g : ℕ → ℝ) : Prop where
  q0 : 0 ≤ q
  q1 : q < 1
  cost : 0 ≤ C
  nn : ∀ n, 0 ≤ g n
  sum : Summable g
  step : ∀ᶠ r in atTop, Dyadic.good s u w r →
    ClosedStep s q C L H g r ∧ OpenStep s q C L H g r

def Access (s : ℝ) (u w M : ℕ) (g : ℕ → ℝ) :=
  ∀ᶠ j in atTop, ∀ r, j ≤ 3*r → 2*r+2*M*span j ≤ j → Dyadic.good s u w r →
    ∀ t ∈ Set.Icc (2^(j+1):ℝ) (2^(j+2)), ∀ x ∈ cell r, ∀ y ∈ cell r,
      Realizes s t x y (g r + tinyCost j)

def factor (q C : ℝ) := 1 + C/(1-q)

variable {s q C d t a : ℝ} {u w L H M P A n k j b : ℕ} {g : ℕ → ℝ}

theorem factor_ge (h : q < 1) (hc : 0 ≤ C) : 1 ≤ factor q C :=
  le_add_of_nonneg_right (div_nonneg hc (sub_nonneg.mpr h.le))

theorem repeat_bound (h : q < 1) (hq : 0 ≤ q) (hc : 0 ≤ C) (hd : 0 ≤ d)
    (f : ℕ → ℝ) (hf : f 0 ≤ 1) (hs : ∀ i < n, f (i+1) ≤ q*f i + C*d) :
    f n ≤ q^n + C/(1-q)*d := by
  have hp : 0 < 1-q := sub_pos.mpr h
  induction n with
  | zero => rw [pow_zero]; exact hf.trans (le_add_of_nonneg_right (by positivity))
  | succ n ih =>
    have e := mul_le_mul_of_nonneg_left (ih (fun i hi => hs i (by omega))) hq
    rw [pow_succ']
    have a : C*d = C/(1-q)*d - q*(C/(1-q)*d) := by
      field_simp
    linarith only [hs n (by omega),e,a]

theorem factor_bound (h : q < 1) (hq : 0 ≤ q) (hc : 0 ≤ C) (hd : 0 ≤ d)
    (f : ℕ → ℝ) (hf : f 0 ≤ 1) (hs : ∀ i < n, f (i+1) ≤ q*f i + C*d)
    (hp : q^n ≤ d) : f n ≤ factor q C * d := by
  unfold factor
  linarith only [repeat_bound h hq hc hd f hf hs,hp]

theorem steps_power (hq : 0 ≤ q) (hP : q^P ≤ ((2:ℝ)^6)⁻¹) (j : ℕ) :
    q^(depth P j) ≤ slack j := by
  rw [depth,pow_mul,slack,pow_mul,← inv_pow]
  exact pow_le_pow_left₀ (pow_nonneg hq _) hP _

theorem time_lower (ht : (2:ℝ)^(j+1) ≤ t) : 2 ≤ t := by
  rw [pow_succ'] at ht
  exact (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2)
    (one_le_pow₀ (by norm_num))).trans ht

theorem start_four (j : ℕ) : 4 ≤ start j := by
  have := span_pos j
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ j+9*span j by omega)

theorem Inputs.mono (h : Inputs s a d t n b) {e : ℝ} (he : d ≤ e) : Inputs s a e t n b :=
  ⟨h.eta,h.small,h.pos.trans_le he,h.power.trans (pow_le_pow_left₀ h.pos.le he _),
    h.error.trans he,h.mass.trans he⟩

theorem Room.inputs (h : Room s A (M+L) j n) (hw : ∀ i, 0 ≤ g i) (hs : Summable g)
    (hb : b ≤ ceiling j) :
    Inputs s (slack j) (Bands.outlay s (A+12) g j) (g n) (n+L) b :=
  ⟨slack_pos j,slack_one j,outlay_pos s _ hw j,
    (slack_cube j).le.trans (pow_le_pow_left₀ (tiny_pos j).le (outlay_low s _ hw j) _),
    h.outlay hw hs,h.up.period hw hb⟩

variable {r : ℕ → ℕ}

theorem Ladder.increase (a : Ladder s u w A M L j k r) {i p : ℕ} (hi : p ≤ i) (hk : i < k) :
    r p ≤ r i := by
  induction i,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    have := a.next i hk
    exact (ih (by omega)).trans (by omega)

theorem Ladder.intermediate (a : Ladder s u w A M L j k r) {i : ℕ} (h : i+1 < k) :
    r i + L ≤ r (i+1)-1 := by
  have := a.next i h
  omega

theorem b_first (j H i : ℕ) : start j ≤ allot j H i := Nat.le_add_right ..

theorem smaller (h : q < 1) (hc : 0 ≤ C) (hd : 0 < d) :
    factor q C*d^3 ≤ (factor q C*d)^3 := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (factor_ge h hc) (by decide))
    (pow_nonneg hd.le _)

theorem closed_run (a : Ladder s u w A M L j (2*n+1) r)
    (hs : 0 < s) (hq : 0 ≤ q) (hl : q < 1) (hc : 0 ≤ C)
    (hw : ∀ i, 0 ≤ g i) (hg : Summable g) (hP : q^n ≤ slack j)
    (hb : allot j H (n+1) ≤ ceiling j)
    (h : ∀ i < n, ClosedStep s q C L H g (r i)) :
    S s (r n-1) (allot j H 1) ≤ (factor q C * outlay s (A+12) g j)^3 := by
  let d := outlay s (A+12) g j
  have hp : 0 < d := outlay_pos s _ hw j
  let f := fun i => S s (r i-1) (allot j H (n+1-i))
  have step (i) (hi : i < n) : f (i+1) ≤ q*f i + C*d^3 := by
    have ha := a.room i (by omega)
    have t := ha.inputs hw hg ((allot_mono j H (show n+1-i ≤ n+1 by omega)).trans hb)
    refine (S_anti hs (a.intermediate (show i+1 < 2*n+1 by omega)) _).trans
      (h i hi _ _ _ _ ((start_pos j).trans_le (b_first ..)) ?_ t)
    rw [show n+1-i = n+1-(i+1)+1 by omega]
    exact allot_grow ha.up _ _
  have e : q^n ≤ d^3 := hP.trans ((slack_cube j).le.trans
    (pow_le_pow_left₀ (tiny_pos _).le (outlay_low s _ hw j) _))
  have u := (factor_bound hl hq hc (pow_nonneg hp.le 3) f (S_one ..) step e).trans
    (smaller hl hc hp)
  unfold f at u
  rwa [show n+1-n=1 by omega] at u


theorem open_run (a : Ladder s u w A M L j (2*n+1) r)
    (hs : 0 < s) (hq : 0 ≤ q) (hl : q < 1) (hc : 0 ≤ C)
    (hw : ∀ i, 0 ≤ g i) (hg : Summable g) (hP : q^n ≤ slack j)
    (hb : allot j H 1 ≤ ceiling j) (hm : 4 ≤ M)
    (ht : t ∈ Set.Icc (2^(j+1):ℝ) (2^(j+2)))
    (hd : outlay s (A+12) g j ≤ d)
    (hcube : S s (r n-1) (allot j H 1) ≤ d^3)
    (h : ∀ i < n, OpenStep s q C L H g (r (n+i))) :
    T s t (r (2*n)) ≤ factor q C * d^2 := by
  let f := fun i => T s t (r (n+i)-1)
  have step (i) (hi : i < n) : f (i+1) ≤ q*f i + C*d^2 := by
    have ha := a.room (n+i) (by omega)
    have hv := ha.inputs hw hg hb
    have el := a.intermediate (show (n+i)+1 < 2*n+1 by omega)
    have ge : r n ≤ r (n+i) := a.increase (by omega) (by omega)
    refine (T_anti hs el t).trans (h i hi _ _ _ (start j) _ (time_lower ht.1)
      (start_four _) ?_ (hv.mono hd) (ha.up.time hm ht.1) (wait_le ht.2 le_rfl) ?_)
    · simpa only [allot,zero_mul,zero_add,add_zero] using allot_grow ha.up H 0
    exact (S_anti hs (Nat.sub_le_sub_right ge 1) _).trans hcube
  have e : q^n ≤ d^2 := hP.trans ((slack_sq j).trans
    (pow_le_pow_left₀ (tiny_pos _).le ((outlay_low s _ hw j).trans hd) _))
  have k := factor_bound hl hq hc (sq_nonneg d) f (T_one ..) step e
  exact (T_anti hs (show r (n+n)-1 ≤ r (2*n) by rw [two_mul]; omega) t).trans k

def costFactor (q C : ℝ) := (Cycles.price + factor q C + 3) * factor q C

theorem costFactor_ge (hl : q < 1) (hc : 0 ≤ C) : 2 ≤ costFactor q C := by
  have k := factor_ge hl hc
  have a := Cycles.price_pos
  unfold costFactor
  nlinarith

theorem ladder_occupation (a : Ladder s u w A M L j (2*n+1) r)
    (hs : 0 < s) (z : Steps s q C u w L H g)
    (hP : q^n ≤ slack j) (hb : allot j H (n+1) ≤ ceiling j) (hm : 4 ≤ M)
    (ht : t ∈ Set.Icc (2^(j+1):ℝ) (2^(j+2)))
    (h : ∀ i < 2*n+1, ClosedStep s q C L H g (r i) ∧ OpenStep s q C L H g (r i)) :
    Occupation s t (cell (r (2*n))) (costFactor q C * outlay s (A+12) g j) := by
  let d := factor q C * outlay s (A+12) g j
  have p := outlay_pos s (A+12) z.nn j
  have k := factor_ge z.q1 z.cost
  have e : outlay s (A+12) g j ≤ d := le_mul_of_one_le_left p.le k
  have hp : 0 < d := p.trans_le e
  have hd : S s (r n-1) (allot j H 1) ≤ d^3 :=
    closed_run a hs z.q0 z.q1 z.cost z.nn z.sum hP hb (fun i hi => (h i (by omega)).1)
  have hb' := (allot_mono j H (show 1 ≤ n+1 by omega)).trans hb
  have ht' := open_run a hs z.q0 z.q1 z.cost z.nn z.sum hP hb' hm ht e hd
    (fun i hi => (h (n+i) (by omega)).2)
  have hr := (a.room (2*n) (by omega)).lower
  have hR : r n ≤ r (2*n) := a.increase (by omega) (by omega)
  have h1 := b_first j H 1
  let K := Cycles.price + factor q C + 3
  have hk : 2 ≤ K := by unfold K; linarith only [k,Cycles.price_pos]
  have hu : K ≤ K^2 := le_self_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans hk) (by decide)
  rw [costFactor,mul_assoc]
  refine hr.occupation hs hm ht hp ((outlay_low s _ z.nn _).trans e)
    (mul_le_mul_of_nonneg_right hk hp.le) ?_ ?_ ?_ ((hr.period z.nn (h1.trans hb')).trans e)
  · change _ ≤ (K*d)^2
    rw [mul_pow K d]
    exact mul_le_mul_of_nonneg_right (show Cycles.price ≤ K^2 by unfold K at hu ⊢; linarith only [hu,k,Cycles.price_pos])
      (sq_nonneg _)
  · change _ ≤ (K*d)^2
    rw [mul_pow K d]
    exact ht'.trans (mul_le_mul_of_nonneg_right
      (show factor q C ≤ K^2 by unfold K at hu ⊢; linarith only [hu,k,Cycles.price_pos]) (sq_nonneg _))
  exact (S_length h1 ..).trans ((S_anti hs (show r n-1 ≤ r (2*n) by omega) _).trans hd)


theorem realize_mono {e : ℝ} {x y : Site} (h : Realizes s t x y d) (hd : 0 ≤ d)
    (hk : d ≤ e) : Realizes s t x y e := by
  obtain ⟨μ,g,D,r,B,a,b,c,u,v⟩ := h
  exact ⟨μ,g,D,r,B,a,b,c,u.trans (pow_le_pow_left₀ hd hk _),v.trans hk⟩

theorem Steps.tests (z : Steps s q C u w L H g) (hs : 0 < s) (ht : 0 < theta s)
    (hm : 4 ≤ M) (hac : Access s u w M g) : Tests s (scale s) := by
  obtain ⟨P,hP⟩ := exists_pow_lt_of_lt_one (by positivity : (0:ℝ) < (2^6:ℝ)⁻¹) z.q1
  obtain ⟨A,hA⟩ := ladder (Dyadic.growing s hs ht) u w M L P
  obtain ⟨k,hk⟩ := eventually_atTop.1 z.step
  have hf := costFactor_ge z.q1 z.cost
  refine ⟨_,(outlay_budget s (A+12) z.nn z.sum).mul (show 0 < costFactor q C by linarith only [hf]),?_⟩
  filter_upwards [hA,hac,allot_bound P H,eventually_ge_atTop (3*k)] with j ha h' hb hj
  obtain ⟨r,a⟩ := ha
  let n := depth P j
  have b (i) (hi : i < 2*n+1) := hk (r i)
    (by have := (a.room i hi).large; omega) (a.good i hi)
  have hr := (a.room (2*n) (by omega)).lower
  intro t st
  refine ⟨cell (r (2*n)),ladder_occupation a hs z (steps_power z.q0 hP.le j) hb hm st b,?_⟩
  intro x hx y hy
  have c := h' _ hr.large hr.right (a.good _ (by omega)) t st x hx y hy
  have hd := outlay_pos s (A+12) z.nn j
  exact realize_mono c (add_nonneg (z.nn _) (tiny_pos _).le)
    (by linarith only [mul_le_mul_of_nonneg_right hf hd.le,
      hr.outlay z.nn z.sum,outlay_low s (A+12) z.nn j])

def Comparisons (s : ℝ) : Prop :=
  ∃ q C u w L H M g, Steps s q C u w L H g ∧ 4 ≤ M ∧ Access s u w M g

theorem Comparisons.tests (h : Comparisons s) (hs : 0 < s) (ht : 0 < theta s) :
    Tests s (scale s) := by
  obtain ⟨_,_,_,_,_,_,_,_,z,hm,e⟩ := h
  exact z.tests hs ht hm e

end Bands
end Marks
end Toth
