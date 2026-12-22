module

public import Toth.RankMix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A finite rank induction with a freely chosen loss at each rank. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit


open Cycles

def topCoeff := (2/fraction)^3
theorem topCoeff_pos : 0 < topCoeff := by have := fraction_pos; unfold topCoeff; positivity

structure Cascade (C U D : ℝ) (n : ℕ) (f : ℕ → ℝ) : Prop where
  U0 : 0 ≤ U
  D0 : 0 ≤ D
  last : ∀ H : ℝ, 1 ≤ H → f n ≤ (2/H)^3*U + (2+16*fee H)*D
  step : ∀ i < n, ∀ u : ℝ, 0 < u →
    f i ≤ C*(D+u*(topCoeff*U+expense*D) + u⁻¹^2*f (i+1))

variable {C U D ε : ℝ} {n : ℕ} {f : ℕ → ℝ}

theorem Cascade.shift (h : Cascade C U D (n+1) f) : Cascade C U D n (fun i => f (i+1)) :=
  ⟨h.U0,h.D0,h.last,fun i hi => h.step (i+1) (by omega)⟩

theorem last_loss (he : 0 < ε) :
    ∃ H : ℝ, 1 ≤ H ∧ (2/H)^3 ≤ ε := by
  let H := max 2 (2/ε)
  have e : 2 ≤ H := le_max_left ..
  have a : 2/ε ≤ H := le_max_right ..
  have p : 0 < H := by linarith
  have g : 2/H ≤ ε := by rwa [div_le_iff₀ p,mul_comm,← div_le_iff₀ he]
  exact ⟨H,by linarith,(pow_le_of_le_one (by positivity : 0 ≤ 2/H)
    ((div_le_one p).mpr e) (by decide : 3 ≠ 0)).trans g⟩

theorem uniform_rank (hC : 0 < C) (n : ℕ) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ U D f, Cascade C U D n f → f 0 ≤ ε*U+B*D := by
  induction n generalizing ε with
  | zero =>
    obtain ⟨H,hH,h⟩ := last_loss he
    have p : 0 < H := zero_lt_one.trans_le hH
    refine ⟨2+16*fee H,by unfold fee; positivity,fun U D f hf => ?_⟩
    exact (hf.last H hH).trans (add_le_add_left (mul_le_mul_of_nonneg_right h hf.U0) _)
  | succ n ih =>
    have := topCoeff_pos
    let u := ε/(2*C*topCoeff)
    have hu : 0 < u := by unfold u; positivity
    let v := ε/(2*C*u⁻¹^2)
    have hv : 0 < v := by unfold v; positivity
    obtain ⟨B,hB,k⟩ := ih hv
    have hp := expense_pos
    refine ⟨C*(1+u*expense+u⁻¹^2*B),by positivity,fun U D f hf => ?_⟩
    have b : f 1 ≤ v*U+B*D := k U D _ hf.shift
    refine (hf.step 0 (by omega) u hu).trans ?_
    have e1 : C*u*topCoeff = ε/2 := by unfold u; field_simp
    have e2 : C*u⁻¹^2*v = ε/2 := by unfold v; field_simp
    linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ C*u⁻¹^2 by positivity),
      congrArg (· * U) e1,congrArg (· * U) e2]

theorem collect_rank (hC : 0 < C) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ U D f, Cascade C U D n f →
      (1+expense)*D + topCoeff*f 0 ≤ U/2+B*D := by
  have p := topCoeff_pos
  obtain ⟨K,hK,a⟩ := uniform_rank hC n (by positivity : 0 < 1/(2*topCoeff))
  have h := expense_pos
  refine ⟨1+expense+topCoeff*K,by positivity,fun U D f hf => ?_⟩
  have e : topCoeff * (1/(2*topCoeff)*U) = U/2 := by field_simp
  linarith only [mul_le_mul_of_nonneg_left (a U D f hf) p.le,e]


def ratio (K : ℝ) := (K+1/2)/(K+1)

theorem ratio_bounds {K : ℝ} (hk : 0 < K) : 0 ≤ ratio K ∧ ratio K < 1 :=
  ⟨by unfold ratio; positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem contract {K B x y δ : ℝ} (hB : 0 < B) (hK : B ≤ K) (hxy : x ≤ y) (hd : 0 ≤ δ)
    (h : x ≤ y/2+B*(y-x+δ)) :
    x ≤ ratio K*y + δ := by
  have hk := hB.trans_le hK
  rw [ratio,← sub_le_iff_le_add,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h,hd,mul_le_mul_of_nonneg_right hK (add_nonneg (sub_nonneg.mpr hxy) hd)]

def RankComparison (s C : ℝ) (L H : ℕ) (g : ℕ → ℝ) (r : ℕ) : Prop :=
  ∀ (η d : ℝ) (b b' stop i : ℕ), 1 ≤ b → b + H*2^(2*(r+L)) ≤ b' →
    b' ≤ stop → 1 ≤ i → i < 64 → Inputs s η d (g r) (r+L) stop →
    rank3 s (r+L) b i ≤ C * (S s (r-1) b - S s (r+L) b + d^3 +
      ∫ ω, mixed s η (r+L) b' stop (i+1) ω ∂law s)

variable {s η d : ℝ} {r L H b stop : ℕ} {g : ℕ → ℝ}

theorem Inputs.lower {u v : ℕ} (h : Inputs s η d C n v) (k : u ≤ v) :
    Inputs s η d C n u :=
  ⟨h.eta,h.small,h.pos,h.power,h.error,(length_mono le_rfl k).trans h.mass⟩

def raised (b H n i : ℕ) := b + i*(H*2^(2*n))

theorem raised_step (b H n i : ℕ) :
    raised b H n (i+1) = raised b H n i + H*2^(2*n) := by
  unfold raised
  rw [Nat.succ_mul i,add_assoc]

theorem raised_le {i : ℕ} (h : b+63*H*2^(2*n) ≤ stop) (hi : i ≤ 63) :
    raised b H n i ≤ stop := by
  rw [Nat.mul_assoc 63 H] at h
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) b).trans h

theorem assemble (hs : 0 < s) (hc : 0 < C) (h : RankComparison s C L H g r)
    (hb : 1 ≤ b) (hk : b+63*H*2^(2*(r+L)) ≤ stop) (a : Inputs s η d (g r) (r+L) stop) :
    Cascade C (S s (r-1) stop) (S s (r-1) stop-S s (r+L) b+d^3) 63
      (fun i => rank3 s (r+L) (raised b H (r+L) i) (i+1)) := by
  have l : r-1 ≤ r+L := by omega
  have e : b ≤ stop := by omega
  have e' := (S_length e s (r+L)).trans (S_anti hs l stop)
  have d' := pow_nonneg a.pos.le 3
  have v := le_add_of_nonneg_left (a := d^3) (sub_nonneg.mpr e')
  refine ⟨S_nn ..,d'.trans v,fun M hM => ?_,fun i hi u hu => ?_⟩
  · have h₁ := raised_le hk (le_refl 63)
    have p : 0 < M := zero_lt_one.trans_le hM
    exact ((a.lower h₁).last hs hM).trans (add_le_add
      (mul_le_mul_of_nonneg_left ((S_length h₁ ..).trans (S_anti hs l _)) (by positivity))
      (mul_le_mul_of_nonneg_left v (by unfold fee; positivity)))
  have h₁ := raised_le hk (show i+1 ≤ 63 by omega)
  have h₂ : b ≤ raised b H (r+L) i := Nat.le_add_right ..
  have h₃ := raised_le hk hi.le
  have k := h η d _ _ _ (i+1) (hb.trans h₂) (raised_step ..).ge h₁
    (by omega) (by omega) a
  refine k.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  rw [add_assoc _ (u*_) _]
  refine add_le_add ?_ ?_
  · exact add_le_add_left (sub_le_sub (S_length h₃ ..) (S_length h₂ ..)) _
  exact (a.mixed_bound hs hu _ _).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (S_anti hs l _) topCoeff_pos.le)
      (mul_le_mul_of_nonneg_left v expense_pos.le)) hu.le) _)


theorem rank_contract (hc : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ K : ℝ, B ≤ K → ∀ s : ℝ, 0 < s →
    ∀ L H g r, RankComparison s C L H g r → ClosedStep s (ratio K) 1 L (63*H) g r := by
  obtain ⟨B,hB,k⟩ := collect_rank hc 63
  refine ⟨B,hB,fun K hK s hs L H g r h η d b j hb hj a => ?_⟩
  have u := k _ _ _ (assemble hs hc h hb hj a)
  simp only [raised,zero_mul,add_zero,zero_add] at u
  rw [one_mul]
  have b' : b ≤ j := by omega
  have e := (S_length b' s (r+L)).trans (S_anti hs (show r-1 ≤ r+L by omega) _)
  refine contract hB hK e (pow_nonneg a.pos.le _) (((a.lower b').first hs).trans
    (le_trans ?_ u))
  exact add_le_add_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (sub_nonneg.mpr e)) (by have := expense_pos; positivity)) _

end Bands
end Marks
end Toth
