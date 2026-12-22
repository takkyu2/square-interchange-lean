module

public import Toth.ReaderFactors

/-! Variational bound for one transcript and for every fixed union of transcripts. -/

@[expose] public section

namespace Toth

namespace Readers

open Finset Function Real

noncomputable section

variable {G V : Type*} [Fintype G] [Fintype V] [DecidableEq G]
  {p : G → Law V} {i j : G} {f g : (G → V) → ℝ}

variable {Ω : Type*} [Fintype Ω]

def mgfLog (P : Law Ω) (Y : Ω → ℝ) := log (P.E fun x => exp (Y x))

theorem mgfLog_zero (P : Law Ω) : mgfLog P (fun _ => 0) = 0 := by simp [mgfLog]

theorem gibbs (P : Law Ω) {D : Ω → ℝ} (hD : ∀ x, 0 < D x) (hP : P.E D = 1)
    (Y : Ω → ℝ) :
    P.E (fun x => D x * Y x) ≤ KL P D + mgfLog P Y := by
  let M := P.E fun x => exp (Y x)
  have hM : 0 < M := P.pos fun _ => exp_pos _
  have ht (x : Ω) : D x * Y x - D x * log (D x) - D x * log M ≤
      exp (Y x) * M⁻¹ - D x := by
    have hv := hD x
    have hp : 0 < exp (Y x) / M := div_pos (exp_pos _) hM
    have e := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp hv)) hv.le
    rw [log_div hp.ne' hv.ne',log_div (exp_pos _).ne' hM.ne',log_exp,
      mul_sub (D x) (_ / D x),mul_div_cancel₀ _ hv.ne',div_eq_mul_inv] at e
    linarith only [e]
  have h := P.mono ht
  rw [Law.sub,Law.sub,Law.sub,Law.mul_const,Law.mul_const,hP,one_mul,mul_inv_cancel₀ hM.ne'] at h
  unfold KL mgfLog
  unfold M at h
  linarith only [h]

def density (P : Law Ω) (Y : Ω → ℝ) (x : Ω) :=
  exp (Y x) * (P.E fun y => exp (Y y))⁻¹

theorem density_pos (P : Law Ω) (Y : Ω → ℝ) (x : Ω) : 0 < density P Y x :=
  mul_pos (exp_pos _) (inv_pos.mpr (P.pos fun _ => exp_pos _))

theorem density_mean (P : Law Ω) (Y : Ω → ℝ) : P.E (density P Y) = 1 := by
  unfold density
  rw [Law.mul_const,mul_inv_cancel₀ (P.pos fun _ => exp_pos _).ne']

theorem gibbs_eq (P : Law Ω) (Y : Ω → ℝ) :
    P.E (fun x => density P Y x * Y x) = KL P (density P Y) + mgfLog P Y := by
  have he (x : Ω) : log (density P Y x) = Y x - mgfLog P Y := by
    unfold density mgfLog
    rw [log_mul (exp_pos _).ne' (inv_pos.mpr (P.pos fun _ => exp_pos _)).ne',
      log_exp,log_inv,sub_eq_add_neg]
  rw [KL]
  simp only [he,mul_sub,Law.sub,Law.mul_const,density_mean,one_mul,sub_add_cancel]

variable {T : (G → V) → Finset G} {X : (G → V) → ℝ} {U W : (G → V) → G → ℝ}
  {s : Finset G} {C : (G → V) → ℝ}

def bill (p : G → Law V) (f : (G → V) → ℝ) (U : (G → V) → G → ℝ)
    (T : (G → V) → Finset G) : ℝ :=
  (joint p).E fun x => f x * ∑ j ∈ T x, U x j

theorem Ledger.lower (l : Ledger p s f U W C) (hf : ∀ x, 0 < f x) (hn : (joint p).E f = 1)
    (hr : Reads T X) :
    (joint p).E (fun x => f x * X x) ≤ bill p f U T + mgfLog (joint p) X := by
  have h := gibbs _ hf hn fun x => X x + spare U T x
  unfold mgfLog KL at h
  rw [l.direct T X hr] at h
  simp only [spare,l.total,mul_add,mul_sub,Law.add,Law.sub] at h
  unfold bill mgfLog
  linarith only [h]

theorem Ledger.nonneg (l : Ledger p s f U W C) (hf : ∀ x, 0 < f x)
    (hn : (joint p).E f = 1) (hr : Reads T X) : 0 ≤ bill p f U T := by
  have ht : Reads T (fun _ => 0) := ⟨hr.same,fun _ _ _ _ => rfl⟩
  simpa [mgfLog_zero] using l.lower hf hn ht

theorem Ledger.upper (l : Ledger p s f U W C) (hf : ∀ x, 0 < f x) (hn : (joint p).E f = 1)
    (hr : Reads T X) : bill p f U T ≤ 4 * KL (joint p) f := by
  have ht : Reads T (fun _ => 0) := ⟨hr.same,fun _ _ _ _ => rfl⟩
  have hw := l.dual T _ ht
  simp only [zero_add, exp_zero, Law.const] at hw
  have h := gibbs _ hf hn (spare W T)
  unfold mgfLog at h
  rw [hw, log_one,add_zero] at h
  have he (x : G → V) : f x * ∑ j ∈ T x, U x j ≤
      f x * log (f x) + f x * spare W T x + f x * C x := by
    have hi := l.bound T x
    rw [spare,l.total] at hi
    rw [← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hi]) (hf x).le
  have bound := (joint p).mono he
  rw [Law.add,Law.add] at bound
  unfold bill
  exact bound.trans (by
    have hmean := l.mean
    unfold KL at *
    linarith only [h,hmean])

end

end Readers
end Toth
