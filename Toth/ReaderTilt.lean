module

public import Toth.ReaderLaw
public import Toth.ReaderScalar

/-! Two normalized likelihood ratios and the cost of deleting a coordinate. -/

@[expose] public section

namespace Toth

namespace Readers

open Finset Function Real

noncomputable section

variable {G V : Type*} [Fintype V] [DecidableEq G]
  {p : G → Law V} {i j : G} {f g : (G → V) → ℝ}

def ratio (p : G → Law V) (i : G) (f : (G → V) → ℝ) (x : G → V) : ℝ :=
  f x / refresh p i f x

def mirror (p : G → Law V) (i : G) (f : (G → V) → ℝ) (x : G → V) : ℝ :=
  tilt (ratio p i f x)

def loss (p : G → Law V) (i : G) (f : (G → V) → ℝ) (x : G → V) : ℝ :=
  -log (ratio p i f x * mirror p i f x) + (refresh p i (mirror p i f) x - 1)

theorem ratio_pos (hf : ∀ x, 0 < f x) (p : G → Law V) (i : G) (x : G → V) :
    0 < ratio p i f x := div_pos (hf x) (refresh_pos p hf i x)

theorem mirror_pos (hf : ∀ x, 0 < f x) (p : G → Law V) (i : G) (x : G → V) :
    0 < mirror p i f x := tilt_pos (ratio_pos hf p i x)

theorem Ignores.ratio_ne (h : Ignores j f) (hne : j ≠ i) (p : G → Law V) :
    Ignores j (ratio p i f) := by
  intro x a
  rw [ratio,ratio,h,h.refresh_ne p hne]

theorem Ignores.mirror_ne (h : Ignores j f) (hne : j ≠ i) (p : G → Law V) :
    Ignores j (mirror p i f) := by
  intro x a
  rw [mirror,mirror,h.ratio_ne hne p]

theorem Ignores.loss_ne (h : Ignores j f) (hne : j ≠ i) (p : G → Law V) :
    Ignores j (loss p i f) := by
  intro x a
  simp only [loss,h.ratio_ne hne p x,h.mirror_ne hne p x,(h.mirror_ne hne p).refresh_ne p hne x]

theorem refresh_ratio (hf : ∀ x, 0 < f x) (p : G → Law V) (i : G) (x : G → V) :
    refresh p i (ratio p i f) x = 1 := by
  change (p i).E _ = 1
  simp only [ratio,ignores_refresh p i f x,div_eq_mul_inv,Law.mul_const]
  exact mul_inv_cancel₀ (refresh_pos p hf i x).ne'

theorem refresh_mirror (hf : ∀ x, 0 < f x) (p : G → Law V) (i : G) (x : G → V) :
    1 ≤ refresh p i (mirror p i f) x := by
  have h : (p i).E (fun _ => 2) ≤
      (p i).E (fun a => mirror p i f (update x i a) + ratio p i f (update x i a)) :=
    (p i).mono fun a => tilt_lower (ratio_pos hf p i _)
  rw [Law.const,Law.add] at h
  change 2 ≤ refresh p i (mirror p i f) x + refresh p i (ratio p i f) x at h
  rw [refresh_ratio hf] at h
  linarith

theorem loss_pos (hf : ∀ x, 0 < f x) (p : G → Law V) (i : G) (x : G → V) :
    0 ≤ loss p i f x :=
  add_nonneg (loss_nonneg (ratio_pos hf p i x)) (sub_nonneg.mpr (refresh_mirror hf p i x))

theorem loss_bound (hf : ∀ x, 0 < f x) (p : G → Law V) (i : G) (x : G → V) :
    -(log (ratio p i f x)) - log (ratio p i (mirror p i f) x) ≤ loss p i f x := by
  have hp := mirror_pos hf p i
  have he : ratio p i (mirror p i f) x = mirror p i f x / refresh p i (mirror p i f) x := rfl
  rw [loss,log_mul (ratio_pos hf p i x).ne' (hp x).ne',he,
    log_div (hp x).ne' (refresh_pos p hp i x).ne']
  linarith [log_le_sub_one_of_pos (refresh_pos p hp i x)]

private theorem scalar_charge {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * -log (x/y * tilt (x/y)) + y * tilt (x/y) - x ≤
    2 * (x * log x - x * log y) + 4 * (y - x) := by
  have h := mul_le_mul_of_nonneg_left (tilt_bound (div_pos hx hy)) hy.le
  rw [entropy,log_div hx.ne' hy.ne'] at h
  have he : y * (x/y) = x := mul_div_cancel₀ _ hy.ne'
  simp only [mul_add,mul_sub,← mul_assoc,he] at h
  rw [show y * 2 * (x / y) = 2*x by rw [mul_comm y, mul_assoc, he]] at h
  linarith only [h]

variable [Fintype G]

theorem refresh_pair (p : G → Law V) (i : G) (f g : (G → V) → ℝ) :
    (joint p).E (fun x => f x * refresh p i g x) =
    (joint p).E (fun x => refresh p i f x * g x) := by
  rw [ignore_mul p i f (ignores_refresh p i g)]
  simp_rw [mul_comm (refresh p i f _)]
  rw [← ignore_mul p i g (ignores_refresh p i f)]

def KL {Ω : Type*} [Fintype Ω] (P : Law Ω) (f : Ω → ℝ) : ℝ :=
  P.E fun x => f x * log (f x)

theorem loss_mean (hf : ∀ x, 0 < f x) (p : G → Law V) (i : G) :
    (joint p).E (fun x => f x * loss p i f x) ≤
      2 * (KL (joint p) f - KL (joint p) (refresh p i f)) := by
  have hu : Ignores i (fun x => log (refresh p i f x)) := fun x a => congrArg _ (ignores_refresh p i f x a)
  have h := (joint p).mono fun x => scalar_charge (hf x) (refresh_pos p hf i x)
  simp only [Law.add,Law.sub,Law.const_mul,joint_refresh,ignore_mul p i f hu] at h
  unfold KL
  simp only [loss,mul_add,mul_sub,mul_one,Law.add,Law.sub,refresh_pair p i f (mirror p i f)]
  change _ + _ - _ ≤ _ at h
  unfold mirror ratio
  linarith only [h]

end

end Readers
end Toth
