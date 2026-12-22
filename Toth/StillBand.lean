module

public import Toth.Shutters

/-! Use an empty outer layer of the active interval to enlarge a small gap without changing any local book. -/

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

open Toth.Change Shell

variable {i j h N m n b d : ℕ} {I J : Set U} {q a a' : ℝ} {E : Finset Edge}
  {R B₀ U₀ X₀ : ℝ} {G : Group} {c : Layer} {S : Set Sample}

variable {x y w L : ℝ} {o : Bool}


variable {M : ℕ → Group} {t : ℕ}

def flatAt (J : Set U) (i : ℕ) (M : ℕ → Group) (r : ℕ) :=
  {ω : Sample | volumeIn J (M (r+1)) (ω i) ≤ volumeIn J (M r) (ω i)}

theorem flat_meas (u : MeasurableSet J) (i : ℕ) (M : ℕ → Group) (r : ℕ) :
    MeasurableSet (flatAt J i M r) := measurableSet_le (volume_meas _ _ u) (volume_meas _ _ u)

theorem flat_exists (h : volumeIn J (M t) (ω i) < t) :
    ∃ j : Fin t, ω ∈ flatAt J i M j.val := by
  by_contra! w
  have p : ∀ m ≤ t, m ≤ volumeIn J (M m) (ω i) := by
    intro m u
    induction m with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have g : volumeIn J (M n) (ω i) < volumeIn J (M (n+1)) (ω i) :=
        lt_of_not_ge (w ⟨n,u⟩)
      exact lt_of_le_of_lt (ih (by omega)) g
  exact h.not_ge (p _ le_rfl)

theorem flat_books (u : Separate W) (e : Padded W (M j) (M (j+1)))
    (g : ω ∈ flatAt J i M j) (z : Stretch I J q) (r : Knob) (A) (w : A ∈ W) :
    book s (Change.move i (footprint (M (j+1))) (z.f r) ω) A C = book s ω A C := by
  have a := fringe_size (J := J) (c := ω i) u e
  rw [Nat.sub_eq_zero_of_le g,mul_zero] at a
  have l := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero a)
  exact z.stable r (elsewhere w (by simp [l]))

def Quiet (s : ℝ) (W : Group) (C : Set Site) (i t : ℕ) (M : ℕ → Group)
    (J : Set U) (v : Score) (ω : Sample) :=
  ∀ j < t, ω ∈ flatAt J i M j → ∀ I q, ∀ z : Stretch I J q, ∀ r : Knob,
    let η := Change.move i (footprint (M (j+1))) (z.f r) ω
    (∀ A ∈ W, book s η A C = book s ω A C) → v ω ≤ v η

theorem Bonus_bound {z : Stretch I J q} (b : Bonus z L) (l : 1 ≤ L)
    (u : Separate W) (mv : Measurable v) (mp : Measurable p)
    (h : Padded W (M j) (M (j+1))) (e : E ⊆ footprint (M (j+1))) (hj : j < t)
    (g : ∀ᵐ ω ∂law s, p ω ≠ 0 → p ω ≤ v ω ∧ ω ∈ flatAt J i M j ∧
      Quiet s W C i t M J v ω ∧ 4*q*(ticks (footprint (M (j+1))) (ω i)).card ≤ 1 ∧
      n ≤ (Change.active I E (ω i)).card) :
    ENNReal.ofReal L ^ n * (∫⁻ ω, p ω ∂law s) ≤ 2 * ∫⁻ ω, v ω ∂law s := by
  let r : Knob := ⟨1,by simp⟩
  let F := footprint (M (j+1))
  have a := (z.law r).slab s i F
  erw [← lintegral_const_mul _ mp,← a.apply v mv,
    ← lintegral_const_mul _ (a.factor.mul (mv.comp a.move))]
  refine lintegral_mono_ae ?_
  filter_upwards [g] with ω k
  by_cases w : p ω = 0
  · rw [w,mul_zero];exact bot_le
  obtain ⟨x,y,f,d,m⟩ := k w
  have val := x.trans (f j hj y I q z r (flat_books u h y z r))
  have price := b.gain r l (m.trans (Finset.card_le_card
    (active_sub (ω i) e (Subset.refl I)))) d
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [← mul_assoc 2]
  exact mul_le_mul' price val


theorem quiet_bound (k : Admissible x) (hy : 0 < y) (l : 1 ≤ L) (hN : 1 ≤ N)
    (j : 4*L*y*N + y ≤ w) (g : w ≤ 1/2)
    (u : Separate W) (mv : Measurable v) (mp : Measurable p)
    (h : ∀ r < t, Padded W (M r) (M (r+1))) (e : E ⊆ footprint (M 0))
    (a : ∀ᵐ ω ∂law s, p ω ≠ 0 → p ω ≤ v ω ∧ ω ∈ crowded E i n o x y ∧
      volumeIn (band o x w) (M t) (ω i) < t ∧
      Quiet s W C i t M (band o x w) v ω ∧ (ticks (footprint (M t)) (ω i)).card ≤ N) :
    ENNReal.ofReal L ^ n * (∫⁻ ω, p ω ∂law s) ≤
      t * (2 * ∫⁻ ω, v ω ∂law s) := by
  obtain ⟨q,z,d,b⟩ := k.expand hy l hN j g o
  let J := band o x w
  have mono : ∀ r m, r ≤ m → m ≤ t → M r ⊆ M m := by
    intro r m l v
    induction m, l using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ m _ ih => exact (ih (by omega)).trans (h m v).1
  rw [← lintegral_const_mul _ mp,← Fintype.card_fin t]
  apply cover_cost (fun r : Fin t => flatAt J i M r.val) (measurable_const.mul mp)
    (fun _ => flat_meas (band_meas ..) _ _ _)
  · filter_upwards [a] with ω f w
    exact flat_exists (f (right_ne_zero_of_mul w)).2.2.1
  intro r
  have ms := flat_meas (show MeasurableSet J from band_meas ..) i M r.val
  simp only [Pi.mul_apply]
  rw [lintegral_const_mul _ mp,← lintegral_indicator ms]
  refine Bonus_bound (C := C) (i := i) b l u mv (mp.indicator ms) (h _ r.isLt)
    (e.trans (footprint_mono (mono _ _ (Nat.zero_le _) r.isLt))) r.isLt ?_
  filter_upwards [a] with ω f w
  have z₀ := Set.mem_of_indicator_ne_zero w
  rw [Set.indicator_of_mem z₀] at w ⊢
  obtain ⟨k,l,_,x,y⟩ := f w
  refine ⟨k,z₀,x,le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) z.pos)) d,l⟩
  exact Nat.cast_le.mpr ((Finset.card_le_card
    (ticks_sub _ (footprint_mono (mono _ _ r.isLt le_rfl)))).trans y)


end Renewal
end Account
end Room
end Trace
end Toth
