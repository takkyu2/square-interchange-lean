module

public import Toth.PairWeights

/-! For a selected exchange it suffices to price the actual pivot in the frozen table. -/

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

namespace Billing

open Shell Budgeting

variable {I : Type*} {c : Site → I} {x y u a b' : Point} {R T : Log}
  {m n : ℕ} {Y G Z : Group} {J : Finset Edge} {f : Labelling} {V : Finset Point → Point → Bool}
  {K : ℝ≥0∞} {U E F : Set Sample}


variable {b : Point} {g : Point → Point ⊕ Point}

theorem step_at {ρ : Log → ℝ≥0∞} (price : ∀ x y, Picked (unit c) (V (keys R)) (.inl a) (.inl b) (mapOf D C R) x y → x ∈ keys R → y ∈ keys R → unit c x = unit c y →
    V (keys R) x = true → ρ R ≤ K * ρ (turn x y R))
    (ha : a ∈ keys R) (hb : b ∈ keys R)
    (h : Realized s D C c R)
    (t : Step (unit c) (V (keys R)) (.inl a) (.inl b) (mapOf D C R) g) :
    ∃ T, Joins D C c V a b R T ∧ mapOf D C T = g ∧
      ρ R ≤ K * ρ T := by
  obtain ⟨x,y,w,_,l⟩ := id t
  have w₀ := w
  obtain ⟨P,Q,p,q,j,k,r,_,_,_,m₁,m₂,z⟩ := w
  have hx := h.path p j ha (p := x) (by simp [m₁])
  have hy := h.path q k hb (p := y) (by simp [m₂])
  have e := h.swaps hx hy l.distinct l.same
  have b₀ : mapOf D C (turn x y R) = g := by
    funext t
    by_cases tx : t = x
    · subst t;exact e.left.trans l.left.symm
    by_cases ty : t = y
    · subst t;exact e.right.trans l.right.symm
    exact (e.other _ tx ty).trans (l.other _ tx ty).symm
  exact ⟨_,⟨keys_turn hx hy,by rwa [b₀]⟩,b₀,price _ _ w₀ hx hy l.same z.1⟩


theorem pivot_bound (h : ∀ ω ∈ E, ∀ x y, Picked (unit c) (V (keys (data s D C c ω)))
      (.inl a) (.inl b) (mapOf D C (data s D C c ω)) x y →
      x ∈ keys (data s D C c ω) → y ∈ keys (data s D C c ω) → unit c x = unit c y →
      V (keys (data s D C c ω)) x = true →
      weighted s v (withLog s D C c (data s D C c ω)) ≤
        K * weighted s v (withLog s D C c (turn x y (data s D C c ω))))
    (r : ∀ ω ∈ E, Action s D C c V a b F (data s D C c ω)) :
    weighted s v E ≤ K * weighted s v F := by
  let μ := weighted s v
  let m := data s D C c
  let Z := {ω | ∃ ξ ∈ E, m ξ = m ω}
  let W := completeOn m F
  have w : MeasurableSet W := full_meas ..
  have z : MeasurableSet Z :=
    (Set.to_countable {R | ∃ ξ ∈ E, m ξ = R}).measurableSet.preimage (data_meas s D C c)
  refine (measure_mono (show E ⊆ Z from fun ω x => ⟨ω,x,rfl⟩)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left
      (measure_mono (show W ⊆ F from fun _ k => k _ rfl)) bot_le))
  rw [log_sum μ s D C c Z z,log_sum μ s D C c W w]
  let d := withLog s D C c
  have u : ∀ R, μ (Z ∩ d R) ≠ 0 →
      ∃ T, ∃ _ : Unit, Joins D C c V a b R T ∧ μ (Z ∩ d R) ≤ K * μ (W ∩ d T) := by
    intro R e
    obtain ⟨ω,t,l⟩ := nonempty_of_measure_ne_zero e
    change m ω = R at l
    subst R
    obtain ⟨ξ,y,r₀⟩ := t
    have t₁ := r ξ y
    have t₂ := h ξ y
    unfold m at r₀
    rw [r₀] at t₁ t₂
    obtain ⟨α,β,g,k,j⟩ := t₁
    obtain ⟨T,y,n,p⟩ := step_at (ρ := fun R => μ (d R)) t₂ α β (of_pos e) k
    refine ⟨T,(),y,(measure_mono inter_subset_right).trans (p.trans
      (mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le))⟩
    intro ξ q
    change m ξ = T at q
    refine ⟨fun η o => j η ?_ ?_,q⟩
    · exact (congrArg keys (o.trans q)).trans y.1
    exact (read_map ..).symm.trans ((congrArg (mapOf D C) (o.trans q)).trans n)
  have k := invoice (F := fun _ => Unit) (R := fun T _ R => Joins D C c V a b R T)
    u (fun _ _ _ _ a b g k => g.unique k (of_pos a) (of_pos b))
  simpa only [Fintype.card_unit,Nat.cast_one,one_mul,ENNReal.tsum_mul_left] using k


end Billing
end Renewal
end Account
end Room
end Trace
end Toth
