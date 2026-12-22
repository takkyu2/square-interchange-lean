module

public import Toth.Freezing

/-! Comparison of two routed strands under a finite weighted law. -/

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


def weighted (s : ℝ) (v : Score) := (law s).withDensity v

theorem weighted_eq (s : ℝ) (v : Score) (h : MeasurableSet F) :
    weighted s v F = total s v F := by
  rw [weighted,withDensity_apply _ h,total,restricted,lintegral_indicator h]

theorem log_sum (μ : Measure Sample) (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I)
    (F : Set Sample) (h : MeasurableSet F) :
    μ F = ∑' R, μ (F ∩ withLog s D C c R) := by
  have e : F = ⋃ R, F ∩ withLog s D C c R := by
    ext ω
    simp [withLog]
  conv_lhs => rw [e]
  refine measure_iUnion (fun i j t => Set.disjoint_left.mpr fun _ a b =>
    t (Eq.trans (Eq.symm a.2) b.2)) fun R => h.inter (log_meas ..)

theorem of_pos {μ : Measure Sample} (h : μ (F ∩ withLog s D C c R) ≠ 0) :
    Realized s D C c R := by
  obtain ⟨ω,b⟩ := nonempty_of_measure_ne_zero h
  exact ⟨ω,b.2⟩

theorem SwapRate.absolute (h : SwapRate s D C c J V v K) (R : Log) (x y : Point)
    (a : x ∈ keys R) (b : y ∈ keys R) (k : unit c x = unit c y) (u : V (keys R) x = true) :
    weighted s v (withLog s D C c R) ≤ K * weighted s v (withLog s D C c (turn x y R)) := by
  rw [weighted_eq s v (log_meas ..),weighted_eq s v (log_meas ..)]
  simpa only [univ_inter] using h.cost R x y a b k u _ MeasurableSet.univ (locked_all _)

variable {b : Point} {g : Point → Point ⊕ Point}

theorem step_to {ρ : Log → ℝ≥0∞} (price : ∀ R x y, x ∈ keys R → y ∈ keys R → unit c x = unit c y →
    V (keys R) x = true → ρ R ≤ K * ρ (turn x y R))
    (ha : a ∈ keys R) (hb : b ∈ keys R)
    (h : Realized s D C c R)
    (t : Step (unit c) (V (keys R)) (.inl a) (.inl b) (mapOf D C R) g) :
    ∃ T, Joins D C c V a b R T ∧ mapOf D C T = g ∧
      ρ R ≤ K * ρ T := by
  obtain ⟨x,y,w,_,l⟩ := id t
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
  exact ⟨_,⟨keys_turn hx hy,by rwa [b₀]⟩,b₀,price R _ _ hx hy l.same z.1⟩


theorem SwapRate.bound (h : SwapRate s D C c J V v K)
    (r : ∀ ω ∈ E, Action s D C c V a b F (data s D C c ω)) :
    weighted s v E ≤ K * weighted s v F := by
  let μ := weighted s v
  let m := data s D C c
  let Z := {ω | Action s D C c V a b F (m ω)}
  let W := completeOn m F
  have w : MeasurableSet W := full_meas ..
  have z : MeasurableSet Z :=
    (Set.to_countable {R | Action s D C c V a b F R}).measurableSet.preimage (data_meas s D C c)
  refine (measure_mono (show E ⊆ Z from fun _ x => r _ x)).trans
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
    obtain ⟨α,β,g,k,j⟩ := t
    obtain ⟨T,y,n,p⟩ := step_to (ρ := fun R => μ (d R)) h.absolute α β (of_pos e) k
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


variable {ρ : Log → ℝ≥0∞} {r : Point}

structure Prices (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I)
    (V : Finset Point → Point → Bool) (ρ : Log → ℝ≥0∞) (K : ℝ≥0∞) : Prop where
  start : ∀ R, ρ R ≠ 0 → Realized s D C c R
  cost : ∀ R x y, x ∈ keys R → y ∈ keys R → unit c x = unit c y → V (keys R) x = true →
    ρ R ≤ K * ρ (turn x y R)

theorem SwapRate.prices (h : SwapRate s D C c J V v K) :
    ∀ᵐ ω ∂law s, Prices s D C c V (amount s D C c J v ω) K := by
  filter_upwards [h.conditional] with ω p
  exact ⟨fun _ e => amount_realized e,p⟩

theorem Prices.step (v : Prices s D C c V ρ K) (ha : a ∈ keys R) (hb : b ∈ keys R)
    (u : ρ R ≠ 0) (t : Step (unit c) (V (keys R)) (.inl a) (.inl b) (mapOf D C R) g) :
    ∃ T, ρ T ≠ 0 ∧ keys T = keys R ∧ mapOf D C T = g ∧ ρ R ≤ K * ρ T := by
  obtain ⟨T,h,e,p⟩ := step_to v.cost ha hb (v.start R u) t
  refine ⟨_,?_,h.1,e,p⟩
  intro y
  rw [y,mul_zero] at p
  exact u (le_bot_iff.mp p)

theorem Prices.three (v : Prices s D C c V ρ K)
    (ha : a ∈ keys R) (hb : b ∈ keys R) (hr : r ∈ keys R)
    (u : ρ R ≠ 0)
    (t : Three (unit c) (V (keys R)) (.inl a) (.inl b) (.inl r) (mapOf D C R) g) :
    ∃ T, ρ T ≠ 0 ∧ keys T = keys R ∧ mapOf D C T = g ∧
      ρ R ≤ K^3 * ρ T := by
  obtain ⟨f,l,p,q,z⟩ := t
  obtain ⟨L,uL,kL,rfl,t₁⟩ := v.step ha hr u p
  rw [← kL] at q
  obtain ⟨M,uM,kM,rfl,t₂⟩ := v.step (kL.symm ▸ hb) (kL.symm ▸ ha) uL q
  have k := kM.trans kL
  rw [← k] at z
  obtain ⟨T,uT,kT,hT,t₃⟩ := v.step (k.symm ▸ hb) (k.symm ▸ hr) uM z
  refine ⟨T,uT,kT.trans k,hT,?_⟩
  refine t₁.trans ((mul_le_mul_of_nonneg_left
    (t₂.trans (mul_le_mul_of_nonneg_left t₃ bot_le)) bot_le).trans ?_)
  rw [← mul_assoc,← mul_assoc,pow_succ,pow_two]

end Billing
end Renewal
end Account
end Room
end Trace
end Toth
