module

public import Toth.PairWindow

/-! The two integrated bounds with the same constant, for all pairs including inactive ones. -/

@[expose] public section
noncomputable section

open Classical Function Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace Toth
namespace Marks
namespace Bands
namespace Cover

open Cycles Trace Trace.Room Excursion Transit
open Trace.Room.Account Trace.Room.Account.Tube.Passage

variable {s : ℝ} {ω ξ : Sample} {D W I J : Finset Site} {A B U V : Set Site}
  {p q z : Point} {x y v a b u w : Site} {m i n j k r h d l N H : ℕ}
  {P Q R : List Point} {f g σ : Site → Site} {φ : Point → Point}
  {F G : Point → Point → Prop} {Y : ℕ → Set Sample} {η : Mask} {α β δ : ℝ}

variable {T : Finset Loop} {C : Loop} {b₀ b₁ stop : ℕ}

variable {c ε t t₀ : ℝ} {e : ℝ≥0∞} {E : Set Sample}

open Planar Tube.Course.Bars


theorem rank_pair (hs : 0 < s) (pc : 0 < c) (uc : c ≤ 1)
    (q : Tube.Passage.Uniform s c n (m+1))
    (h₁ : 65537 ≤ 2^i) (h₂ : 192*(2*32769+1)^2 ≤ 2^i) :
    RankPair s (quotePair c n i 1) m i 1 (reserve s (m+1)) := by
  intro ε d b l stop k _ hl ht hk hj A x y
  have e : Integrable (rankShare s (m+i) b k) (law s) := by
    refine (integrable_const (1 : ℝ)).mono' (rank_share_meas ..).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Bands.rank_nn ..)]
    exact rank_le ..
  refine total_fee (rank_request_meas ..) e (fun _ => Bands.rank_nn ..) (fun _ => rank_le ..)
    (rankResult_int ..) (fun _ => rank_nn ..) (multiplier_one pc uc) (pow_nonneg A.pos.le _)
    ((eta_sq A).trans A.power)
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (reserve_nn ..) A.error 3) (by norm_num))) ?_
  intro t
  by_cases z : (upper (RankRequest s m i b k x y) (rankShare s (m+i) b k) t).Nonempty
  · obtain ⟨ω,r,_⟩ := z
    obtain ⟨hx,_,ne,a⟩ := r.near
    have cent := near_central a ne
    have hw := room_covered hx (le_refl 32769) h₂
    have w := (Nat.add_le_add_left (room_size x m h₁) b).trans hl
    exact le_add_of_nonneg_of_le bot_le ((rank_compare hw (cent.inside cent.left)
      (cent.inside cent.right) hk hj w ht ε t).measure hs (q _ _ cent))
  rw [Set.not_nonempty_iff_eq_empty.mp z,measure_empty]
  exact bot_le

theorem arc_pair (hs : 0 < s) (pc : 0 < c) (uc : c ≤ 1)
    (q : Tube.Passage.Uniform s c n (m+1)) (small : reserve s (m+1) ≤ 1)
    (h₁ : 65537 ≤ 2^i) (h₂ : 192*(2*32769+1)^2 ≤ 2^i) :
    ArcPair s (quotePair c n i 1) m i 1 (reserve s (m+1)) := by
  intro t₀ ε d b l ht hb hl A v u x y
  have nn : ∀ z, 0 ≤ percentage s (cell (m+i)) x z := by
    intro z
    unfold percentage
    split
    · exact share_nonneg ..
    exact le_rfl
  have f : Integrable (percentage s (cell (m+i)) x) (joint s t₀) := by
    refine (integrable_const (1 : ℝ)).mono' (percentage_meas ..).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (nn z)]
    exact portion_le ..
  have p := (pow_le_pow_of_le_one (reserve_nn ..) small (by decide : 2 ≤ 3)).trans
    (pow_le_pow_left₀ (reserve_nn ..) A.error 2)
  refine total_fee (arc_request_meas ..) f nn (fun _ => portion_le ..)
    (arcResult_int ..) (fun _ => arc_nn ..) (multiplier_one pc uc) (sq_nonneg d)
    ((eta_sq A).trans (eta_bound A))
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left p (by norm_num))) ?_
  intro t
  by_cases z : (upper (ArcRequest s m i x y) (percentage s (cell (m+i)) x) t).Nonempty
  · obtain ⟨z,r,_⟩ := z
    obtain ⟨hx,_,ne,a⟩ := r.near
    have cent := near_central a ne
    have hw := room_covered hx (le_refl 32769) h₂
    have size := room_size x m h₁
    have w := (Nat.add_le_add_left size b).trans hl
    have j := arc_joint hs hw (cent.inside cent.left) (cent.inside cent.right)
      w ε t t₀ (q _ _ cent)
    have k := banned_le hs (by linarith only [ht]) (by omega) size v u x
    refine (measure_mono ?_).trans ((measure_union_le ..).trans (add_le_add
      (k.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (eta_bound A) (by positivity)))) j))
    intro ξ h
    exact or_iff_not_imp_left.mpr fun g => ⟨h,g⟩
  rw [Set.not_nonempty_iff_eq_empty.mp z,measure_empty]
  exact bot_le

end Cover
end Bands
end Marks
end Toth
