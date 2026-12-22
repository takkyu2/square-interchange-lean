module

public import Toth.FeeTotal

/-! One translated square covers the replacement for every nearby pair. -/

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


theorem tile_index {a b u w r : ℤ} (p : 0 < r)
    (a₀ : 0 ≤ a) (a₁ : a < r) (b₀ : 0 ≤ b) (b₁ : b < r)
    (l : -(16384*(r*2)) ≤ b+r*w-(a+r*u)) (h : b+r*w-(a+r*u) ≤ 16384*(r*2)) :
    -32769 ≤ w-u ∧ w-u ≤ 32769 := by
  constructor
  · apply le_of_mul_le_mul_left _ p
    linarith
  apply le_of_mul_le_mul_left _ p
  linarith

theorem reach_index (r₀ : 32769 ≤ r) (p : x ∈ Bands.box m u) (q : y ∈ Bands.box m w)
    (t : y-x ∈ arena (2^(m+1))) : w-u ∈ square r := by
  apply square_mono r₀
  rw [square_iff]
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp p
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp q
  obtain ⟨a₁,a₂,a₃,a₄⟩ := cell_mem.mp ha
  obtain ⟨b₁,b₂,b₃,b₄⟩ := cell_mem.mp hb
  have h := square_iff.mp (area_bound _ t)
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,stride,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,pow_succ] at h
  obtain ⟨p,q,j,k⟩ := h
  push_cast
  exact ⟨(tile_index (by positivity) a₁ a₂ b₁ b₂ p q).1,
      (tile_index (by positivity) a₁ a₂ b₁ b₂ p q).2,tile_index (by positivity) a₃ a₄ b₃ b₄ j k⟩

theorem room_covered (h : x ∈ cell (m+i)) (r₀ : 32769 ≤ r) (v : 192*(2*r+1)^2 ≤ 2^i) : covered m i (slide x (arena (2^(m+1)))) := by
  obtain ⟨u,_,k⟩ := Bands.cover h
  let F := slide u (square r)
  refine ⟨cell i ∩ F,Finset.inter_subset_left,
    (Nat.mul_le_mul_left _ (Finset.card_le_card (show cell i ∩ F ⊆ F from Finset.inter_subset_right))).trans ?_,?_⟩
  · rw [show F.card = (2*r+1)^2 by unfold F; rw [slide_card,square_card]]
    exact v
  intro z hz
  obtain ⟨r,t⟩ := Finset.mem_inter.mp hz
  obtain ⟨w,q,b⟩ := Bands.cover r
  exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_inter.mpr
    ⟨q,slide_mem.mpr (reach_index r₀ k b (slide_mem.mp t))⟩,b⟩

theorem room_size (x : Site) (m : ℕ) (w : 65537 ≤ 2^i) :
    (slide x (arena (2^(m+1)))).card ≤ 1*2^(2*(m+i)) := by
  rw [slide_card,one_mul,mul_comm 2 _,pow_mul]
  refine (Finset.card_le_card (area_bound _)).trans ?_
  rw [square_card]
  apply Nat.pow_le_pow_left
  rw [pow_succ,pow_add]
  have p : 0 < 2^m := by positivity
  exact (show 2 * (16384 * (2^m * 2)) + 1 ≤ 2^m*65537 by omega).trans (Nat.mul_le_mul_left _ w)

theorem near_index {a b u w r : ℤ} (p : 0 < r)
    (a₀ : 0 ≤ a) (a₁ : a < r) (b₀ : 0 ≤ b) (b₁ : b < r)
    (l : |u-w| ≤ 1) :
    -(64*(r*2)) ≤ b+r*w-(a+r*u) ∧ b+r*w-(a+r*u) ≤ 64*(r*2) := by
  have e := mul_le_mul_of_nonneg_left (abs_le.mp l).1 p.le
  have g := mul_le_mul_of_nonneg_left (abs_le.mp l).2 p.le
  constructor <;> linarith

theorem near_central (h : nearby m i x y) (e : x ≠ y) :
    Central (arena (2^(m+1))) (2^(m+1)) (x-x) (y-x) := by
  refine Tube.Passage.centered (by positivity) ?_ ?_ (mt sub_left_inj.mp e)
  · simp [sub_self,square_iff]
  obtain ⟨u,_,w,_,k,l,o⟩ := h
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp k
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp l
  obtain ⟨a₁,a₂,a₃,a₄⟩ := cell_mem.mp ha
  obtain ⟨b₁,b₂,b₃,b₄⟩ := cell_mem.mp hb
  unfold Bands.adjacent at o
  have j := near_index (u := u.1) (w := w.1) (by positivity) a₁ a₂ b₁ b₂
    (by linarith [abs_nonneg (u.2-w.2)])
  have k := near_index (u := u.2) (w := w.2) (by positivity) a₃ a₄ b₃ b₄
    (by linarith [abs_nonneg (u.1-w.1)])
  rw [square_iff]
  push_cast
  rw [pow_succ]
  exact ⟨j.1,j.2,k⟩

end Cover
end Bands
end Marks
end Toth
