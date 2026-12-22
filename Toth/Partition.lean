module

public import Toth.Tile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Tiling by translated squares and the exact nonnegative deficit in the convexity inequality. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit


def slide (v : Site) (I : Finset Site) := I.image fun x => x+v
def stride (m : ℕ) (u : Site) : Site := ((2:ℤ)^m*u.1,(2:ℤ)^m*u.2)
def box (m : ℕ) (u : Site) := slide (stride m u) (cell m)

variable {m b : ℕ} {u v x : Site} {I : Finset Site}

theorem slide_card (v : Site) (I : Finset Site) : (slide v I).card = I.card :=
  Finset.card_image_of_injective _ (add_left_injective v)

theorem slide_expect (v : Site) (I : Finset Site) (f : Site → ℝ) :
    (slide v I).expect f = I.expect fun x => f (x+v) := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,slide_card,slide,
    Finset.sum_image (add_left_injective v).injOn]

theorem box_card (m : ℕ) (u : Site) : (box m u).card = 2^(2*m) := by
  rw [box,slide_card,cell_card]

theorem inside (h : u ∈ cell b) : box m u ⊆ cell (m+b) := by
  rintro _ hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨p,q,r,t⟩ := cell_mem.mp h
  obtain ⟨p',q',r',t'⟩ := cell_mem.mp hx
  have a {u x : ℤ} (l : x < 2^m) (k : u < 2^b) : x+2^m*u < 2^(m+b) := by
    rw [pow_add]
    have v := mul_le_mul_of_nonneg_left (show u+1 ≤ 2^b by omega)
      (show (0:ℤ) ≤ 2^m by positivity)
    linarith
  rw [cell_mem]
  exact ⟨add_nonneg p' (mul_nonneg (by positivity) p),a q' q,
    add_nonneg r' (mul_nonneg (by positivity) r),a t' t⟩

theorem box_disjoint (m : ℕ) (u v : Site) (h : u ≠ v) :
    Disjoint (box m u) (box m v) := by
  apply Finset.disjoint_left.mpr
  intro z h₁ h₂
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨y,hy,e⟩ := Finset.mem_image.mp h₂
  obtain ⟨p,q,r,t⟩ := cell_mem.mp hx
  obtain ⟨p',q',r',t'⟩ := cell_mem.mp hy
  have strict {x y u v : ℤ} (ha : x < 2^m) (hb : 0 ≤ y) (hu : u < v) :
      x+2^m*u < y+2^m*v := by
    have g := mul_le_mul_of_nonneg_left (show u+1 ≤ v by omega)
      (show (0:ℤ) ≤ 2^m by positivity)
    linarith
  have eq {x y u v : ℤ} (p : 0 ≤ x) (q : x < 2^m) (p' : 0 ≤ y) (q' : y < 2^m)
      (e : y + 2^m*v = x + 2^m*u) : u = v :=
    le_antisymm (le_of_not_gt fun t => (strict q' p t).ne e)
      (le_of_not_gt fun t => (strict q p' t).ne e.symm)
  exact h (Prod.ext (eq p q p' q' (congrArg Prod.fst e)) (eq r t r' t' (congrArg Prod.snd e)))

theorem tiling (m b : ℕ) : (cell b).biUnion (box m) = cell (m+b) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hx
    exact inside hu hx
  rw [card_biUnion (fun u _ v _ h => box_disjoint m u v h)]
  simp only [box_card,sum_const,smul_eq_mul,cell_card]
  rw [mul_add,pow_add,mul_comm]

theorem matrix (m b : ℕ) (f : Site → ℝ) :
    (cell (m+b)).expect f = (cell b).expect fun u => (box m u).expect f := by
  have e : ∑ x ∈ cell (m+b), f x = ∑ u ∈ cell b, ∑ x ∈ box m u, f x := by
    rw [← tiling,sum_biUnion (fun u _ v _ h => box_disjoint m u v h)]
  simp only [expect_eq_sum_div_card,e,box_card,cell_card,← Finset.sum_div,Nat.cast_pow,
    Nat.cast_ofNat,mul_add,pow_add]
  field_simp
  push_cast
  ring


def defect (b : ℕ) (k : Site → ℝ) :=
  ((cell b).expect fun u => k u ^ 3) - ((cell b).expect k)^3

def balanced (b : ℕ) (k : Site → ℝ) :=
  ∀ u ∈ cell b, |k u - (cell b).expect k| < (cell b).expect k / 2

theorem defect_eq (b : ℕ) (k : Site → ℝ) :
    defect b k = (cell b).expect fun u =>
      (k u - (cell b).expect k)^2 * (k u + 2*(cell b).expect k) := by
  let z := (cell b).expect k
  have e (u : Site) : (k u - z)^2 * (k u + 2*z) = k u ^3 - (3*z^2)*k u + 2*z^3 := by ring
  change _ = (cell b).expect (fun u => (k u-z)^2 * (k u+2*z))
  simp_rw [e,expect_add_distrib,expect_sub_distrib,← mul_expect,expect_const (cell_ne b)]
  unfold defect z
  ring

theorem defect_nn {k : Site → ℝ} (hk : ∀ u ∈ cell b, 0 ≤ k u) : 0 ≤ defect b k := by
  rw [defect_eq]
  exact Finset.expect_nonneg fun u hu => mul_nonneg (sq_nonneg _)
    (add_nonneg (hk u hu) (mul_nonneg (by norm_num) (Finset.expect_nonneg hk)))

theorem defect_pay {k : Site → ℝ} (hk : ∀ u ∈ cell b, 0 ≤ k u) (h : ¬balanced b k) :
    ((cell b).expect k)^3 ≤ 2*vol b * defect b k := by
  unfold balanced at h
  push Not at h
  obtain ⟨u,hu,g⟩ := h
  let z := (cell b).expect k
  have hn : 0 ≤ z := Finset.expect_nonneg hk
  let f := fun u => (k u-z)^2 * (k u+2*z)
  have hf (u) (h : u ∈ cell b) : 0 ≤ f u :=
    mul_nonneg (sq_nonneg _) (add_nonneg (hk _ h) (by positivity))
  have e : z^3 ≤ 2*f u := by
    have e := pow_le_pow_left₀ (show 0 ≤ z/2 by positivity) g 2
    rw [sq_abs] at e
    change (z/2)^2 ≤ (k u-z)^2 at e
    unfold f
    linarith only [mul_le_mul_of_nonneg_right e hn,mul_nonneg (sq_nonneg (k u-z)) (hk _ hu)]
  have a := Finset.single_le_sum hf hu
  rw [defect_eq,expect_eq_sum_div_card (cell b) (f := f),cell_vol]
  rw [mul_assoc,mul_div_cancel₀ _ (vol_pos _).ne']
  exact e.trans (mul_le_mul_of_nonneg_left a (by norm_num))

end Bands
end Marks
end Toth
