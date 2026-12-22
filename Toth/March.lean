module

public import Toth.Iso

/-! A chain of translates supplies a separating crossing without reflecting any path. -/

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

namespace Tube

open Planar Grid

namespace Divider

open Course Course.Bars

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {a b x y z : Site} {i j k h : ℕ} {f : ℕ → Site}

theorem chunk (s : ℝ) (g : 0 < k) (h : 0 < n)
    (u : (f 0).1 ≤ 0) (v : (n:ℤ) ≤ (f k).1) :
    ∃ i < k, Fan.vertical s n (262144*n) ≤
      k * supply s (room n) (plaza n) (f i) (f (i+1)) := by
  let F i := supply s (room n) (plaza n) (f i) (f (i+1))
  obtain ⟨i,e,p⟩ := Finset.exists_max_image (Finset.range k) F (Finset.nonempty_range_iff.mpr g.ne')
  have d := Finset.sum_le_sum (s := Finset.range k) (fun j r => p j r)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at d
  exact ⟨i,Finset.mem_range.mp e,(add_supply s h g u v).trans d⟩

def march (z : Site) (i : ℕ) : Site := (i*z.1,i*z.2)

theorem locate (s : ℝ) (hn : 0 < n)
    (h : (j:ℤ) ≤ 2*z.1) (a : |z.2| ≤ z.1) (g : 0 < j) (v : j ≤ 65536*n) :
    ∃ x ∈ square n, j * Fan.vertical s n (262144*n) ≤
        (65538:ℝ)*n * supply s (room n) (plaza n) x (z+x) := by
  have t : 0 < z.1 := by omega
  let r := z.1.toNat
  let k := n/r+1
  have m : n ≤ k*r := by
    have t₀ : 0 < r := by unfold r;omega
    exact (Nat.lt_mul_div_succ n t₀).le.trans (by rw [Nat.mul_comm])
  have p : (r:ℤ) = z.1 := Int.toNat_of_nonneg t.le
  have w : (n:ℤ) ≤ (march z k).1 := by
    simp only [march,← p]
    exact_mod_cast m
  obtain ⟨i,e,q⟩ := chunk (f := march z) s (Nat.succ_pos _) hn (by simp [march]) w
  have d : march z (i+1) = z + march z i := by
    ext <;> simp [march] <;> ring
  rw [d] at q
  have x : march z i ∈ square n := by
    have l : i*r ≤ n := (Nat.mul_le_mul_right r (Nat.le_of_lt_succ e)).trans (Nat.div_mul_le_self ..)
    have l' : (i:ℤ)*z.1 ≤ n := by rw [← p];exact_mod_cast l
    have o := mul_le_mul_of_nonneg_left (abs_le.mp a).1 (Int.natCast_nonneg i)
    have u := mul_le_mul_of_nonneg_left (abs_le.mp a).2 (Int.natCast_nonneg i)
    rw [square_iff,march]
    have := mul_nonneg (Int.natCast_nonneg i) t.le
    rw [mul_neg] at o
    omega
  refine ⟨_,x,(mul_le_mul_of_nonneg_left q (Nat.cast_nonneg j)).trans ?_⟩
  rw [← mul_assoc]
  have k₁ : j*k ≤ 65538*n := by
    unfold k
    rw [Nat.mul_comm j,Nat.succ_mul]
    have p₁ := Nat.mul_le_mul_left (n/r) (show j ≤ 2*r by omega)
    rw [mul_left_comm] at p₁
    have := Nat.div_mul_le_self n r
    omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast k₁)
    (integral_nonneg (concentrated ..).nonneg)


def inside (n : ℕ) : Set Site := square (98304*n)
def center (n : ℕ) : Set Site := square (65537*n)

theorem position (s : ℝ) (hn : 0 < n) (d : x ≠ y) (u : span x y ≤ 65536*n) :
    ∃ a ∈ center n, ∃ b ∈ center n, a ≠ b ∧
      (law s).real (linked s (radius n x) x y) ≤ (law s).real (linked s (inside n) a b) ∧
      span x y * Fan.vertical s n (262144*n) ≤
        (65538:ℝ)*n * supply s (room n) (plaza n) a b := by
  obtain ⟨r,b,h,i⟩ := align x y
  let z := Frame.site r b (y + -x)
  have e : 0 < span x y := by
    unfold span
    by_contra! a
    exact d (Prod.ext (by omega) (by omega))
  obtain ⟨a,m,t⟩ := locate s hn h i e u
  have l : z+a ∈ square (65537*n) := by
    have j := (turn_span x y r b).trans_le u
    change span 0 z ≤ _ at j
    unfold span at j
    rw [square_iff] at m ⊢
    simp only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] at j ⊢
    omega
  refine ⟨a,square_mono (by omega) m,z+a,l,?_,spin s m r b,t⟩
  intro g
  have j := congrArg Prod.fst g
  change a.1 = z.1 + a.1 at j
  change _ ≤ 2*z.1 at h
  omega

end Divider
end Tube
end Account
end Room
end Trace
end Toth
