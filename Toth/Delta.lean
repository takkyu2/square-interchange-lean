module

public import Toth.Dot

/-! Bilinear change in the marked score averaged over two independent uniform sites. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

open Finset

variable {s t : ℝ}

def delta (s : ℝ) (x y : Site) (w : World) : ℝ :=
  z s x w * z s y w * inner 0
    (previous s false x w - previous s false y w) (forward s false x w - forward s false y w)

theorem difference (a b c d : Site) :
    inner 0 (a-b) (c-d) =
      (sqDist a d + sqDist b c - (sqDist a c + sqDist b d)) / 2 := by
  simp [inner,sqDist]
  ring

def pair (s : ℝ) (x y : Site) (w : World) :=
  field s false false x w * field s true false y w +
  field s false true x w * field s true true y w

theorem delta_expand (s : ℝ) (x y : Site) (w : World) :
    delta s x y w = z s x w * dot s y w + z s y w * dot s x w -
      pair s x y w - pair s y x w := by
  rw [delta,co_inner]
  simp only [co_sub,dot,pair,field,endpt,Bool.false_eq_true,↓reduceIte]
  unfold z
  split_ifs <;> ring

def deltaMean (s : ℝ) (F : Finset Site) (w : World) :=
  F.expect fun x => F.expect fun y => delta s x y w

def coupled (s : ℝ) (F : Finset Site) (d : Bool) (w : World) :=
  avg F (field s false d) w * avg F (field s true d) w

theorem expect_times {I : Type*} (F : Finset I) (f g : I → ℝ) :
    (F.expect fun x => F.expect fun y => f x * g y) = F.expect f * F.expect g := by
  simp_rw [← mul_expect,← expect_mul]

theorem delta_avg (s : ℝ) (F : Finset Site) (w : World) :
    deltaMean s F w / 2 = avg F (z s) w * avg F (dot s) w -
      coupled s F false w - coupled s F true w := by
  have a : (F.expect fun x => F.expect fun y => pair s y x w) =
      (F.expect fun x => F.expect fun y => pair s x y w) :=
    expect_comm F F (fun i j => pair s j i w)
  have b : (F.expect fun x => F.expect fun y => z s y w * dot s x w) =
      (F.expect fun x => F.expect fun y => z s x w * dot s y w) :=
    expect_comm F F (fun i j => z s j w * dot s i w)
  unfold deltaMean
  simp only [delta_expand,expect_sub_distrib,expect_add_distrib,a,b]
  simp only [pair,expect_add_distrib,expect_times,coupled,avg]
  ring

theorem delta_sq (s : ℝ) (x y : Site) (w : World) :
    delta s x y w ^ 2 ≤ 4 * (sqDist 0 (previous s false x w)^2 +
      sqDist 0 (forward s false x w)^2 + sqDist 0 (previous s false y w)^2 +
      sqDist 0 (forward s false y w)^2) := by
  let a := previous s false x w
  let b := previous s false y w
  let c := forward s false x w
  let d := forward s false y w
  have l (r : Bool) : |(co r a-co r b)*(co r c-co r d)| ≤
      co r a^2+co r b^2+co r c^2+co r d^2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (co r a+co r b),sq_nonneg (co r c+co r d),
      sq_nonneg ((co r a-co r b)+(co r c-co r d)),sq_nonneg ((co r a-co r b)-(co r c-co r d))]
  have h : |inner 0 (a-b) (c-d)| ≤ sqDist 0 a+sqDist 0 c+sqDist 0 b+sqDist 0 d := by
    simp only [co_inner,co_sub,norm_co]
    exact (abs_add_le ..).trans (by linarith [l true,l false])
  have aux (p q r u : ℝ) : (p+q+r+u)^2 ≤ 4*(p^2+q^2+r^2+u^2) := by
    nlinarith [sq_nonneg (p-q),sq_nonneg (p-r),sq_nonneg (p-u),
      sq_nonneg (q-r),sq_nonneg (q-u),sq_nonneg (r-u)]
  unfold delta z
  split_ifs <;> simp only [mul_one,one_mul,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0)]
  · exact (sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2).trans (aux ..)
  all_goals positivity

end Marks
end Toth
