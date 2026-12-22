module

public import Toth.Collision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Pass from uniform local comparisons and one auxiliary reader mean to closing at every selected scale. -/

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

namespace Seal

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D A : Finset Site} {C : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d : ℕ} {K : ℝ≥0∞}


open Planar


open Filter Real Toth.Dyadic
variable {Z M ε : ℝ} {i B : ℕ}

def left (M Z : ℝ) := ⌈Z/M⌉₊
def right (M Z : ℝ) := ⌈4*M*Z⌉₊
def cost (M : ℝ) := 6*M^3
def error (M ε : ℝ) := ((2+M^2)+3*cost M)*ε

structure Samples (s : ℝ) (a n : ℕ) (M ε : ℝ) where
  D : Finset Site
  c : Site → ℕ
  r : ℕ
  m : ℕ
  b : ℕ
  j : ℕ
  d : ℕ
  L : ℕ
  V₁ : Finset Point → ℕ → Bool
  V₂ : Finset Point → ℕ → Bool
  J₁ : Finset Edge
  J₂ : Finset Edge
  U₁ : Set Sample
  U₂ : Set Sample
  inner : D ⊆ square (n-1)
  contains : square (b+1) ⊆ D
  sub : D ⊆ square (L*a)
  factor : Grid.factor L ≤ M
  widths : m ≤ b
  tight : Narrow D c m j
  net : Network (region D c)
  depth : Depth D c b d a
  mean : 8 * (conductance s a / M) ≤ ∫ ω, abundance s D cut r m b j ω ∂law s
  one : OpenPrice s D cut c J₁ (maskOf c V₁) U₁ (ENNReal.ofReal M)
  two : OpenPrice s D cut c J₂ (maskOf c V₂) U₂ (ENNReal.ofReal M)
  near₁ : localizes D c (maskOf c V₁) m
  near₂ : localizes D c (maskOf c V₂) b
  far : ∀ ω ∈ U₂, avoids s ω D c (maskOf c V₂) a
  prob₁ : (law s).real U₁ᶜ ≤ ε
  prob₂ : (law s).real U₂ᶜ ≤ ε
  fix₁ : InnerCover s D c V₁ U₁ r m b (ENNReal.ofReal ε)
  fix₂ : OuterCover s D c V₂ U₂ r b (ENNReal.ofReal ε)

theorem cost_pos (b : 1 ≤ M) : 0 < cost M := by unfold cost;positivity

theorem left_bounds (b : 1 ≤ M) (t : M ≤ Z) :
    0 < left M Z ∧ Z ≤ M * left M Z ∧ (4:ℝ)*left M Z ≤ 8*(Z/M) := by
  have m : 0 < M := zero_lt_one.trans_le b
  have z : 1 ≤ Z/M := (one_le_div m).mpr t
  refine ⟨Nat.ceil_pos.mpr (zero_lt_one.trans_le z),?_,?_⟩
  · exact (div_le_iff₀' m).mp (Nat.le_ceil _)
  unfold left
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans z)]

theorem right_bounds (b : 1 ≤ M) (t : M ≤ Z) :
    4*M*Z ≤ right M Z ∧ M * (right M Z+1:ℕ) ≤ cost M * Z ∧
      M * (right M Z+1:ℕ) ≤ cost M * left M Z := by
  have m : 0 < M := zero_lt_one.trans_le b
  have z := b.trans t
  have w := one_le_mul_of_one_le_of_one_le b z
  have p : M * (right M Z+1:ℕ) ≤ 6*M^2*Z := by
    unfold right
    push_cast
    have h := Nat.ceil_lt_add_one (show 0 ≤ 4*M*Z by positivity)
    calc
      _ ≤ M * (6 * (M*Z)) := mul_le_mul_of_nonneg_left (by linarith) m.le
      _ = _ := by ring
  refine ⟨Nat.le_ceil _,p.trans ?_,p.trans ?_⟩
  · unfold cost
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ b (by decide : 2 ≤ (3:ℕ))) (by norm_num)) (by positivity)
  calc
    _ ≤ 6 * M^2 * (M * left M Z) := mul_le_mul_of_nonneg_left (left_bounds b t).2.1 (by positivity)
    _ = _ := by unfold cost;ring

theorem expense_small (g : Growing s) (b : 1 ≤ M) (e : 0 < ε) :
    ∀ᶠ i in atTop, expense (left M (scale s i)) (right M (scale s i)) ≤ ε := by
  have h : Tendsto (fun x : ℝ => exp (-x/64)) atTop (nhds 0) := by
    refine tendsto_exp_atBot.comp ?_
    exact tendsto_neg_atTop_atBot.atBot_div_const (by norm_num : (0:ℝ) < 64)
  obtain ⟨L,z⟩ := eventually_atTop.1 (h.eventually (ge_mem_nhds (half_pos e)))
  have p : 0 < M := zero_lt_one.trans_le b
  filter_upwards [g.top.eventually (eventually_ge_atTop M),
    g.top.eventually (eventually_ge_atTop (L*M))] with i a d
  have l : L ≤ (left M (scale s i) : ℝ) := ((le_div_iff₀ p).mpr d).trans (Nat.le_ceil _)
  have y : L ≤ (right M (scale s i) : ℝ) := by
    have e := (right_bounds b a).1
    have u := (div_le_self (g.scale_pos i).le b)
    have x := le_trans ((le_div_iff₀ p).mpr d) u
    exact x.trans ((le_mul_of_one_le_left (g.scale_pos i).le (by linarith : 1 ≤ 4*M)).trans e)
  have d₁ := z (4*left M (scale s i)) (by linarith)
  have d₂ := z _ y
  exact (add_le_add d₁ d₂).trans (add_halves _).le


variable {n a : ℕ}

theorem Samples.start {η : ℝ} (e₀ : error M ε ≤ η) (w : Samples s a n M ε) (b : 1 ≤ M) (e : 0 ≤ ε) (ha : 0 < a)
    (t : M ≤ conductance s a)
    (x : expense (left M (conductance s a)) (right M (conductance s a)) ≤ ε) :
    Nonempty (Input s a a n (conductance s a) (cost M) η) := by
  let Z := conductance s a
  let N := right M Z
  let h := left M Z
  obtain ⟨l,h₁,h₂⟩ := left_bounds b t
  obtain ⟨n₁,n₂,n₃⟩ := right_bounds b t
  have k := zero_le_one.trans b
  have z := k.trans t
  refine ⟨⟨w.D,w.c,w.r,w.m,w.b,w.j,w.d,w.L,N,h,maskOf w.c w.V₁,maskOf w.c w.V₂,
    w.J₁,w.J₂,w.U₁,w.U₂,M,M,M^2*ε,ε,w.contains (by simp [square_iff];omega),w.inner,w.sub,
    w.widths,w.tight,w.depth,l,h₂.trans w.mean,?_,w.one,w.two,w.near₁,w.near₂,w.far,
    ⟨k,n₃⟩,⟨k,n₂⟩,⟨by positivity,?_⟩,⟨e,w.fix₂.bound w.net w.contains N⟩,?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w.factor z)
      (by norm_num : (0:ℝ) ≤ 4)).trans (by rwa [← mul_assoc])
  · have i : square w.m ⊆ w.D := (square_mono (w.widths.trans (Nat.le_succ _))).trans w.contains
    refine (w.fix₁.bound w.net w.inner i w.depth ha w.sub N).trans ?_
    rw [← ENNReal.ofReal_mul e,← ENNReal.ofReal_natCast h,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ε * (M * (M*h)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul w.factor h₁ z k) e
      _ = _ := by ring
  · refine le_trans ?_ e₀
    dsimp only [N,h]
    unfold error
    linarith only [x,w.prob₁, mul_le_mul_of_nonneg_left w.prob₂ (cost_pos b).le,
      mul_le_mul_of_nonneg_left x (cost_pos b).le]



def Uniform (s : ℝ) (u w : ℕ) : Prop :=
  ∃ (B : ℕ) (M ε : ℝ), 1 ≤ M ∧ 0 < ε ∧ error M ε ≤ theta s/2 ∧
    ∀ᶠ i in atTop, good s u w i → Nonempty (Samples s (2^i) (2^(i+B)) M ε)

theorem Uniform.annuli {u w : ℕ} (h : Uniform s u w) (g : Growing s) : Annuli s u w := by
  obtain ⟨B,M,ε,b,e,l,f⟩ := h
  refine ⟨B,cost M,cost_pos b,?_⟩
  filter_upwards [f,g.top.eventually (eventually_ge_atTop M),expense_small g b e] with i r t x
  intro w
  obtain ⟨j⟩ := r w
  exact j.start l b e.le (by positivity) t x


end Seal
end Account
end Room
end Trace
end Toth
