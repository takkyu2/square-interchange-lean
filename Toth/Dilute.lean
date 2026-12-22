module

public import Toth.OrderFixed

/-! One-sided bound for a congested interval. The affected cells and the choice of stretch can depend on the entire configuration. -/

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

open Toth.Change
variable {N i n : ℕ} {I J : Set U} {q a a' : ℝ} {E : Finset Edge}

theorem sum_rule (z : Stretch I J q) (m : Measurable v) {t : ℝ≥0∞}
    (h : ∀ᵐ ω ∂law s, p ω ≠ 0 → ∃ j : Fin N, t * p ω ≤
      factorAt i E (z.g (notch j)) ω * v (Change.move i E (z.f (notch j)) ω)) :
    t * (∫⁻ ω, p ω ∂law s) ≤ N * (∫⁻ ω, v ω ∂law s) := by
  let A (j : Fin N) (ω : Sample) :=
    factorAt i E (z.g (notch j)) ω * v (Change.move i E (z.f (notch j)) ω)
  have b (j : Fin N) := (z.law (notch j)).slab s i E
  have c (j) : Measurable (A j) := (b j).factor.mul (m.comp (b j).move)
  have l (j) : (∫⁻ ω, A j ω ∂law s) = ∫⁻ ω, v ω ∂law s := (b j).apply v m
  refine (lintegral_const_mul_le _ _).trans (le_trans
    (b := ∫⁻ ω, ∑ j : Fin N, A j ω ∂law s) (lintegral_mono_ae ?_) ?_)
  · filter_upwards [h] with ω r
    by_cases d : p ω = 0
    · rw [d,mul_zero];exact bot_le
    obtain ⟨j,k⟩ := r d
    exact k.trans (Finset.single_le_sum (f := fun j => A j ω) (fun _ _ => bot_le)
      (Finset.mem_univ _))
  rw [lintegral_finsetSum _ (fun j _ => c j)]
  simp [l]

structure DoorCost (s : ℝ) (C : Set Site) (A : Finset Site) (ω : Sample) (d b : ℕ) : Prop where
  short : Short A d
  capacity : (gates s ω A C).card + 1 < A.card
  count : (core A).card ≤ b
  area : 2*A.card ≤ b

def batchFee (b d : ℕ) (A : Finset Site) := ENNReal.ofReal ((b:ℝ)^(89*d*A.card))

theorem DoorCost.ready (h : DoorCost s C A ω d b) (hs : 0 < s)
    (hb : 8 ≤ (b:ℝ)) (he : exp 1 ≤ b) (hd : 1 ≤ d) (db : d ≤ b)
    (sm : a' ≤ 1) (k : 1 ≤ (b:ℝ)*((rate s:ℝ)*a'))
    (eq : gates s ω A C = gates s ξ A C)
    (g : Separated s A ξ a') (u : Fair s ξ A) :
    1 ≤ batchFee b d A * law s (matchesAt s C A ω ξ) := by
  have y := h.capacity
  rw [eq] at y
  have l := priced_of_gaps hs hb he hd db h.count h.area h.short y sm k g
  refine (one_fill l u eq).trans (mul_le_mul_of_nonneg_right ?_ bot_le)
  have m := h.area
  have w : 1 ≤ (b:ℝ) := by linarith
  refine (feeAll_le w hd (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
  exact pow_le_pow_right₀ w (Nat.mul_le_mul_left _ (by omega))

def untouched (A : Finset Site) (E : Finset Edge) (J : Set U) (c : Layer) :=
  incident A ⊆ E ∨ Disjoint ((Change.active J (incident A) c).image Prod.fst) E

structure Tariffs (s : ℝ) (a a' : ℝ) (N b d : ℕ) : Prop where
  pos : 0 < s
  small : a' ≤ 1
  nn : 0 ≤ a'
  twice : 2*a' ≤ a
  mesh : 4*N*a' ≤ a
  min : 8 ≤ (b:ℝ)
  exp : Real.exp 1 ≤ b
  diam : 1 ≤ d
  room : d ≤ b
  rate : 1 ≤ (b:ℝ)*((Toth.rate s:ℝ)*a')

def Congested (s : ℝ) (W : Group) (C : Set Site) (E : Finset Edge) (i N b d : ℕ)
    (z : Stretch I J q) (a a' : ℝ) (p v : Score) (t : ℝ≥0∞) (ω : Sample) :=
  4*q*(ticks E (ω i)).card ≤ 1 ∧
  ∃ H : Group, H ⊆ W ∧
    (∀ A ∈ W, A ∉ H → untouched A E J (ω i)) ∧
    (∀ A ∈ H, DoorCost s C A ω d b) ∧
    (questions (H.image walls) (ω i)).card < N ∧
    (∀ A ∈ H, Separated s A ω a) ∧
    ∃ n : ℕ, ∃ K : ℝ≥0∞, n+1 ≤ (Change.active I E (ω i)).card ∧
      t * ((∏ A ∈ H, batchFee b d A)*size W^H.card*K) ≤ 2^n ∧
      ∀ j : Fin N, let ξ := Change.move i E (z.f (notch j)) ω
        (∀ A ∈ H, Separated s A ξ a') → ∀ ζ,
        let η := replace (H.biUnion core) ξ ζ
        (∀ A ∈ W, book s η A C = book s ω A C) → p ω ≤ K * v η

theorem dilute {z : Stretch I J q} (r : Tariffs s a a' N b d)
    (h : Separate W) (m : Measurable v) {t : ℝ≥0∞}
    (k : ∀ᵐ ω ∂law s, p ω ≠ 0 → Congested s W C E i N b d z a a' p v t ω) :
    t * (∫⁻ ω, p ω ∂law s) ≤ N * (ENNReal.ofReal (exp 1) * ∫⁻ ω, v ω ∂law s) := by
  refine le_trans (sum_rule (N := N) (E := E) (i := i) z (pool_meas m s W) ?_)
    (mul_le_mul_of_nonneg_left (pool_law m s W) bot_le)
  filter_upwards [k,z.fair_all s i E] with ω u w
  intro g
  obtain ⟨c,H,l,f,e,x,y,n,K,hh,small,work⟩ := u g
  obtain ⟨j,R⟩ := z.separated E i x r.nn r.twice r.mesh y
  let ξ := Change.move i E (z.f (notch j)) ω
  have good : priceable s C H (batchFee b d) ω ξ := by
    intro A o
    exact (e A o).ready r.pos r.min r.exp r.diam r.room r.small r.rate
      (gate_eq ..) (R A o) (w N j A)
  have no (A) (a : A ∈ W) (d : A ∉ H) : book s ξ A C = book s ω A C :=
    z.stable _ (f A a d)
  have me := rebuild h l no good v (work j R) m
  refine ⟨j,(mul_le_mul_of_nonneg_left me bot_le).trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (small.trans (z.gain (notch j) c hh)) bot_le
end Renewal
end Account
end Room
end Trace
end Toth
