module

public import Toth.BandTariffs

/-! Verify the final union bounds and compute a dimension-only price. -/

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
  {C : Set Site} {H W W₀ : Group} {p v : Score} {k : ℝ≥0∞} {d b : ℕ}

namespace Budgeting

open Shell
variable {m n i j t ℓ : ℕ} {x y : ℝ}


def tickGap (m : ℕ) := ((m:ℝ)^1800000)⁻¹

theorem Level.quarter (z : Base s m d) (v : Level m i x) (l : i+1 ≤ j) :
    x*((m:ℝ)^j)⁻¹ ≤ 1/4 := by
  have k := z.mp
  rw [mul_inv_le_iff₀ (by positivity)]
  linarith [(z.c4.mul v).up (j := j) (by omega)]

theorem Base.coarse_error (z : Base s m d) :
    reserveError (m^5000) (m^1600) (m^20) (threshold m) ≤ 1/4 := by
  have p := z.nPower 5000
  have t := z.nPower 1600
  have t' := z.nPower 20
  have v := ((p.mul t).add ((p.mul t').add (p.mul (t.add z.c1))))
  have g := (z.c4.mul v).exponential z (by decide)
  have k : 4*(↑(m^5000:ℕ)*↑(m^1600:ℕ)+(↑(m^5000:ℕ)*↑(m^20:ℕ)+
      ↑(m^5000:ℕ)*(↑(m^1600:ℕ)+1)) : ℝ) ≤ exp (threshold m) :=
    g.trans (exp_le_exp.mpr (z.large (by decide)))
  unfold reserveError
  rw [exp_neg,show ∀ a b c y : ℝ, a*(b*y)+(a*(c*y)+a*(b*y+y)) =
    (a*b+(a*c+a*(b+1)))*y from fun _ _ _ _ => by ring,
    mul_inv_le_iff₀ (exp_pos _)]
  linarith

theorem Base.gap_error (z : Base s m d) :
    pieces s * gapCost (m^1800000) (m^400) ((m:ℝ)^1000000) (bandError m) ≤ 1/4 := by
  have l := z.mp
  have v := z.c1.add ((z.nPower 400).mul z.c2)
  have k₁ := Level.quarter (j := 1000000) z ((z.c2.mul z.P).mul (z.c2.mul v)) (by decide)
  have k₂ := Level.quarter (j := 2000000) z
    ((z.c2.mul z.P).mul (z.c2.mul ((z.nPower 1800000).mul v))) (by decide)
  have u : bandError m ≤ ((m:ℝ)^1000000)⁻¹ :=
    inv_anti₀ (by positivity) (z.increasing (by decide))
  have g := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 2*(pieces s:ℝ)*2)
  unfold gapCost
  rw [← pow_mul,div_eq_mul_inv,div_eq_mul_inv]
  unfold bandError at *
  linarith

theorem Base.push (z : Base s m d) :
    4*((m:ℝ)^1000000)*(3*tickGap m)*↑(m^23500 : ℕ) + 3*tickGap m ≤ bandBase m := by
  have p := z.mp
  have i := ((((z.c4.mul (z.power 1000000)).mul z.c3).mul (z.nPower 23500)).add z.c3).mul
    (z.power 600000)
  rw [show ∀ x y w : ℝ, 4*x*(3*y)*w+3*y = (4*x*3*w+3)*y from fun _ _ _ => by ring,
    tickGap,bandBase,mul_inv_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact i.up (by decide)


theorem Base.billing (z : Base s m d) :
    Pricing s m d (m^30000) (m^18000) (m^3000) (m^5000) (m^1600)
      (m^60) (m^80) (m^20) (m^23500) (m^48000) (bank m) (m^270)
      (m^400) 24 (m^1000) (blockStart m 24) (m^1800000)
      (gridStep m) m (threshold m) (threshold m) ((m:ℝ)^11500) ((m:ℝ)^250)
      (outerStep m) (notchStep m) ((m:ℝ)^260) (bandBase m) (bandError m)
      (tickGap m) ((m:ℝ)^1000000) := by
  have p := z.mp
  refine ⟨z.reserves,z.shift,z.lengths,z.heat,?_,by unfold tickGap;positivity,
    z.le _,?_,z.push,by linarith [z.coarse_error,z.gap_error]⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow m 23500]
    exact (((z.nPower 5000).mul (z.c2.mul z.M)).mul (z.nPower 18000)).up (by decide)
  rw [tickGap,Nat.cast_pow,mul_inv_cancel₀ (by positivity)]

theorem Base.room (z : Base s m d) (w : Dimensions s m d A) :
    RoomCost s A d (m^18000) (m^19000) (tickGap m) ((m:ℝ)^1900000) := by
  have p := z.mp
  refine ⟨pos_of_mul_pos_right (zero_lt_one.trans_le z.time) p.le,
    by unfold tickGap;positivity,inv_le_one_of_one_le₀ (z.le _),by positivity,?_,?_⟩
  · have k : Level m 1 (core A).card :=
      ⟨z.two,by positivity,by rw [pow_one];exact Nat.cast_le.mpr w.coreSize⟩
    apply Nat.cast_le (α := ℝ) |>.mp
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    rw [Nat.cast_pow m 19000]
    exact (((z.c1.add k).mul (z.nPower 18000)).add (z.c6.mul z.dia)).up (by decide)
  rw [tickGap,← mul_assoc,mul_comm ((m:ℝ)^1900000),le_mul_inv_iff₀ (by positivity)]
  have g := ((z.M.mul (((z.nPower 19000).mul (z.nPower 19000)).mul
    (z.power 1800000)))).up (j := 1900000) (by decide)
  refine le_trans (le_mul_of_one_le_left (by positivity)
    (show 1 ≤ (rate s:ℝ)*m by rw [mul_comm];exact z.time)) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left g (by positivity)



def bill (m d : ℕ) := (m:ℝ)^(12000000*d)

theorem Base.cost_le (z : Base s m d) (w : Dimensions s m d A) :
    2 * Cue.price s A ((m:ℝ)^1900000) d ≤ ENNReal.ofReal (bill m d) := by
  have a : Fintype.card (Slots.Cuts.Block s × core A) = pieces s * (core A).card := by
    simp [Slots.Cuts.Block]
  have k : Level m 1 (core A).card :=
    ⟨z.two,by positivity,by rw [pow_one];exact Nat.cast_le.mpr w.coreSize⟩
  have b := z.c1.add ((z.P.mul k).mul (z.power 1900000))
  have i := (z.c2.mul (b.pow (6*d))).up (j := 12000000*d) (by have := z.size;change 1 + 1900003 * (6*d) ≤ _;omega)
  unfold Cue.price Slots.Cuts.Named.value
  rw [Finset.card_univ,a,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (by positivity),
    ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num),Nat.cast_mul]
  exact ENNReal.ofReal_le_ofReal i

theorem Base.places (z : Base s m d) (k : W.card ≤ m^5000) :
    W.card+1 ≤ bank m := by
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add_one]
  have i : Level m 5000 W.card := ⟨z.two,by positivity,by exact_mod_cast k⟩
  exact ((i.add z.c1).exponential z (by decide)).trans z.bank_lower



variable {Y B₀ S₀ : Group} {M : ℕ → Group} {P : ℕ → Finset ℕ}

def Ready (s : ℝ) (m : ℕ) (W W₀ Y : Group) (A : Finset Site) (v : Score) :=
  ∃ B S₀ M P, Special s W W₀ Y B S₀ A v M (blockStart m) P (m^400) 24 (m^1000)
    (m^270) (m^3000) (m^5000) (m^1600) (m^60) (m^80) (m^20)

theorem Base.exchange (z : Base s m d) (u : W.card ≤ m^5000)
    (f : District s W W₀ Y C m d (m^30000) (gridStep m) m (threshold m) v)
    (w : Ready s m W W₀ Y A v) (mp : Measurable p) (hv : (∫⁻ ω, v ω ∂law s) ≠ ∞)
    (l : ∀ᵐ ω ∂law s, v ω ≠ 0 → ∃ x y,
      x ∈ gates s ω A C ∧ y ∈ gates s ω A C ∧ (gates s ω A C).card + 1 < A.card ∧
      ∀ η, Insertion s A C x y d ω η → v ω ≤ p η) :
    (∫⁻ ω, v ω ∂law s) ≤ ENNReal.ofReal (bill m d) * ∫⁻ ω, p ω ∂law s := by
  obtain ⟨B,S₀,M,P,h⟩ := w
  have y := f.dim A (h.plan.inside h.inner)
  exact (h.exchange f z.billing (z.places u) (z.room y) mp hv l).trans
    (mul_le_mul_of_nonneg_right (z.cost_le y) (by exact bot_le))

end Budgeting
end Renewal
end Account
end Room
end Trace
end Toth
