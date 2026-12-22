module

public import Toth.Prorate
public import Toth.Wipe

/-! Conditional upper tails for interior rings. A realized book can be restored even with too many boundary gates for free prescription. -/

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
variable {c e : Layer} {F V : Finset Edge} {u t : Tick}
  {T : Finset U} {n N : ℕ} {a r : ℝ}

open Shell
variable {m L j : ℕ} {Y : Finset Site → ℕ}

variable {R Q P₀ X₀ B₀ U₀ : ℝ} {G : Group} {S : Set Sample}


structure Reweight (s : ℝ) (A : Finset Site) (C : Set Site) (v : Score) (X : ℝ)
    (ω : Sample) : Prop where
  change : ∀ ζ ∈ matchesAt s C A ω ω, v ω ≤ expFee X * v (replace (core A) ω ζ)

theorem Reweight.bound (m : Measurable v) (h : Reweight s A C v X₀ ω)
    (k₀ : 1 ≤ k * law s (matchesAt s C A ω ω)) :
    v ω ≤ k * expFee X₀ * refresh s (core A) v ω :=
  integrate_lower (match_meas ..) k₀ (given_meas m _ ω) (ae_of_all _ h.change)

theorem busy_meas (s : ℝ) (F : Finset Edge) (U : ℝ) : MeasurableSet (busy s F U) :=
  measurableSet_le measurable_const ((measurable_of_countable _).comp (sum_meas _))

theorem busy_conditional (s : ℝ) (F : Finset Edge) {a : ℝ} (ha : 0 ≤ a)
    (U : ℝ) (ω : Sample) :
    law s {ζ | replace F ω ζ ∈ busy s F U} ≤
      expFee (pieces s * (F.card:ℝ) * extra s a - a*U) := by
  have h : {ζ | replace F ω ζ ∈ busy s F U} = busy s F U := by
    ext ζ
    exact Iff.of_eq (busy_local s F U (replace F ω ζ) ζ fun i e g => by simp [replace,g])
  rw [h,← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  simpa only [Finset.card_product,Finset.card_range,Nat.cast_mul,Shell.extra,busy]
    using count_upper s (Finset.range (pieces s) ×ˢ F) a ha U

theorem busy_cost {Y : ℝ} (m : Measurable v) (ms : MeasurableSet S)
    (ha : 0 ≤ a)
    (k₀ : pieces s * ((core A).card:ℝ) * extra s a - a*U₀ + (Y+X₀) ≤ -B₀)
    (h : ∀ᵐ ω ∂law s, ω ∈ S → v ω ≠ 0 → Reweight s A C v X₀ ω ∧
      1 ≤ expFee Y * law s (matchesAt s C A ω ω)) :
    (∫⁻ ω, (S ∩ busy s (core A) U₀).indicator v ω ∂law s) ≤
      expFee (-B₀) * ∫⁻ ω, v ω ∂law s := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (expFee_mono k₀) bot_le)
  rw [expFee_add,expFee_add Y,← refresh_law m s (core A)]
  apply local_weight (m.indicator (ms.inter (busy_meas ..))) m
    (busy_conditional s (core A) ha U₀)
  filter_upwards [h] with ω p l
  have u := Set.mem_of_indicator_ne_zero l
  rw [Set.indicator_of_mem u] at l ⊢
  obtain ⟨z,e⟩ := p u.1 l
  exact ⟨u.2,z.bound m e⟩


theorem Allowance.restore (hs : 0 < s) (h : Allowance s A C ω d R Q)
    (f : Distinct ω) (j : Fair s ω A) (u : exp 1 ≤ exp R) (ea : a ≤ 1)
    (w : 1 ≤ exp R*((rate s:ℝ)*a)) (g : Separated s A ω (width a L))
    (e : (deficit s A a L ω:ℝ) ≤ U₀) :
    1 ≤ expFee (Q*(R+U₀)) * law s (matchesAt s C A ω ω) := by
  let i := deficit s A a L ω
  have b : exp R ≤ exp (R+i) := exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  have v : SameWall s A ω ω := ⟨fun _ _ => rfl,fun _ _ _ _ _ _ => Iff.rfl⟩
  have r : 0 ≤ R := zero_le_one.trans (exp_le_exp.mp u)
  have z : 0 < a := pos_of_mul_pos_right
    (pos_of_mul_pos_right (zero_lt_one.trans_le w) (exp_pos _).le) (by positivity)
  have l : width a i ≤ 1 := (mul_le_of_le_one_right z.le
    (exp_le_one_iff.mpr (by simp))).trans ea
  have t : 2*d*Fintype.card (Board s A ω C) ≤ effort s A C ω d := by
    simp [Board,Deck,effort]
  have n : Fintype.card (Row s A ω) = ticksTotal s A ω := by
    simp [Row,Rows,Fintype.card_sigma,ticksTotal,Gap]
  have w' : 1 ≤ exp (R+i)*((rate s:ℝ)*width a i) := by
    refine w.trans (le_of_eq ?_)
    rw [width,exp_add,exp_neg]
    field_simp
  apply (v.ready hs (u.trans b) t (h.work.trans b) w' l (deficit_best g) f j h.short).trans
  apply mul_le_mul_of_nonneg_right _ bot_le
  rw [n,preservation,← exp_nat_mul]
  refine expFee_mono (mul_le_mul ((Nat.cast_le.mpr (le_max_right ..)).trans h.price)
    (by gcongr) (by positivity) (le_trans (by positivity) h.price))



theorem busy_after_wall {Y t : ℝ} (hs : 0 < s) (m : Measurable v) (ms : MeasurableSet S)
    (ht : 0 ≤ t) (u : exp 1 ≤ exp R) (ea : a ≤ 1) (w : 1 ≤ exp R*((rate s:ℝ)*a))
    (k₀ : pieces s * ((core A).card:ℝ) * Shell.extra s t - t*U₀ +
      (Q*(R+Y)+X₀) ≤ -B₀)
    (h : ∀ᵐ ω ∂law s, ω ∈ S → v ω ≠ 0 → Reweight s A C v X₀ ω ∧
      Allowance s A C ω d R Q ∧ Separated s A ω (width a L) ∧
      (deficit s A a L ω:ℝ) ≤ Y) :
    (∫⁻ ω, (S ∩ busy s (core A) U₀).indicator v ω ∂law s) ≤
      expFee (-B₀) * ∫⁻ ω, v ω ∂law s := by
  apply busy_cost (C := C) m ms ht k₀
  filter_upwards [h,fair s A,Reversal.no_ties s] with ω g j f
  intro l p
  obtain ⟨z,b,o,e⟩ := g l p
  exact ⟨z,b.restore hs f j u ea w o e⟩

theorem initial_loss (h : A ∈ W) (u : ω ∉ high s W a L U₀) :
    (deficit s A a L ω:ℝ) ≤ U₀+1 :=
  (Finset.single_le_sum (f := fun B => (deficit s B a L ω:ℝ))
    (fun _ _ => by positivity) h).trans (le_of_not_ge u)


end Renewal
end Account
end Room
end Trace
end Toth
