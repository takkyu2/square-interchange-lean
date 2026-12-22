module

public import Toth.Levels

/-! An adaptive conditional estimate for the sum of logarithmic gap losses. Split only on the labels in the refreshed region. -/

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


variable {B₀ X₀ : ℝ} {G : Group}

theorem Feasible.raise {P K B : ℝ≥0∞} (h : Feasible s W C F V n a r v P K ω)
    (e : K ≤ B) : Feasible s W C F V n a r v P B ω := by
  obtain ⟨z,H,t,l,d,y,b,c,f,p,w⟩ := h
  exact ⟨z,H,t,l,d,y,b,c,f,p.trans e,w⟩

def expFee (x : ℝ) := ENNReal.ofReal (exp x)

theorem combine (x y t : ℝ) (e : x+y+1 ≤ t) :
    expFee x * expFee y * ENNReal.ofReal (exp 1) ≤ expFee t := by
  unfold expFee
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← exp_add,← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr e)

def Imbalance (s : ℝ) (W G : Group) (C : Set Site) (F V : Finset Edge) (n m L : ℕ)
    (a r b : ℝ) (p v : Score) (T : ℝ) (ω : Sample) :=
  (∀ A ∈ G, Bound s (walls A) n ω) ∧
  Feasible s W C F V n b r v (p ω)
    (expFee (load s G a L ω / m - 1 - T)) ω

theorem Mesh.single (hs : 0 < s) (u : Separate W) (z : Measurable v) (h : Measurable p)
    (e : Mesh s G m n a) (i : ∀ A ∈ G, walls A ⊆ F)
    {T b : ℝ} (g : ∀ᵐ ω ∂law s, p ω ≠ 0 → Imbalance s W G C F V n m L a r b p v T ω)
    (y : Labels G L) :
    (∫⁻ ω in {ω | label s G a L ω = y}, p ω ∂law s) ≤
      expFee (-T) * ∫⁻ ω, v ω ∂law s := by
  let B := {ω | label s G a L ω = y}
  have mb : MeasurableSet B := ((label_meas ..).eq measurable_const).setOf
  let X := (∑ A ∈ G, (readLabel y A:ℝ)) / m
  have k : ∀ᵐ ω ∂law s, B.indicator p ω ≠ 0 → ω ∈ noticeable s G n a (readLabel y) ∧
      Feasible s W C F V n b r v (B.indicator p ω) (expFee (X-1-T)) ω := by
    filter_upwards [g] with ω j
    intro t
    have l : ω ∈ B := by_contra fun l => t (indicator_of_notMem l _)
    rw [indicator_of_mem l] at t ⊢
    obtain ⟨s₀,z₀⟩ := j t
    refine ⟨mem_iInter₂.mpr fun A h => ?_,?_⟩
    · rw [label_value (show label s G a L ω = y from l) h]
      exact deficit_notice (s₀ _ h) _ _
    have d : X = load s G a L ω / m := by
      unfold X load
      rw [Finset.sum_congr rfl (g := fun A => (deficit s A a L ω:ℝ))
        (fun A w => by rw [label_value (show label s G a L ω = y from l) w])]
    rwa [d]
  rw [← lintegral_indicator mb]
  refine (coarse hs u z (h.indicator mb) (fun ω => e.conditional i ω (readLabel y)) k).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ bot_le
  rw [neg_div]
  exact combine (-X) (X-1-T) (-T) (by linarith)

theorem cover_cost {X : Type*} [Fintype X] (E : X → Set Sample)
    (h : Measurable p) (mh : ∀ i, MeasurableSet (E i))
    (g : ∀ᵐ ω ∂law s, p ω ≠ 0 → ∃ i, ω ∈ E i) {β : ℝ≥0∞}
    (q : ∀ i, (∫⁻ ω in E i, p ω ∂law s) ≤ β) :
    (∫⁻ ω, p ω ∂law s) ≤ Fintype.card X * β := by
  refine le_trans (b := ∫⁻ ω, ∑ i, (E i).indicator p ω ∂law s)
    (lintegral_mono_ae ?_) ?_
  · filter_upwards [g] with ω u
    by_cases d : p ω = 0
    · rw [d];exact bot_le
    obtain ⟨i,k⟩ := u d
    exact le_trans (indicator_of_mem k p).ge (Finset.single_le_sum
      (f := fun i => (E i).indicator p ω) (fun _ _ => bot_le) (Finset.mem_univ i))
  rw [lintegral_finsetSum _ fun i _ => h.indicator (mh i)]
  exact (Finset.sum_le_sum fun i _ =>
    (lintegral_indicator (mh i) p).le.trans (q i)).trans (by simp)

theorem Mesh.total (hs : 0 < s) (u : Separate W) (z : Measurable v) (h : Measurable p)
    (e : Mesh s G m n a) (i : ∀ A ∈ G, walls A ⊆ F)
    {T b : ℝ} (g : ∀ᵐ ω ∂law s, p ω ≠ 0 → Imbalance s W G C F V n m L a r b p v T ω) :
    (∫⁻ ω, p ω ∂law s) ≤ expFee (G.card * log (L+1) - T) * ∫⁻ ω, v ω ∂law s := by
  have d := cover_cost (s := s) (fun y : Labels G L => {ω | label s G a L ω = y}) h
    (fun _ => ((label_meas ..).eq measurable_const).setOf) (ae_of_all _ fun _ _ => ⟨_,rfl⟩)
    (e.single hs u z h i g)
  unfold Labels at d
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,← mul_assoc] at d
  rw [expFee,sub_eq_add_neg,exp_add,exp_nat_mul,exp_log (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  simpa only [expFee,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ L+1),
    ENNReal.ofReal_add (Nat.cast_nonneg L) zero_le_one,ENNReal.ofReal_natCast,
    ENNReal.ofReal_one] using d

end Renewal
end Account
end Room
end Trace
end Toth
