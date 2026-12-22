module

public import Toth.WallSlots

/-! Redraw prescribed counts on any set of edges while maintaining the local separation tests. -/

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


namespace Staging

open Budgeting

variable {m : ℕ} {M : ℕ → Edge → ℕ} {Y : Set Sample}

structure Space (s : ℝ) (W : Group) (F : Finset Edge) (m : ℕ) (ω : Sample) : Prop where
  apart : Separate W
  size : ∀ A ∈ W, (walls A).card+1 ≤ m
  bound : ∀ A ∈ W, ∀ i < pieces s, Capped (walls A \ F) m (ω i)
  gaps : ∀ A ∈ W, ∀ i < pieces s, Gapped (walls A \ F) (extreme m) (ω i)

structure Redrawn (s : ℝ) (W : Group) (F : Finset Edge) (m : ℕ) (M : ℕ → Edge → ℕ)
    (ω ξ : Sample) : Prop where
  fixed : Across F ω ξ
  counts : ∀ i < pieces s, ∀ e ∈ F, (ξ i e).1 = M i e
  flags : Flags s W (extreme m) ξ

def edgeRate (s : ℝ) (m n : ℕ) : ℝ := pieces s * ((2*(n:ℝ)+1) * (20001 * log m))

theorem edgeRate_nn (l : 1 ≤ m) (s : ℝ) (n : ℕ) : 0 ≤ edgeRate s m n := by
  have g := log_nonneg ((Nat.one_le_cast (α := ℝ)).mpr l)
  unfold edgeRate;positivity

theorem high_rate (q : Base s m d) :
    1 ≤ (m:ℝ)^20001 * ((rate s:ℝ)*gridStep m) := by
  have e := q.mp
  rw [show 20001 = 20000+1 by rfl,pow_succ,gridStep,
    show (m:ℝ)^20000 * m * ((rate s:ℝ)*((m:ℝ)^20000)⁻¹) =
      m * (rate s:ℝ) * ((m:ℝ)^20000 * ((m:ℝ)^20000)⁻¹) by ac_rfl,
    mul_inv_cancel₀ (by positivity),mul_one]
  exact q.time

theorem slots_bound (q : Base s m d) (h : Space s W F m ω) (l : n ≤ m)
    (b : ∀ i < pieces s, ∀ e ∈ F, M i e ≤ n) :
    ∃ E : Set Sample, MeasurableSet E ∧
      1 ≤ expFee (F.card * edgeRate s m n) * law s E ∧
      ∀ ζ ∈ E, Redrawn s W F m M ω (replace F ω ζ) := by
  have w := fun i (hi : i < pieces s) => room_windows (F := F) q h.apart h.size
    (c := ω i) (fun A t => h.bound _ t _ hi) l
  choose! J p using w
  let Z (i : ℕ) (e : Edge) := reserved (M i e) (fun j => J i (e,j))
  have a (i) (hi : i < pieces s) (e) (t : e ∈ F) (j) (u : j < M i e) :
      (e,j) ∈ roster F n :=
    Finset.mem_product.mpr ⟨t,Finset.mem_range.mpr (u.trans_le (b _ hi _ t))⟩
  have r (i) (hi : i < pieces s) (e) (t : e ∈ F) : MeasurableSet (Z i e) :=
    reserved_meas fun _ u => (p i hi).measurable _ (a _ hi _ t _ u)
  refine ⟨chart Z F s,chart_meas r,?_,?_⟩
  · have y := q.large (show 1 ≤ 20001 by decide)
    have u (i) (hi : i < pieces s) (e) (t : e ∈ F) :
        1 ≤ ENNReal.ofReal (((m:ℝ)^20001)^(2*n+1)) * clockLaw s (Z i e) :=
      reserved_le q.pos (fun _ x => (p i hi).measurable _ (a _ hi _ t _ x))
        (fun _ x => (p i hi).size _ (a _ hi _ t _ x)) (q.exp₁.trans y) (b _ hi _ t)
        ((Nat.cast_le.mpr l).trans y) (high_rate q)
    have v := chart_lower r u
    have g : (m:ℝ)^20001 = exp (20001*log m) := by
      rw [← Nat.cast_ofNat (n := 20001) (R := ℝ),Real.exp_nat_mul,Real.exp_log q.mp]
    rw [g,← Real.exp_nat_mul] at v
    change 1 ≤ expFee _ ^ _ * _ at v
    rw [expFee_pow] at v
    convert v using 3
    unfold edgeRate
    push_cast
    ring
  intro ζ u
  have f (i) (w : i < pieces s) : fits (M i) (J i) F (replace F ω ζ i) := by
    intro e j
    have y := reserved_iff.mp (show ζ i e ∈ Z i e from u i (Finset.mem_range.mpr w) e j)
    simp only [replace,Finset.mem_coe,j,ite_true]
    exact y
  refine ⟨Across.redraw F ω ζ,fun i l e t => (f i l e t).1,?_⟩
  intro A t i v
  have y : extreme m ≤ gridStep m := by
    unfold extreme width
    exact mul_le_of_le_one_right q.step_pos.le (exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _)))
  have g := f i v
  have w₀ := p i v
  have η : ∀ x ∉ F, ω i x = replace F ω ζ i x := fun _ z => by simp [replace,z]
  have h₀ := h.gaps _ t _ v
  exact g.gaps t (b i v) w₀ y η h₀

theorem Space.apply {P : ℝ≥0∞} {c : ℝ}
    (q : Base s m d) (h : Space s W F m ω) (l : n ≤ m)
    (b : ∀ i < pieces s, ∀ e ∈ F, M i e ≤ n) (k : Measurable v)
    (r : ∀ ξ, Redrawn s W F m M ω ξ → P ≤ expFee c * v ξ) :
    P ≤ expFee (F.card * edgeRate s m n + c) * refresh s F v ω := by
  obtain ⟨E,a,g,u⟩ := slots_bound q h l b
  rw [expFee_add]
  exact integrate_lower a g (given_meas k _ _) (ae_of_all _ (fun _ t => r _ (u _ t)))

end Staging

end Renewal
end Account
end Room
end Trace
end Toth
