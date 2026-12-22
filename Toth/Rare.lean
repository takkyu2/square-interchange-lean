module

public import Toth.StillBand

/-! Weighted error estimates with measurable covers. Countable information can be fixed before applying a local comparison. -/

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

open Toth.Change Shell

variable {i j h N m n b d : ℕ} {I J : Set U} {q a a' : ℝ} {E : Finset Edge}
  {R B₀ U₀ X₀ : ℝ} {G : Group} {c : Layer} {S : Set Sample}

variable {x y w L : ℝ} {o : Bool}


def Rare (s : ℝ) (v : Score) (S : Set Sample) (x : ℝ) :=
  0 ≤ x ∧ ∃ T : Set Sample, MeasurableSet T ∧
  (∀ᵐ ω ∂law s, v ω ≠ 0 → ω ∈ S → ω ∈ T) ∧
  (∫⁻ ω, T.indicator v ω ∂law s) ≤ ENNReal.ofReal x * ∫⁻ ω, v ω ∂law s

variable {T : Set Sample}

theorem rare (m : MeasurableSet S) (n : 0 ≤ x)
    (e : (∫⁻ ω, S.indicator v ω ∂law s) ≤ ENNReal.ofReal x * ∫⁻ ω, v ω ∂law s) :
    Rare s v S x :=
  ⟨n,S,m,ae_of_all _ fun _ _ => id,e⟩

theorem Rare.bound (h : Rare s v S x) :
    (∫⁻ ω, S.indicator v ω ∂law s) ≤ ENNReal.ofReal x * ∫⁻ ω, v ω ∂law s := by
  obtain ⟨_,T,_,g,k⟩ := h
  refine (lintegral_mono_ae ?_).trans k
  filter_upwards [g] with ω e
  by_cases l : S.indicator v ω = 0
  · rw [l];exact bot_le
  have i := Set.mem_of_indicator_ne_zero l
  rw [Set.indicator_of_mem i] at l ⊢
  rw [Set.indicator_of_mem (e l i)]

theorem Rare.mono (h : Rare s v S x) (e : ∀ᵐ ω ∂law s, v ω ≠ 0 → ω ∈ T → ω ∈ S)
    (g : x ≤ y) : Rare s v T y := by
  obtain ⟨z,U,l,p,k⟩ := h
  refine ⟨z.trans g,U,l,?_,k.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal g)
    bot_le)⟩
  filter_upwards [p,e] with ω a b z u
  exact a z (b z u)

theorem Rare.sub (h : Rare s v S x) (e : T ⊆ S) : Rare s v T x :=
  h.mono (ae_of_all _ fun _ _ w => e w) le_rfl

theorem Rare.raise (h : Rare s v S x) (e : x ≤ y) : Rare s v S y :=
  h.mono (ae_of_all _ fun _ _ => id) e

theorem Rare.union (g : Rare s v S x) (h : Rare s v T y) (mv : Measurable v) :
    Rare s v (S ∪ T) (x+y) := by
  obtain ⟨u,Y,m,l,k⟩ := g
  obtain ⟨w,Z,n,c,d⟩ := h
  refine ⟨by positivity,Y ∪ Z,m.union n,?_,?_⟩
  · filter_upwards [l,c] with ω a b z j
    exact Or.imp (a z) (b z) j
  rw [ENNReal.ofReal_add u w,add_mul]
  refine le_trans ?_ (add_le_add k d)
  rw [← lintegral_add_left (mv.indicator m)]
  refine lintegral_mono fun ω => ?_
  by_cases z : ω ∈ Y
  · rw [Set.indicator_of_mem z,Set.indicator_of_mem (show ω ∈ Y ∪ Z from .inl z)]
    exact le_self_add
  by_cases r : ω ∈ Z
  · rw [Set.indicator_of_mem r,Set.indicator_of_mem (show ω ∈ Y ∪ Z from .inr r)]
    exact le_add_self
  simp [z,r]

theorem rare_null (s : ℝ) (v : Score) : Rare s v ∅ 0 :=
  rare MeasurableSet.empty le_rfl (by simp)

theorem rare_cover {α : Type*} (V : Finset α) (Y : α → Set Sample) (mv : Measurable v)
    (g : ∀ i ∈ V, Rare s v (Y i) x)
    (k : ∀ᵐ ω ∂law s, v ω ≠ 0 → ω ∈ S → ∃ i ∈ V, ω ∈ Y i) :
    Rare s v S (V.card*x) := by
  have p : Rare s v (⋃ i ∈ V, Y i) (V.card*x) := by
    clear k
    induction V using Finset.induction_on with
    | empty => simpa using rare_null s v
    | @insert i V e ih =>
      specialize ih (fun t u => g t (Finset.mem_insert_of_mem u))
      rw [Finset.card_insert_of_notMem e,Nat.cast_add_one,add_mul,one_mul,add_comm]
      simpa using (g i (Finset.mem_insert_self ..)).union ih mv
  refine p.mono ?_ le_rfl
  filter_upwards [k] with ω t a b
  simpa using t a b


theorem rare_scaled (m : MeasurableSet S) (n : 0 ≤ x) (h : 0 < a)
    (e : ENNReal.ofReal a * (∫⁻ ω, S.indicator v ω ∂law s) ≤
      ENNReal.ofReal y * ∫⁻ ω, v ω ∂law s) (z : y ≤ a*x) :
    Rare s v S x := by
  refine rare m n ?_
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr h).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc,← ENNReal.ofReal_mul h.le]
  exact e.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal z) bot_le)

theorem rare_univ {α : Type*} [Fintype α] (Y : α → Set Sample) (mv : Measurable v)
    (g : ∀ i, Rare s v (Y i) x)
    (k : ∀ᵐ ω ∂law s, v ω ≠ 0 → ω ∈ S → ∃ i, ω ∈ Y i) :
    Rare s v S (Fintype.card α*x) := by
  simpa using rare_cover (s := s) (S := S) Finset.univ Y mv (fun i _ => g i)
    (by simpa using k)


end Renewal
end Account
end Room
end Trace
end Toth
