module

public import Toth.Coil
import Mathlib.Tactic.Linarith

/-! Supply and reconstruction counts from two mean bounds. The probability event works simultaneously for every admissible partition. -/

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

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D A : Finset Site} {C : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d : ℕ} {K : ℝ≥0∞}

open Grid Real

variable {r m b n N h a u : ℕ} {X Y : Site} {keep : Point → Bool} {δ B : ℝ}

structure Layout (D : Finset Site) (c : Site → I) (keep : Point → Bool)
    (r m b d u a : ℕ) : Prop where
  space : Geometry D c keep r m b
  tight : Narrow D c m d
  depth : Depth D c b u a

def expense (n N : ℕ) : ℝ := exp (-(4*n:ℝ)/64) + exp (-(N:ℝ)/64)

theorem simultaneous (s : ℝ) (Xr : X ∈ square r) (Yr : Y ∈ square r)
    (hx : X ∈ D) (hy : Y ∈ D) (ne : X ≠ Y)
    (ha : 0 < a) (sub : D ⊆ square (h*a))
    (lo : (4*n:ℝ) ≤ ∫ ω, abundance s D {X,Y} r m b d ω ∂law s)
    (hi : 4 * (Grid.factor h * conductance s a) ≤ N) :
    ∃ E : Set Sample, MeasurableSet E ∧ (law s).real E ≤ expense n N ∧
      ∀ ω ∉ E, Both s ω D X Y → ∀ (c : Site → I) keep u,
        Layout D c keep r m b d u a →
        Supply s D c keep X Y (detect D {X,Y} c b) n (N+1) (data s D {X,Y} c ω) := by
  let f := abundance s D {X,Y} r m b d
  let g := farCount s D (incident D) a univ
  have e : Concentrated (law s) f := abundance_concentrated ..
  have v : Concentrated (law s) g := far_concentrated ..
  have j : 4 * (∫ ω, g ω ∂law s) ≤ N := (mul_le_mul_of_nonneg_left
    (far_mean s (incident D) (show (D : Set Site) ⊆ (square (h*a) : Set Site) from sub) ha)
    (by norm_num : (0:ℝ) ≤ 4)).trans hi
  let E := {ω | f ω ≤ (4*n:ℝ)/4}
  let F := {ω | (N:ℝ) ≤ g ω}
  refine ⟨E ∪ F,(measurableSet_le e.meas measurable_const).union
    (measurableSet_le measurable_const v.meas),
    (measureReal_union_le E F).trans (add_le_add (e.lower lo) (v.upper j)),?_⟩
  intro ω k e c keep u t
  have x : ¬ f ω ≤ (4*n:ℝ)/4 := fun h => k (.inl h)
  have y : ¬ (N:ℝ) ≤ g ω := fun h => k (.inr h)
  refine t.space.supply Xr Yr hx hy ne e (F := entrants s D {X,Y} r m b d ω) ?_ ?_ ?_
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [entrants_card]
    unfold f at x
    linarith
  · intro z hz
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hz
    exact t.tight.turns hg
  exact Nat.cast_le.mp ((t.depth.bound s ω {X,Y}).trans (not_le.mp y).le)

theorem tariff {c : Site → ℕ} (s : ℝ) (Xr : X ∈ square r) (Yr : Y ∈ square r)
    (hx : X ∈ D) (hy : Y ∈ D) (ne : X ≠ Y)
    (ha : 0 < a) (sub : D ⊆ square (h*a))
    (lo : (4*n:ℝ) ≤ ∫ ω, abundance s D {X,Y} r m b d ω ∂law s)
    (hi : 4 * (Grid.factor h * conductance s a) ≤ N)
    (l : Layout D c keep r m b d u a)
    (hn : 0 < n) (k : 1 ≤ K)
    (fee : ((n+(N+1)+n:ℕ):ℝ≥0∞) * (K^6 / (n:ℝ≥0∞)) ≤ ENNReal.ofReal B)
    {F : Set Sample} (mf : MeasurableSet F) (pf : (law s).real F ≤ δ)
    (good : ∀ᵐ ω ∂law s, ω ∉ F → Both s ω D X Y →
      Covered s D {X,Y} c (common D c) ω keep K) :
    Tariff s D c keep X Y (detect D {X,Y} c b) n (N+1) K B (expense n N + δ) := by
  obtain ⟨E,me,pe,z⟩ := simultaneous (I := ℕ) s Xr Yr hx hy ne ha sub lo hi
  refine ⟨hn,k,⟨hx,hy⟩,ne,fee,E ∪ F,me.union mf,?_,?_⟩
  · have t := ENNReal.ofReal_le_ofReal ((measureReal_union_le E F).trans (add_le_add pe pf))
    rwa [ofReal_measureReal] at t
  filter_upwards [good] with ω h
  exact fun k e => ⟨h (fun a => k (.inr a)) e,z ω (fun a => k (.inl a)) e _ _ _ l⟩


theorem Tariff.weaken {c : Site → ℕ} {back : Log → Finset Point} {δ' B' : ℝ}
    (v : Tariff s D c keep X Y back n N K B δ) (e : δ ≤ δ') (f : B ≤ B') :
    Tariff s D c keep X Y back n N K B' δ' := by
  obtain ⟨E,me,t,g⟩ := v.supplied
  exact ⟨v.quota,v.pos,v.pt,v.distinct,v.fee.trans (ENNReal.ofReal_le_ofReal f),
    E,me,t.trans (ENNReal.ofReal_le_ofReal e),g⟩


end Account
end Room
end Trace
end Toth
