module

public import Toth.Radii

/-! Combine coarse and local bounds, using the larger neighborhood only for the total slope loss of the dilation. -/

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

open Toth.Change Shell

variable {i j h N m n b d : ℕ} {I J : Set U} {q a a' : ℝ} {E : Finset Edge}
  {R B₀ U₀ X₀ : ℝ} {G : Group} {c : Layer} {S : Set Sample}

variable {y : ℝ} {F : Finset Edge} {M : ℕ → Group} {t : ℕ}

variable {L T j₀ : ℕ} {Q P₀ : ℝ} {Y : Group}

variable {B S₀ : Group} {n₁ k₁ L₁ : ℕ} {w x R₁ y₁ y₂ δ : ℝ}

variable {K n₂ m₀ n₀ T₀ t₀ t₁ N₁ : ℕ} {r : ℕ → ℕ} {P : ℕ → Finset ℕ}
  {U₁ a₀ a₁ a₂ L₂ b₀ : ℝ}


def backdrop (s : ℝ) (B S₀ : Group) (a a' : ℝ) (N : ℕ) :=
  {ω | Flags s B a ω ∧ Flags s S₀ a' ω ∧ Bound s (footprint B) N ω}

theorem backdrop_meas (s : ℝ) (B S₀ : Group) (a a' : ℝ) (N : ℕ) :
    MeasurableSet (backdrop s B S₀ a a' N) :=
  (flags_meas ..).inter ((flags_meas ..).inter (bound_meas ..))

structure Reserves (s : ℝ) (m d L N n₀ T₀ t₀ n₁ T t₁ : ℕ)
    (a R X B U₀ U₁ y₁ : ℝ) : Prop where
  coarse : Ample s m d L n₀ T₀ t₀ a R X B U₀
  light : Ample s m d L n₁ T t₁ a R X B U₁
  total : pieces s * (m:ℝ) * |Shell.extra s 1| - N +
    ((ceilingCost m d n₀:ℝ)*(R+(U₀+1))+X) ≤ -B
  larger : n₀ ≤ N
  thick : 2*width a L ≤ minimum a U₀
  thin : y₁ ≤ minimum a U₁

def reserveError (T₀ t₀ t₁ : ℕ) (B : ℝ) :=
  T₀*(t₀*exp (-B)) + (T₀*(t₁*exp (-B)) + T₀*(t₀*exp (-B)+exp (-B)))

theorem flags_of_le (h : Flags s W a ω) (e : y ≤ a) :
    Flags s W y ω := fun _ p => separated_shrink (h _ p) e

theorem District.background (f : District s W W₀ Y C m d L a R X₀ v)
    (q : Reserves s m d L N n₀ T₀ t₀ n₁ T t₁ a R X₀ B₀ U₀ U₁ y₁)
    (u : B.card ≤ T₀) (p : S₀ ⊆ B)
    (g : ∀ A ∈ B, QuietArea s W W₀ Y A v n₀ T₀ t₀)
    (l : ∀ A ∈ S₀, QuietArea s W W₀ Y A v n₁ T t₁) :
    Rare s v (backdrop s B S₀ (2*width a L) y₁ N)ᶜ (reserveError T₀ t₀ t₁ B₀) := by
  have y := (Finset.card_le_card p).trans u
  have r := (f.spread g q.coarse).union
    ((f.spread l q.light).union (f.bound g q.coarse q.total q.larger) f.meas) f.meas
  refine r.mono (ae_of_all _ fun ω _ t => ?_) (by unfold reserveError;gcongr)
  by_contra e
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at e
  exact t ⟨flags_of_le e.1 q.thick,flags_of_le e.2.1 q.thin,e.2.2⟩

structure Special (s : ℝ) (W W₀ Y B S₀ : Group) (A : Finset Site) (v : Score)
    (M : ℕ → Group) (r : ℕ → ℕ) (P : ℕ → Finset ℕ)
    (t K h k n₀ T₀ t₀ n₁ T t₁ : ℕ) : Prop where
  plan : RadiusPlan W W₀ Y B S₀ M r P t K h k
  main : A ∈ M 0
  cap : B.card ≤ T₀
  spare : S₀ ⊆ B
  global : ∀ A ∈ B, QuietArea s W W₀ Y A v n₀ T₀ t₀
  light : ∀ A ∈ S₀, QuietArea s W W₀ Y A v n₁ T t₁

structure Pricing (s : ℝ) (m d L N n₀ T₀ t₀ n₁ T t₁ n n₂ b k t K h r m₀ : ℕ)
    (a R X B U₀ U₁ y₁ y₂ R₁ w δ a₀ L₂ : ℝ) : Prop where
  provisions : Reserves s m d L N n₀ T₀ t₀ n₁ T t₁ a R X B U₀ U₁ y₁
  shift : ShiftBudget s m d n n₂ b k y₁ y₂ (width a L) R₁ X
  lengths : Lengths n K w
  heat : Heat n n₂ t K h k r B δ
  tally : T₀*(2*m)*N ≤ n
  positive : 0 < a₀
  large : 1 ≤ L₂
  enough : 1 ≤ m₀*a₀
  push : 4*L₂*(3*a₀)*n + 3*a₀ ≤ w
  balance : reserveError T₀ t₀ t₁ B + pieces s * gapCost m₀ t L₂ δ ≤ 1/2


theorem Special.inner (z : Special s W W₀ Y B S₀ A v M r P t K h k₁ n₀ T₀ t₀ n₁ T t₁) :
    A ∈ B := z.plan.sub (Nat.zero_le _) z.main

theorem Special.shelters (z : Special s W W₀ Y B S₀ A v M r P t K h k₁ n₀ T₀ t₀ n₁ T t₁)
    (f : District s W W₀ Y C m d L a R X₀ v)
    (q : Pricing s m d L N n₀ T₀ t₀ n₁ T t₁ n n₂ b k₁ t K h (r K) m₀
      a R X₀ B₀ U₀ U₁ y₁ y₂ R₁ w δ a₀ L₂)
    (u : W.card+1 ≤ b) (i : ℕ) (hi : i < pieces s) :
    Shelter s W C M (walls A) i n t w δ v (backdrop s B S₀ (2*width a L) y₁ N) := by
  have a₁ := q.provisions.coarse.reference.width.le
  refine z.plan.shelter f q.lengths q.shift a₁ u q.heat (backdrop_meas ..)
    ((walls_le z.main).trans (barriers_le _)) ?_
  exact fun _ w => ⟨w.1,w.2.1,(footprint_bound f.dim z.plan.inside z.cap
    (Finset.Subset.refl B) w.2.2 hi).trans q.tally⟩

theorem Special.mist (z : Special s W W₀ Y B S₀ A v M r P t K h k₁ n₀ T₀ t₀ n₁ T t₁)
    (f : District s W W₀ Y C m d L a R X₀ v)
    (q : Pricing s m d L N n₀ T₀ t₀ n₁ T t₁ n n₂ b k₁ t K h (r K) m₀
      a R X₀ B₀ U₀ U₁ y₁ y₂ R₁ w δ a₀ L₂)
    (u : W.card+1 ≤ b) :
    Rare s v {ω | ¬ (Bound s (core A) N ω ∧ Separated s A ω a₀)} (1/2) := by
  have y := f.background q.provisions z.cap z.spare z.global z.light
  have g := shelter_cost (z.shelters f q u) f.meas (backdrop_meas ..) q.positive
    q.large q.enough q.push
  refine (y.union g f.meas).mono (ae_of_all _ fun ω _ w => ?_) q.balance
  by_cases o : ω ∈ backdrop s B S₀ (2*width a L) y₁ N
  · refine .inr ⟨o,fun r => w ⟨o.2.2.mono ?_ le_rfl,r⟩⟩
    exact fun _ m => Finset.mem_biUnion.mpr ⟨A,z.inner,(Finset.mem_filter.mp m).1⟩
  exact .inl o

theorem Special.exchange {p : Score}
    (z : Special s W W₀ Y B S₀ A v M r P t K h k₁ n₀ T₀ t₀ n₁ T t₁)
    (f : District s W W₀ Y C m d L a R X₀ v)
    (q : Pricing s m d L N n₀ T₀ t₀ n₁ T t₁ n n₂ b k₁ t K h (r K) m₀
      a R X₀ B₀ U₀ U₁ y₁ y₂ R₁ w δ a₀ L₂)
    (u : W.card+1 ≤ b) (c : RoomCost s A d N N₁ a₀ b₀)
    (mp : Measurable p) (hv : (∫⁻ ω, v ω ∂law s) ≠ ∞)
    (l : ∀ᵐ ω ∂law s, v ω ≠ 0 → ∃ x y,
      x ∈ gates s ω A C ∧ y ∈ gates s ω A C ∧ (gates s ω A C).card + 1 < A.card ∧
      ∀ η, Insertion s A C x y d ω η → v ω ≤ p η) :
    (∫⁻ ω, v ω ∂law s) ≤ 2 * Cue.price s A b₀ d * ∫⁻ ω, p ω ∂law s := by
  apply c.likely f.meas mp hv (z.mist f q u)
  filter_upwards [l] with ω g x k
  obtain ⟨m,n,u,w,h,e⟩ := g k
  obtain ⟨b,a⟩ := of_not_not x
  exact ⟨C,m,n,⟨(f.dim A (z.plan.inside z.inner)).short,h,u,w,b,a⟩,e⟩


end Renewal
end Account
end Room
end Trace
end Toth
