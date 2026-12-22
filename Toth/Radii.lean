module

public import Toth.Columns

/-! Translate the logarithmic wall estimates and the trigger-count bounds to an estimate on each larger time band. -/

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


structure RadiusPlan (W W₀ Y B S₀ : Group) (M : ℕ → Group)
    (r : ℕ → ℕ) (P : ℕ → Finset ℕ) (t K h k : ℕ) : Prop where
  mono : Monotone M
  pad : ∀ j, j < 2*r K + 1 → Padded W (M j) (M (j+1))
  outer : M (2*r K + 1) ⊆ B
  inner : B ⊆ W₀
  inside : B ⊆ W
  start : t ≤ 2*r 0
  blocks : Blocks P r K h (2*k)
  selected : ∀ j < K, ∀ l ∈ P j, ∀ A ∈ M (2*(l+1)), A ∉ M (2*l+1) → A ∈ Y ∧ A ∈ S₀

def windowsWide (n : ℕ) (w : ℝ) (j : ℕ) := w*(4*n+1)^j

structure Lengths (n K : ℕ) (w : ℝ) : Prop where
  count : 1 ≤ n
  pos : 0 < w
  small : windowsWide n w K ≤ 1/2

variable {K : ℕ} {r : ℕ → ℕ} {P : ℕ → Finset ℕ}

theorem Lengths.mono (h : Lengths n K w) : Monotone (windowsWide n w) :=
  fun _ _ e => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) e) h.pos.le

theorem Lengths.apply (g : Lengths n K w) (o : Bool)
    (e : Admissible x) (p : j < K) :
    ∃ q, ∃ _z : Stretch (band o x (windowsWide n w j))
        (band o x (windowsWide n w (j+1))) q, 4*q*n ≤ 1 := by
  have y : 0 < windowsWide n w j := by unfold windowsWide;have := g.pos;positivity
  obtain ⟨q,z,u,_⟩ := e.expand y (le_refl 1) g.count
    (w := windowsWide n w (j+1)) (by unfold windowsWide;rw [pow_succ];exact le_of_eq (by ring))
    ((g.mono p).trans g.small) o
  exact ⟨_,z,u⟩

theorem RadiusPlan.lt (z : RadiusPlan W W₀ Y B S₀ M r P t K h k₁) (e : j < K)
    (p : i ∈ P j) : i < r K :=
  ((z.blocks.inside j e i p).2).trans_le (z.blocks.mono e)

theorem RadiusPlan.sub (z : RadiusPlan W W₀ Y B S₀ M r P t K h k₁)
    (e : i ≤ 2*r K + 1) : M i ⊆ B :=
  (z.mono e).trans z.outer

theorem RadiusPlan.active (z : RadiusPlan W W₀ Y B S₀ M r P t K h k₁)
    (e : j < K) (p : i ∈ P j) :
    Padded W (M (2*i)) (M (2*i+1)) ∧ Padded W (M (2*i+1)) (M (2*(i+1))) := by
  have k := z.lt e p
  rw [show 2*(i+1) = 2*i+1+1 by omega]
  exact ⟨z.pad _ (by omega),z.pad _ (by omega)⟩

theorem RadiusPlan.plan (z : RadiusPlan W W₀ Y B S₀ M r P t K h k₁)
    (f : District s W W₀ Y C m d L a R X₀ v) (l : Lengths n K w)
    (q : ShiftBudget s m d n n₁ b k₁ y₁ y₂ (width a L) R₁ X₀)
    (p : 0 ≤ a) (o : Bool) (e : Admissible x)
    (g : ∀ ω ∈ S, Flags s B (2*width a L) ω ∧ Flags s S₀ y₁ ω ∧
      (ticks (footprint B) (ω i)).card ≤ n) :
    Sweepable s W C i n₁ b d y₁ y₂ X₀ v S (fun l => M (2*l)) (fun l => M (2*l+1))
      P (fun j => band o x (windowsWide n w j)) K := by
  refine ⟨fun _ _ h => z.mono (Nat.mul_le_mul_left 2 h),
    fun _ _ h => band_mono _ _ (l.mono h),fun _ => band_meas ..,
    fun _ h _ y => z.active h y,?_⟩
  intro j a' k u
  obtain ⟨t,b₀,v₀⟩ := l.apply o e a'
  obtain ⟨c,d⟩ := z.active a' u
  have y := z.lt a' u
  refine ⟨t,b₀,?_⟩
  filter_upwards [f.shield] with ω j₀ s₀ w₀
  obtain ⟨u₁,u₂,u₃⟩ := j₀ w₀
  obtain ⟨k₁,k₂,k₃⟩ := g _ s₀
  exact q.move f.dim c d (z.sub (by omega)) z.inside (z.selected _ a' _ u)
    f.disjoint (by unfold width;positivity) u₁ u₂ z.inner u₃ k₁ k₂ k₃ b₀ v₀


structure Heat (n n₁ t K h k r : ℕ) (B δ : ℝ) : Prop where
  count : n < h^K*t
  fee : 0 < k
  tall : B+log 2 ≤ t*log 2/2
  nn : 0 ≤ δ
  rare : K*(r:ℝ)*(n₁*exp 1) ≤ exp B * δ

theorem RadiusPlan.mass (z : RadiusPlan W W₀ Y B S₀ M r P t K h k₁)
    (f : District s W W₀ Y C m d L a R X₀ v) (l : Lengths n K w)
    (q : ShiftBudget s m d n n₁ b k₁ y₁ y₂ (width a L) R₁ X₀)
    (p : 0 ≤ a) (u : W.card+1 ≤ b) (j : Heat n n₁ t K h k₁ (r K) B₀ δ)
    (ms : MeasurableSet S)
    (g : ∀ ω ∈ S, Flags s B (2*width a L) ω ∧ Flags s S₀ y₁ ω ∧
      (ticks (footprint B) (ω i)).card ≤ n)
    (o : Bool) (x : ℝ) (e : Admissible x) :
    Rare s v (S ∩ crowded (footprint (M t)) i t o x w) δ := by
  have k := z.plan f l q p o e (S := S ∩ crowded (footprint (M t)) i t o x w)
    (fun ω m => g ω m.1)
  have w₀ := ms.inter (crowded_meas (footprint (M t)) i t o x w)
  refine rare_scaled w₀ j.nn (exp_pos B₀) ?_ j.rare
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast,mul_assoc (_*_),mul_assoc (n₁:ℝ≥0∞)]
  apply k.compare z.blocks j.fee q.tariff f.disjoint f.meas (q.spend f.dim u) j.tall w₀
  filter_upwards with ω i₀ _
  have j₀ := i₀.2
  constructor
  · simp only [windowsWide,pow_zero,mul_one]
    exact (show t ≤ volumeIn (band o x w) (M t) (ω i) from j₀).trans
      (volumeIn_le _ (z.mono z.start) (Subset.refl _))
  exact ((Finset.card_filter_le ..).trans ((Finset.card_le_card
    (ticks_sub (ω i) (footprint_mono (z.sub (Nat.le_succ _))))).trans (g ω i₀.1).2.2)).trans_lt
    j.count

theorem RadiusPlan.shelter (z : RadiusPlan W W₀ Y B S₀ M r P t K h k₁)
    (f : District s W W₀ Y C m d L a R X₀ v) (l : Lengths n K w)
    (q : ShiftBudget s m d n n₁ b k₁ y₁ y₂ (width a L) R₁ X₀)
    (p : 0 ≤ a) (u : W.card+1 ≤ b) (j : Heat n n₁ t K h k₁ (r K) B₀ δ)
    (ms : MeasurableSet S) (k : E ⊆ footprint (M 0))
    (g : ∀ ω ∈ S, Flags s B (2*width a L) ω ∧ Flags s S₀ y₁ ω ∧
      (ticks (footprint B) (ω i)).card ≤ n) :
    Shelter s W C M E i n t w δ v S := by
  have e : t ≤ 2*r K := z.start.trans (Nat.mul_le_mul_left _ (z.blocks.mono (Nat.zero_le K)))
  have b : ∀ j < t, Padded W (M j) (M (j+1)) := fun _ h => z.pad _ (by omega)
  refine ⟨k,b,f.disjoint,(by
    have j := l.mono (Nat.zero_le K)
    simpa [windowsWide] using j.trans l.small),l.count,z.mass f l q p u j ms g,?_⟩
  intro o x hx
  filter_upwards [f.shield] with ω y e₀ w₀
  obtain ⟨r,s,_⟩ := y e₀
  obtain ⟨m,_,n⟩ := g _ w₀
  exact ⟨s.quiet f.disjoint r (by unfold width;positivity) m b
    (fun _ _ => (z.pad _ (by omega)).enlarge (z.sub (by omega)) z.inside) z.inner,
    (Finset.card_le_card (ticks_sub _ (footprint_mono (z.sub (by omega))))).trans n⟩


end Renewal
end Account
end Room
end Trace
end Toth
