module

public import Toth.StretchCost

/-! Select a length and a radius, then compare the weighted mass of a crowded interval with unrestricted mass. -/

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


theorem active_meas (F : Finset Edge) (u : MeasurableSet I) :
    Measurable (Change.active I F) := by
  apply measurable_to_countable'
  intro T
  have e (t : Tick) : Measurable fun c => t ∈ Change.active I F c := by
    simp only [Change.active,Finset.mem_filter,mem_ticks]
    have w : Measurable fun c => Slots.time c t := by unfold Slots.time;fun_prop
    exact (measurable_const.and (measurableSet_setOfPred.mp
      (measurableSet_lt measurable_const (measurable_pi_apply t.1).fst))).and
        (measurableSet_setOfPred.mp (w u))
  change MeasurableSet {c | Change.active I F c = T}
  simp only [Finset.ext_iff]
  exact (Measurable.forall fun t => (e t).iff measurable_const).setOf

theorem volume_meas (G : Group) (i : ℕ) (u : MeasurableSet I) :
    Measurable fun ω : Sample => volumeIn I G (ω i) :=
  (measurable_of_countable _).comp ((active_meas _ u).comp (measurable_pi_apply i))

def winAt (b l i : ℕ) (G H : Group) (I J : Set U) :=
  {ω : Sample | 2*b*(volumeIn J H (ω i)-volumeIn J G (ω i)) < volumeIn I G (ω i) ∧
    l ≤ volumeIn I G (ω i)}

theorem winAt_meas (b l i : ℕ) (G H : Group) (u : MeasurableSet I) (v : MeasurableSet J) :
    MeasurableSet (winAt b l i G H I J) :=
  (measurableSet_lt (measurable_const.mul
    ((volume_meas H i v).sub (volume_meas G i v))) (volume_meas G i u)).inter
    (measurableSet_le measurable_const (volume_meas G i u))

theorem winAt_cost {M : Group} {z : Stretch I J q} {l : ℕ}
    (r : Tariffs s a a' N n d) (o : Separate W) (m₀ : Measurable v)
    (u : MeasurableSet I) (y : MeasurableSet J)
    (w : Subsidy W b d n m R X₀) (g : B₀+log 2 ≤ l*log 2/2)
    (t : Padded W G M) (t' : Padded W M H)
    (ms : MeasurableSet S)
    (f : ∀ᵐ ω ∂law s, ω ∈ S → v ω ≠ 0 → Stretches s W M C i N n d I J q a a' X₀ z v ω) :
    (∫⁻ ω in winAt b l i G H I J, expFee B₀ * S.indicator v ω ∂law s) ≤
      N * (expFee 1 * ∫⁻ ω, v ω ∂law s) := by
  rw [← lintegral_indicator (winAt_meas _ _ _ _ _ u y)]
  let E := winAt b l i G H I J
  have e : (E.indicator fun ω => expFee B₀ * S.indicator v ω) =
      fun ω => expFee B₀ * E.indicator (S.indicator v) ω := by
    ext ω;by_cases j : ω ∈ E <;> simp [j]
  rw [e,lintegral_const_mul _ ((m₀.indicator ms).indicator (winAt_meas _ _ _ _ _ u y))]
  apply dilute (C := C) (z := z) (i := i) (E := footprint M) r o m₀
  filter_upwards [f] with ω j k
  have m := Set.mem_of_indicator_ne_zero k
  rw [Set.indicator_of_mem m] at k
  have x := Set.mem_of_indicator_ne_zero k
  rw [Set.indicator_of_mem x] at k
  refine (j x k).run w (fringe_card o t t' m.1) (g.trans ?_) ?_
  · have l₀ := m.2.trans (volumeIn_le (ω i) t.1 (Subset.refl I))
    have hp : 0 ≤ log 2 := log_nonneg (by norm_num)
    gcongr
  rw [Set.indicator_of_mem m,Set.indicator_of_mem x]


variable {I₀ : ℕ → Set U} {P : ℕ → Finset ℕ} {r : ℕ → ℕ}
    {M Z : ℕ → Group} {l D₀ : ℕ}

structure Sweepable (s : ℝ) (W : Group) (C : Set Site) (i N n d : ℕ) (a a' X : ℝ)
    (v : Score) (S : Set Sample) (M Z : ℕ → Group)
    (P : ℕ → Finset ℕ) (I₀ : ℕ → Set U) (D : ℕ) : Prop where
  mono : Monotone M
  nested : Monotone I₀
  meas : ∀ j, MeasurableSet (I₀ j)
  between : ∀ j < D, ∀ y ∈ P j, Padded W (M y) (Z y) ∧ Padded W (Z y) (M (y+1))
  run : ∀ j < D, ∀ y ∈ P j, ∃ q, ∃ z : Stretch (I₀ j) (I₀ (j+1)) q,
    ∀ᵐ ω ∂law s, ω ∈ S → v ω ≠ 0 →
    Stretches s W (Z y) C i N n d (I₀ j) (I₀ (j+1)) q a a' X z v ω

theorem Sweepable.compare
    (hs : Sweepable s W C i N n d a a' X₀ v S M Z P I₀ D₀)
    (z : Blocks P r D₀ h (2*b)) (hb : 0 < b)
    (t : Tariffs s a a' N n d) (o : Separate W) (mv : Measurable v)
    (w : Subsidy W b d n m R X₀) (g : B₀+log 2 ≤ l*log 2/2)
    (ms : MeasurableSet S)
    (f : ∀ᵐ ω ∂law s, ω ∈ S → v ω ≠ 0 → l ≤ volumeIn (I₀ 0) (M (r 0)) (ω i) ∧
      volumeIn (I₀ D₀) (M (r D₀)) (ω i) < h^D₀*l) :
    expFee B₀ * (∫⁻ ω, S.indicator v ω ∂law s) ≤
      (D₀ * (r D₀ : ℝ≥0∞)) * (N * (expFee 1 * ∫⁻ ω, v ω ∂law s)) := by
  let Y := Σ j : Fin D₀, ↥(P j.val)
  let E (y : Y) := winAt b l i (M y.2.val) (M (y.2.val+1)) (I₀ y.1) (I₀ (y.1.val+1))
  have hY : (Fintype.card Y : ℝ≥0∞) ≤ D₀ * (r D₀ : ℝ≥0∞) := by
    have k : Fintype.card Y ≤ D₀*r D₀ := by
      unfold Y
      rw [Fintype.card_sigma]
      have x (j : Fin D₀) : Fintype.card ↥(P j.val) ≤ r D₀ := by
        rw [Fintype.card_coe]
        exact (Finset.card_le_card (show P j.val ⊆ Finset.range (r D₀) from
          fun y e => Finset.mem_range.mpr (((z.inside _ j.isLt _ e).2).trans_le
            (z.mono j.isLt)))).trans (Finset.card_range _).le
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => x j)
    exact_mod_cast k
  rw [← lintegral_const_mul _ (mv.indicator ms)]
  refine le_trans (cover_cost E (measurable_const.mul (mv.indicator ms))
    (fun _ => winAt_meas _ _ _ _ _ (hs.meas _) (hs.meas _)) ?_ ?_)
    (mul_le_mul_of_nonneg_right hY bot_le)
  · filter_upwards [f] with ω j x
    have u := right_ne_zero_of_mul x
    have y := Set.mem_of_indicator_ne_zero u
    rw [Set.indicator_of_mem y] at u
    obtain ⟨k',g'⟩ := j y u
    obtain ⟨e,z₀,j',j₀,a,b⟩ := z.select
      (f := fun t y => volumeIn (I₀ t) (M y) (ω i))
      (fun _ _ e _ => volumeIn_le _ (Finset.Subset.refl _) (hs.nested e))
      (fun _ _ _ e => volumeIn_le _ (hs.mono e) (Subset.refl _)) (by positivity) k' g'
    exact ⟨⟨⟨e,z₀⟩,⟨j',j₀⟩⟩,a,b⟩
  rintro ⟨⟨j,hj⟩,⟨y,hy⟩⟩
  obtain ⟨q',z',o'⟩ := hs.run j hj y hy
  obtain ⟨k,k'⟩ := hs.between j hj y hy
  exact winAt_cost t o mv (hs.meas j) (hs.meas _) w g k k' ms o'


end Renewal
end Account
end Room
end Trace
end Toth
