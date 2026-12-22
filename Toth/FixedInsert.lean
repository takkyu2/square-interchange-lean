module

public import Toth.RowEdit
public import Mathlib.MeasureTheory.Integral.Layercake

/-! Swap two local arrivals at fixed walls. The input and output may have different nonnegative weights. -/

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

open Cue Shell
variable {x y : Point} {b₀ a : ℝ} {n N : ℕ}


structure Insertion (s : ℝ) (A : Finset Site) (C : Set Site) (x y : Point)
    (d : ℕ) (ω ξ : Sample) : Prop where
  outside : ∀ i e, e ∉ core A → ω i e = ξ i e
  more : ∀ i < pieces s, ∀ e, (ω i e).1 ≤ (ξ i e).1
  few : ∀ i < pieces s, ∀ e, (ξ i e).1 ≤ (ω i e).1 + 6*d
  changed : Changed s A C x y ω ξ

structure AvailableAt (s : ℝ) (A : Finset Site) (C : Set Site) (x y : Point)
    (d n : ℕ) (a : ℝ) (ω : Sample) : Prop where
  short : Short A d
  capacity : (gates s ω A C).card + 1 < A.card
  left : x ∈ gates s ω A C
  right : y ∈ gates s ω A C
  bound : Bound s (core A) n ω
  space : Separated s A ω a

structure RoomCost (s : ℝ) (A : Finset Site) (d n N : ℕ) (a b : ℝ) : Prop where
  pos : 0 < (rate s:ℝ)
  width : 0 < a
  small : a ≤ 1
  nn : 0 ≤ b
  length : (1+(core A).card)*n + 6*d ≤ N
  cost : (N:ℝ)*N ≤ b*((rate s:ℝ)*a)

theorem RoomCost.credit (h : RoomCost s A d n N a b₀)
    (z : Separated s A (replace (core A) ω ζ) a) :
    Credit (windows s A ω) b₀ N := by
  have e : Separated s A ω a := by
    intro i t
    have j := z i t
    have k (e : Edge) (g : e ∈ walls A) : replace (core A) ω ζ i e = ω i e := by
      have w : e ∉ core A := fun u => (Finset.mem_filter.mp u).2 (Finset.mem_filter.mp g).2
      simp [replace,w]
    have y : ticks (walls A) (replace (core A) ω ζ i) = ticks (walls A) (ω i) := by
      ext t
      rw [mem_ticks,mem_ticks]
      exact and_congr_right fun w => by rw [k _ w]
    have r (t : Tick) (l : t ∈ ticks (walls A) (ω i)) :
        Slots.time (replace (core A) ω ζ i) t = Slots.time (ω i) t := by
      rw [Slots.time,Slots.time,k _ (mem_ticks.mp l).1]
    unfold Gapped at j
    rw [y] at j
    exact ⟨fun t w => by rw [← r t w];exact j.1 t w,
      fun t w u v g => by rw [← r t w,← r u v];exact j.2 t w u v g⟩
  intro i j
  have f : (rate s:ℝ)*a ≤ mass s (windows s A ω i j) :=
    mul_le_mul_of_nonneg_left
      ((e i (Finset.mem_range.mp i.property)).width h.width h.small j) h.pos.le
  exact ⟨(mul_pos h.pos h.width).trans_le f,h.cost.trans (mul_le_mul_of_nonneg_left f h.nn)⟩

theorem RoomCost.insert (h : RoomCost s A d n N a b₀)
    (f : Distinct ω) (g : Distinct (replace (core A) ω ζ))
    (z : AvailableAt s A C x y d n a (replace (core A) ω ζ)) :
    ∃ t, Named.Script (windows s A ω) b₀ Finset.univ (summary s A ω ζ) t (6*d) ∧
      ∀ η, Distinct (replace (core A) ω η) → summary s A ω η = t →
        Insertion s A C x y d (replace (core A) ω ζ) (replace (core A) ω η) := by
  have k := same_gates A s ω ζ C
  obtain ⟨t,j,w⟩ := promote (C := C) (p := x) (q := y) f g (h.credit z.space)
    (Shell.small z.bound) h.length z.short (by rw [k];exact z.capacity)
    (by rw [k];exact z.left) (by rw [k];exact z.right)
    (f := dest s (replace (core A) ω ζ) A C) (fun _ _ => rfl)
  refine ⟨t,j,?_⟩
  intro η g' e
  subst t
  refine ⟨fun i e h => by simp [replace,h],?_,?_,?_⟩
  · intro i m e
    by_cases w : e ∈ core A
    · simp only [replace,Finset.mem_coe,w,ite_true]
      exact added j ⟨i,Finset.mem_range.mpr m⟩ ⟨e,w⟩
    simp [replace,w]
  · intro i m e
    by_cases w : e ∈ core A
    · simp only [replace,Finset.mem_coe,w,ite_true]
      exact increment j ⟨i,Finset.mem_range.mpr m⟩ ⟨e,w⟩
    simp [replace,w]
  exact fun p u => w η g' rfl p (by rw [k];exact mem_gates.mpr u)


theorem levels (m : Measurable p) (z : Measurable v) (e : k ≠ ∞)
    (h : ∀ t : ℝ, 0 < t →
      law s {ω | ENNReal.ofReal t ≤ p ω} ≤ k * law s {ω | ENNReal.ofReal t ≤ v ω}) :
    (∫⁻ ω, p ω ∂law s) ≤ k * ∫⁻ ω, v ω ∂law s := by
  rw [lintegral_eq_lintegral_measure_ofReal_le _ m.aemeasurable,
    lintegral_eq_lintegral_measure_ofReal_le _ z.aemeasurable,← lintegral_const_mul' _ _ e]
  exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono h)

theorem RoomCost.local_insert (h : RoomCost s A d n N a b₀) (f : Fair s ω A)
    (mp : Measurable p) (mv : Measurable v)
    (l : ∀ᵐ ζ ∂law s, let ξ := replace (core A) ω ζ
      p ξ ≠ 0 → ∃ C x y, AvailableAt s A C x y d n a ξ ∧
      ∀ η, Insertion s A C x y d ξ η → p ξ ≤ v η) :
    refresh s (core A) p ω ≤ Cue.price s A b₀ d * refresh s (core A) v ω := by
  apply levels (given_meas mp _ ω) (given_meas mv _ ω)
    (by unfold Cue.price Named.value;finiteness)
  intro t ht
  apply Named.compare (divisions s A ω)
  filter_upwards [l,f.2] with ζ a g
  intro u
  obtain ⟨C,x,y,z,o⟩ := a (ne_of_gt ((ENNReal.ofReal_pos.mpr ht).trans_le u))
  obtain ⟨w,b,j⟩ := h.insert f.1 g z
  refine ⟨w,b,?_⟩
  filter_upwards [f.2] with η m
  exact fun r => (show ENNReal.ofReal t ≤ _ from u).trans (o _ (j η m r))

theorem RoomCost.compare (h : RoomCost s A d n N a b₀)
    (mp : Measurable p) (mv : Measurable v)
    (l : ∀ᵐ ω ∂law s, p ω ≠ 0 → ∃ C x y, AvailableAt s A C x y d n a ω ∧
      ∀ η, Insertion s A C x y d ω η → p ω ≤ v η) :
    (∫⁻ ω, p ω ∂law s) ≤ Cue.price s A b₀ d * ∫⁻ ω, v ω ∂law s := by
  rw [← refresh_law mp s (core A),← refresh_law mv s (core A),
    ← lintegral_const_mul _ (refresh_meas mv _ _)]
  have e := Measure.ae_ae_of_ae_prod ((measure_replace s (core A)).quasiMeasurePreserving.ae l)
  refine lintegral_mono_ae ?_
  filter_upwards [e,fair s A] with ω q g
  exact h.local_insert g mp mv q



theorem Rare.remainder {S : Set Sample} (z : Rare s p S (1/2))
    (m : Measurable p) (e : (∫⁻ ω, p ω ∂law s) ≠ ∞) :
    ∃ T : Set Sample, MeasurableSet T ∧
      (∀ᵐ ω ∂law s, T.indicator p ω ≠ 0 → ω ∉ S) ∧
      (∫⁻ ω, p ω ∂law s) ≤ 2 * ∫⁻ ω, T.indicator p ω ∂law s := by
  obtain ⟨_,U,u,h,k⟩ := z
  refine ⟨Uᶜ,u.compl,?_,?_⟩
  · filter_upwards [h] with ω g l
    have y := Set.mem_of_indicator_ne_zero l
    rw [Set.indicator_of_mem y] at l
    exact fun t => y (g l t)
  have i : (∫⁻ ω, U.indicator p ω ∂law s) + (∫⁻ ω, Uᶜ.indicator p ω ∂law s) =
      ∫⁻ ω, p ω ∂law s := by
    rw [← lintegral_add_left (m.indicator u)]
    exact lintegral_congr fun ω => by by_cases b : ω ∈ U <;> simp [b]
  have y : (2:ℝ≥0∞) * (∫⁻ ω, U.indicator p ω ∂law s) ≤ ∫⁻ ω, p ω ∂law s := by
    refine (mul_le_mul_of_nonneg_left k bot_le).trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  apply (ENNReal.add_le_add_iff_right e).mp
  calc
    _ = 2*((∫⁻ ω, U.indicator p ω ∂law s) + ∫⁻ ω, Uᶜ.indicator p ω ∂law s) := by
      rw [i,two_mul]
    _ ≤ _ := by rw [mul_add,add_comm];exact add_le_add_right y _

theorem RoomCost.likely {S : Set Sample}
    (h : RoomCost s A d n N a b₀) (mp : Measurable p) (mv : Measurable v)
    (e : (∫⁻ ω, p ω ∂law s) ≠ ∞) (z : Rare s p S (1/2))
    (l : ∀ᵐ ω ∂law s, ω ∉ S → p ω ≠ 0 → ∃ C x y, AvailableAt s A C x y d n a ω ∧
      ∀ η, Insertion s A C x y d ω η → p ω ≤ v η) :
    (∫⁻ ω, p ω ∂law s) ≤ 2 * Cue.price s A b₀ d * ∫⁻ ω, v ω ∂law s := by
  obtain ⟨T,m,y,k⟩ := z.remainder mp e
  rw [mul_assoc]
  refine k.trans (mul_le_mul_of_nonneg_left (h.compare (mp.indicator m) mv ?_) bot_le)
  filter_upwards [l,y] with ω g i t
  have u := i t
  have w := Set.mem_of_indicator_ne_zero t
  rw [Set.indicator_of_mem w] at t ⊢
  exact g u t


end Renewal
end Account
end Room
end Trace
end Toth
