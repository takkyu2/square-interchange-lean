module

public import Toth.PairLoss

/-! Sum the pair bound over lattice shells before using Markov. Both time orientations are included. -/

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

namespace Tube

open Planar Grid

namespace Divider

open Course Course.Bars

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {a b x y z : Site} {i j k h : ℕ} {f : ℕ → Site}

open Ear Seal

variable {V : Finset Point → I → Bool} {G : Set Sample} {J : Finset Edge}
  {F R' : Route} {M : ℝ}

open Real Filter Toth.Dyadic
variable {δ r Z α t : ℝ}

theorem step_card (D : Finset Site) (x : Site) (i : ℕ) (g : 0 < i) :
    (D.filter fun y => span x y = i).card ≤ 6*i := by
  let f (y : Site) := (x.1-y.1,decide (x.2 ≤ y.2))
  let L := Finset.Icc (-(i:ℤ)) (i:ℤ) ×ˢ (Finset.univ : Finset Bool)
  apply le_trans (b := L.card)
  · refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro y hy
      have a := (Finset.mem_filter.mp hy).2
      simp only [span] at a
      simp [L,f];omega
    intro a ha b hb e
    have l := (Finset.mem_filter.mp ha).2
    have r := (Finset.mem_filter.mp hb).2
    simp only [span] at l r
    simp [f] at e
    exact Prod.ext (by omega) (by omega)
  simp [L,Int.card_Icc]
  omega

theorem radial {F : Site → ℝ} (h : ∀ y ∈ D, y ≠ x → (span x y:ℝ) * F y ≤ M)
    (t : ∀ y ∈ D, span x y ≤ i) (p : 0 ≤ M) :
    (∑ y ∈ D.erase x, F y) ≤ 6*M*i := by
  have g (y) (hy : y ∈ D.erase x) : span x y ∈ Finset.Icc 1 i := by
    obtain ⟨a,b⟩ := Finset.mem_erase.mp hy
    refine Finset.mem_Icc.mpr ⟨?_,t _ b⟩
    unfold span
    by_contra! l
    exact a (Prod.ext (by omega) (by omega))
  rw [← Finset.sum_fiberwise_of_maps_to g F]
  apply le_trans (b := ∑ _j ∈ Finset.Icc 1 i, 6*M)
  · refine Finset.sum_le_sum fun j r => ?_
    have u := (Finset.mem_Icc.mp r).1
    have w : (0:ℝ) < j := by exact_mod_cast u
    apply le_of_mul_le_mul_left _ w
    rw [Finset.mul_sum]
    let A := (D.erase x).filter fun y => span x y = j
    apply le_trans (b := ∑ _ ∈ A, M)
    · refine Finset.sum_le_sum fun y hy => ?_
      obtain ⟨e,rfl⟩ := Finset.mem_filter.mp hy
      obtain ⟨k,l⟩ := Finset.mem_erase.mp e
      exact h y l k
    rw [Finset.sum_const,nsmul_eq_mul]
    have b : (A.card:ℝ) ≤ 6*j := by exact_mod_cast step_card _ _ j u
    linarith [mul_le_mul_of_nonneg_right b p]
  simp [mul_comm]

def attached (s : ℝ) (D : Finset Site) (x y : Site) :=
  linked s D x y ∪ linked s D y x

def company (s : ℝ) (D : Finset Site) (x : Site) (ω : Sample) :=
  (D.erase x).filter fun y => ω ∈ attached s D x y

def loadAt (s : ℝ) (D : Finset Site) (x : Site) (ω : Sample) :=
  ((company s D x ω).card:ℝ)

theorem mean_load (s : ℝ) (D : Finset Site) (x : Site) :
    Integrable (loadAt s D x) (law s) ∧ (∫ ω, loadAt s D x ω ∂law s) =
      ∑ y ∈ D.erase x, (law s).real (attached s D x y) := by
  let E := attached s D x
  have h (y) : MeasurableSet (E y) := (linked_meas ..).union (linked_meas ..)
  have v (y) : Integrable ((E y).indicator (1 : Sample → ℝ)) (law s) :=
    (integrable_const (1:ℝ)).indicator (h y)
  have q : loadAt s D x = fun ω => ∑ y ∈ D.erase x, (E y).indicator 1 ω := by
    funext ω
    simp only [E,indicator,Pi.one_apply,Finset.sum_boole]
    rfl
  rw [q]
  refine ⟨integrable_finsetSum _ fun _ _ => v _,?_⟩
  rw [integral_finsetSum _ fun _ _ => v _]
  exact Finset.sum_congr rfl fun y _ => integral_indicator_one (h y)

theorem range_bound (a : D ⊆ arena n) (i : x ∈ D) (j : y ∈ D) : span x y ≤ 65536*n := by
  have f := square_iff.mp (area_bound n (a i))
  have g := square_iff.mp (area_bound n (a j))
  unfold span;omega

theorem range_subset (a : D ⊆ arena n) (i : x ∈ D) : (D : Set Site) ⊆ radius n x :=
  fun _ k => range_bound a i k

theorem extend (k : U ⊆ W) : linked s U x y ⊆ linked s W x y := by
  intro ω t
  have w := show Trip s ω U {x,y} (base x) (base y) from t
  exact w.change k

theorem Rates.attached (a : Rates s n M Z⁻¹) (h : 0 < n) (m : 0 ≤ M) (z : 0 < Z)
    (t : 0 < α) (v : α * Z ≤ Fan.vertical s n (262144*n)) (u : D ⊆ arena n)
    (f : x ∈ D) (g : y ∈ D) (l : y ≠ x) :
    span x y * (law s).real (Divider.attached s D x y) ≤ 2 * (cost M α * n / Z) := by
  have e := (measureReal_union_le (μ := law s) (linked s D x y) (linked s D y x)).trans
    (add_le_add (measureReal_mono (extend (range_subset u f)))
      (measureReal_mono (extend (range_subset u g))))
  apply (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)).trans
  rw [mul_add,two_mul]
  apply add_le_add (a.pair h m z t v l.symm (range_bound u f g))
  rw [show span x y = span y x by unfold span;omega]
  exact a.pair h m z t v l (range_bound u g f)


def travelCost (M α : ℝ) := 786432 * cost M α

theorem cost_pos (m : 0 ≤ M) (t : 0 < α) : 0 < travelCost M α := by
  unfold travelCost cost
  positivity

theorem Rates.avg (a : Rates s n M Z⁻¹) (h : 0 < n) (m : 0 ≤ M) (z : 0 < Z)
    (t : 0 < α) (v : α * Z ≤ Fan.vertical s n (262144*n)) (u : D ⊆ arena n) (f : x ∈ D) :
    (∫ ω, loadAt s D x ω ∂law s) ≤ travelCost M α * ((n:ℝ)^2/Z) := by
  rw [(mean_load ..).2]
  refine (radial (fun _ y => a.attached h m z t v u f y) (fun _ => range_bound u f)
    (by unfold cost;positivity)).trans ?_
  rw [travelCost]
  push_cast
  exact le_of_eq (by ring)

def RatesAt (s : ℝ) :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i : ℕ in atTop, Rates s (2^i) M (scale s i)⁻¹

def ShortVisits (s : ℝ) (u w : ℕ) :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop, good s u w i →
    ∀ D ⊆ arena (2^i), ∀ x ∈ D,
      (law s).real {ω | C * (((2:ℕ)^i:ℝ)^2/scale s i) ≤ loadAt s D x ω} ≤ δ

theorem RatesAt.short {u w : ℕ} (t : RatesAt s) (g : Growing s) (v : Fan.Long s u w 262144) :
    ShortVisits s u w := by
  obtain ⟨M,a,p⟩ := t
  obtain ⟨α,h,q⟩ := v
  intro δ d
  have c := cost_pos a h
  refine ⟨travelCost M α / δ,by positivity,?_⟩
  filter_upwards [p,q] with i m r
  intro t D u x f
  let e := ((2:ℕ)^i:ℝ)^2/scale s i
  have l : 0 < e := div_pos (by positivity) (g.scale_pos _)
  apply le_of_mul_le_mul_left _ (mul_pos (div_pos c d) l)
  have k : 0 ≤ᵐ[law s] loadAt s D x := ae_of_all _ fun _ => Nat.cast_nonneg _
  refine (mul_meas_ge_le_integral_of_nonneg k (mean_load ..).1 _).trans
    ((m.avg (by positivity) a (g.scale_pos _) h (r t) u f).trans ?_)
  unfold e
  push_cast
  exact le_of_eq (by field_simp)

end Divider
end Tube
end Account
end Room
end Trace
end Toth
