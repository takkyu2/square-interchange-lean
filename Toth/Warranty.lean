module

public import Toth.WallTail
public import Toth.Guarantee
public import Toth.Indoor

/-! Quantitative comparison with an outer mask and multiple disjoint perimeter choices. -/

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

namespace Shell

open Filter Real

variable {A M D : Finset Site} {F : Finset Edge} {ω ξ ζ : Sample} {i m n h d : ℕ}
  {s a b : ℝ} {C : Set Site} {L : Finset (Finset Site)}
variable {I : Type*} {c : Site → I} {keep : Point → Bool} {P : ℕ → Finset Site → Finset (Finset Site)}
  {w : ℕ → ℕ} {K : ℝ≥0∞} {j : ℕ} {Q : Finset (Finset Site)}

def losses (s : ℝ) (D : Finset Site) (C : Set Site) (Q : Finset (Finset Site))
    (m n : ℕ) (v : ℝ) :=
  (pieces s:ℝ) * (incident D).card * exp (extra s 1 - m) +
    (∑ A ∈ Q, capLoss s C A v) + 3*(Q.card:ℝ)*(1/2)^n

theorem excluded (ha : 0 ≤ a) (u : Plentiful s Q P w m d a n) (C : Set Site)
    (D : Finset Site) {v : ℝ} (hv : 0 ≤ v) :
    (law s).real (sets s C D Q P w m d a 0)ᶜ ≤ losses s D C Q m n v :=
  (first_good ha u C D).trans (add_le_add (add_le_add (bound_loss ..)
    (Finset.sum_le_sum fun _ _ => cap_loss s _ C hv)) le_rfl)

variable {X Y : Site} {B δ v : ℝ} {N l r y z t o q : ℕ} {back : Log → Finset Point}

theorem protect {c : Site → ℕ} (hx : X ∈ D) (hy : Y ∈ D) (ne : X ≠ Y)
    (u : Plentiful s Q P w m d a n) (scope : Scope D c keep Q)
    (k : Towers s D Q P w m d a b K)
    (hn : 0 < l) (hk : 1 ≤ K)
    (fee : ((l+N+l:ℕ):ℝ≥0∞) * (K^3 / (l:ℝ≥0∞)) ≤ ENNReal.ofReal B)
    (hv : 0 ≤ v) {E : Set Sample} (me : MeasurableSet E)
    (pe : (law s).real E + losses s D {X,Y} Q m n v ≤ δ)
    (supply : ∀ ω ∉ E, Both s ω D X Y →
      Supply s D c keep X Y back l N (data s D {X,Y} c ω)) :
    Guarantee s D c keep X Y back l N K B δ := by
  let H := sets s {X,Y} D Q P w m d a 0
  have mh : MeasurableSet H := sets_meas ..
  refine ⟨hn,hk,⟨hx,hy⟩,ne,fee,_,(E ∪ Hᶜ)ᶜ,k.prepared scope _,?_,(me.union mh.compl).compl,
    ?_,fun ω e => supply ω (fun y => e (.inl y))⟩
  · exact fun ω e => by_contra fun l => e (.inr l)
  have g := ENNReal.ofReal_le_ofReal (((measureReal_union_le E Hᶜ).trans
    (add_le_add le_rfl (excluded k.gap.le u _ _ hv))).trans pe)
  rw [ofReal_measureReal] at g
  rw [add_comm]
  exact le_trans (by rw [measure_add_measure_compl (me.union mh.compl),measure_univ])
    (add_le_add g le_rfl)

open Grid

theorem price_of_coils {c : Site → ℕ} (Xr : X ∈ square r) (Yr : Y ∈ square r)
    (hx : X ∈ D) (hy : Y ∈ D) (ne : X ≠ Y)
    (u : Plentiful s Q P w m d a n) (scope : Scope D c keep Q)
    (k : Towers s D Q P w m d a b K)
    (hn : 0 < l) (hk : 1 ≤ K)
    (fee : ((l+(N+1)+l:ℕ):ℝ≥0∞) * (K^3 / (l:ℝ≥0∞)) ≤ ENNReal.ofReal B)
    (hv : 0 ≤ v) (pe : expense l N + losses s D {X,Y} Q m n v ≤ δ)
    (ha : 0 < q) (sub : D ⊆ square (h*q))
    (lo : (4*l:ℝ) ≤ ∫ ω, abundance s D {X,Y} r y z t ω ∂law s)
    (hi : 4 * (Grid.factor h * conductance s q) ≤ N)
    (grid : Indoor D c keep r y z t o q) :
    Guarantee s D c keep X Y (detect D {X,Y} c z) l (N+1) K B δ := by
  obtain ⟨E,me,e,r⟩ := simultaneous_inside (I := ℕ) s Xr Yr hx hy ne ha sub lo hi
  exact protect hx hy ne u scope k hn hk fee hv me ((add_le_add e le_rfl).trans pe)
    (fun ω t b => r ω t b _ _ _ grid)

end Shell
end Account
end Room
end Trace
end Toth
