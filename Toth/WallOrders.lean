module

public import Toth.CleanWall

/-! Preserve all outer boundary names, clear the designated neighbourhoods and create a reserve of interior marks. -/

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
namespace Layout

open Budgeting Billing

variable {k i j l m r : ℕ} {s : ℝ} {u v w a b : ℤ} {D A B : Finset Site}
  {x y z p q : Site} {C : Set Site} {ω ξ : Sample}

variable {L : Lattice k D} {σ τ : Site → Fin (k+1)}

open Real
variable {e : Edge} {a₀ a₁ : Fin (k+1)}

variable {h : ℕ} {t : ℝ} {F J : Finset Edge}
open Pace

variable {W H Y G Z : Group} {X : Set Sample} {d : ℕ} {a' : ℝ} {I : Type*} {f : Site → I}


variable {g : Garden.Gauge} {U V I₀ B₀ : Finset Site} {R N : ℕ}

open Garden


variable {S T : Finset Site} {P n : ℕ} {E : Finset Edge}

open Staging

def need (s : ℝ) (F E : Finset Edge) (P : ℕ) (ω : Sample) :=
  E.filter fun e => e ∈ F ∨ tally s ω e < P

def orders (D : Finset Site) (J : Finset Edge) (P : ℕ) (ω : Sample) (i : ℕ) (e : Edge) :=
  if e ∈ walls D then (ω i e).1 else if e ∈ J ∧ i = 0 then P else 0

def crop (L : Lattice k D) (σ : Site → Fin (k+1)) (s : ℝ)
    (U S : Finset Site) (J : Finset Edge) (P m : ℕ) (ω ξ : Sample) :=
  Redrawn s (U.image (room L σ)) (eraser L σ S ∪ J) m (orders D J P ω) ω ξ

theorem order_limit (sub : J ⊆ core (precinct L σ U)) (c : cover L S ⊆ U)
    (a : cappedAt s L σ U N ω) (b : P ≤ N) (v : i < pieces s)
    (y : e ∈ eraser L σ S ∪ J) : orders D J P ω i e ≤ N := by
  unfold orders
  split
  next u =>
    have h := (Finset.mem_union.mp y).resolve_right (fun w => inside_link (sub w) u)
    obtain ⟨p,t,l⟩ := eraser_room h
    exact (a.count (c t) v (walls_below (fun _ h => (area_mem.mp h).1) l u) u).le
  split <;> omega

theorem crop.outer (a : crop L σ s U S J P m ω ξ) (w : e ∈ walls D) (j : i < pieces s) :
    (ξ i e).1 = (ω i e).1 := by
  by_cases l : e ∈ eraser L σ S ∪ J
  · rw [a.counts _ j _ l,orders,ite_eq_left w]
  rw [a.fixed _ _ l]

theorem crop.away (a : crop L σ s U S J P m ω ξ) (c : cover L S ⊆ U)
    (sub : J ⊆ core (precinct L σ U)) (t : p ∈ L.labels) (v : p ∉ U)
    (y : e ∈ incident (room L σ p)) (i : ℕ) : ω i e = ξ i e := by
  refine a.fixed _ _ (fun l => ?_)
  rcases Finset.mem_union.mp l with d|d
  · exact v (c (near_eraser t y d))
  exact Finset.disjoint_left.mp (Renewal.misses (precinct_misses (L := L) (σ := σ) v)) y (sub d)

theorem crop.stable (a : crop L σ s U S J P m ω ξ) (w : e ∉ eraser L σ S ∪ J) :
    tally s ω e = tally s ξ e := by
  exact Finset.sum_congr rfl fun i _ => congrArg Prod.fst (a.fixed i _ w)

theorem crop.total (a : crop L σ s U S J P m ω ξ) (w : e ∈ eraser L σ S ∪ J)
    (k : e ∉ walls D) : tally s ξ e = if e ∈ J then P else 0 := by
  unfold tally
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (show 0 < pieces s from Nat.succ_pos _))]
  · rw [a.counts 0 (Nat.succ_pos _) e w]
    simp [orders,k]
  intro i y l
  rw [a.counts _ (Finset.mem_range.mp y) _ w]
  simp [orders,k,l]

theorem crop.ready (a : crop L σ s U S J P m ω ξ) (sub : E ⊆ core (precinct L σ U))
    (j : need s (eraser L σ S) E P ω = J) (t : e ∈ E) : P ≤ tally s ξ e := by
  by_cases y : e ∈ J
  · rw [a.total (Finset.mem_union_right _ y) (inside_link (sub t)),ite_eq_left y]
  have u : ¬ (e ∈ eraser L σ S ∨ tally s ω e < P) := fun l =>
    y (j ▸ (show e ∈ need s (eraser L σ S) E P ω from Finset.mem_filter.mpr ⟨t,l⟩))
  rw [← a.stable (fun k => (Finset.mem_union.mp k).elim (fun l => u (.inl l)) y)]
  exact le_of_not_gt (fun k => u (.inr k))

theorem crop.raise (a : crop L σ s U S J P m ω ξ) (sub : E ⊆ core (precinct L σ U))
    (j : need s (eraser L σ S) E P ω = J) :
    Raise s (eraser L σ S) J P ω ξ := by
  constructor
  · intro e v
    by_cases y : e ∈ J
    · rw [← j] at y
      obtain ⟨t,l⟩ := Finset.mem_filter.mp y
      exact (l.resolve_left v).le.trans (a.ready sub j t)
    exact (a.stable (fun k => (Finset.mem_union.mp k).elim v y)).le
  intro e
  by_cases y : e ∈ eraser L σ S ∪ J
  · by_cases w : e ∈ walls D
    · have eq : tally s ξ e = tally s ω e :=
        Finset.sum_congr rfl fun _ t => a.outer w (Finset.mem_range.mp t)
      rw [eq]
      exact Nat.le_add_right _ _
    rw [a.total y w]
    exact Nat.le_add_left _ _
  rw [a.stable y]
  exact Nat.le_add_right _ _

theorem crop.low (a : crop L σ s U S J P m ω ξ) (b : S ⊆ L.labels) :
    KeepSmall L σ s S J P ξ := by
  intro p l
  rw [tally_sum,bill_add]
  exact le_of_eq (Finset.sum_congr rfl fun e t => a.total
    (Finset.mem_union_left _ (patch_sub l (patch_seam (b l) (σ p) t)))
    (fun y => Finset.disjoint_left.mp (apart _) y (seam_mem.mp t).1))

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
