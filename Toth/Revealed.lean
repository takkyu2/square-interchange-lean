module

public import Toth.WallOrders

/-! What the repair retains on the exterior, on the boundary of the region and on every guard flag. -/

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

theorem crop.small (a : crop L σ s (Garden.region g L.labels S B) S J P g.m ω ξ)
    (d : repair g L.labels (information L σ g s ω) z S B) (r : Garden.Regular g)
    (sub : E ⊆ core (precinct L σ (Garden.region g L.labels S B)))
    (j : need s (eraser L σ S) E P ω = J) (h : 4*(28*k+1)*P ≤ g.b)
    (t : p ∈ Garden.region g L.labels S B) :
    (information L σ g s ξ).count p < 2*g.b := by
  have y := bill_size J (selected L σ p) P
  have b := Finset.card_le_card (show selected L σ p ⊆ walls (room L σ p) from
    fun _ w => selected_wall (region_le t) w)
  have o := y.trans ((Nat.mul_le_mul_right P (b.trans (wall_size ..))).trans h)
  change ticksOn s (selected L σ p) ξ < _
  by_cases w : p ∈ S
  · have l := a.low (Garden.Complete.toCandidate d).sub p w
    have f := r.start
    omega
  have q := (d.weak r (region_le t) w t (by simp [rad])).1
  change ticksOn s (selected L σ p) ω < g.b at q
  have f := (a.raise sub j).load (selected L σ p)
  omega

theorem need_le (a : need s F E P ω = J) : J ⊆ E :=
  a ▸ (show need s F E P ω ⊆ E from Finset.filter_subset ..)

theorem crop.reveals (a : crop L σ s (Garden.region g L.labels S B) S J P g.m ω ξ)
    (d : repair g L.labels (information L σ g s ω) z S B) (r : Garden.Regular g)
    (sub : E ⊆ core (precinct L σ (Garden.region g L.labels S B)))
    (j : need s (eraser L σ S) E P ω = J) (h : 4*(28*k+1)*P ≤ g.b) :
    hidden L σ g s ξ = hidden L σ g s ω \ Garden.region g L.labels S B := by
  refine d.rest r ⟨fun _ t => a.small d r sub j h t,
    fun p t l => l (a.flags _ (Finset.mem_image.mpr ⟨_,t,rfl⟩)),?_⟩
  intro p t v
  have y (i) (e) (l : e ∈ walls (room L σ p)) :=
    a.away region_covers ((need_le j).trans sub) t v (Finset.mem_filter.mp l).1 i
  refine ⟨Finset.sum_congr rfl (fun _ w => congrArg Prod.fst
    (y _ _ (selected_wall t (Finset.mem_product.mp w).2)).symm),not_congr ?_⟩
  exact ⟨fun k i l => gapped_fixed (k i l) (fun _ w => (y i _ w).symm),
    fun k i l => gapped_fixed (k i l) (y i)⟩

theorem crop.border (a : crop L σ s U S J P m ω ξ) (c : cover L S ⊆ U)
    (sub : J ⊆ core (precinct L σ U)) (y : e ∈ walls (precinct L σ U)) (j : i < pieces s) :
    (ξ i e).1 = (ω i e).1 := by
  by_cases w : e ∈ walls D
  · exact a.outer w j
  apply congrArg Prod.fst
  symm
  refine a.fixed _ _ fun h => ?_
  rcases Finset.mem_union.mp h with l|l
  · have v : e ∈ core D := by
      refine (Finset.mem_union.mp ?_).resolve_left w
      rw [parts]
      obtain ⟨x,r,t⟩ := incident_mem.mp (Finset.mem_filter.mp y).1
      exact incident_mem.mpr ⟨_,precinct_sub r,t⟩
    refine Finset.disjoint_left.mp (apart _) y (core_iff.mpr ?_)
    have k (x) (t : x ∈ D) (u : adjacent x e) : x ∈ precinct L σ U := by
      have o : x ∈ room L σ (owner L σ x) := area_mem.mpr ⟨t,rfl⟩
      exact precinct_mem.mpr ⟨t,c (near_eraser (wins L σ t).label
        (incident_mem.mpr ⟨x,o,u⟩) l)⟩
    exact ⟨k _ (core_iff.mp v).1 (.inl rfl),k _ (core_iff.mp v).2 (.inr rfl)⟩
  exact Finset.disjoint_left.mp (apart _) y (sub l)

theorem count_gates (h : ∀ i < pieces s, ∀ e ∈ walls A, (ξ i e).1 = (ω i e).1)
    (C : Set Site) : gates s ξ A C = gates s ω A C := by
  ext p
  rw [mem_gates,mem_gates,port,port]
  refine or_congr Iff.rfl (exists_congr fun i => exists_congr fun t =>
    and_congr_right fun l => ?_)
  by_cases g : door A t.1
  · unfold occurs
    rw [h i l _ (walls_iff.mpr g)]
  simp [g]

structure Revealed (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (U : Finset Site) (E : Finset Edge) (P : ℕ) (ω ξ : Sample) : Prop where
  visible : hidden L σ g s ξ = hidden L σ g s ω \ U
  reserve : ∀ e ∈ E, P ≤ tally s ξ e
  outer : ∀ i < pieces s, ∀ e ∈ walls D, (ξ i e).1 = (ω i e).1
  border : ∀ i < pieces s, ∀ e ∈ walls (precinct L σ U), (ξ i e).1 = (ω i e).1
  books : ∀ p ∈ L.labels, p ∉ U → ∀ C, book s ξ (room L σ p) C = book s ω (room L σ p) C
  fixed : Across (incident (precinct L σ U)) ω ξ

theorem crop.output (a : crop L σ s (Garden.region g L.labels S B) S J P g.m ω ξ)
    (d : repair g L.labels (information L σ g s ω) z S B) (r : Garden.Regular g)
    (sub : E ⊆ core (precinct L σ (Garden.region g L.labels S B)))
    (j : need s (eraser L σ S) E P ω = J) (h : 4*(28*k+1)*P ≤ g.b) :
    Revealed L σ g s (Garden.region g L.labels S B) E P ω ξ := by
  refine ⟨a.reveals d r sub j h,fun _ t => a.ready sub j t,fun _ y _ t => a.outer t y,
    fun _ y _ t => a.border region_covers ((need_le j).trans sub) t y,
    fun _ t w C => (agrees (fun i _ => word_congr (fun _ l =>
      a.away region_covers ((need_le j).trans sub) t w l i)) C).symm,?_⟩
  intro i e t
  refine a.fixed _ _ fun v => t ?_
  rcases Finset.mem_union.mp v with k|k
  · obtain ⟨p,b,c⟩ := eraser_room k
    exact incident_mono (precinct_room (region_covers b)) c
  exact (Finset.mem_filter.mp (sub (need_le j k))).1

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
