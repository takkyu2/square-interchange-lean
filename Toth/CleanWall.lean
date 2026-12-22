module

public import Toth.JointPayment

/-! Free wall slots in the region. The exterior count cap is only needed on its actual boundary rooms. -/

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

def precinct (L : Lattice k D) (σ : Site → Fin (k+1)) (U : Finset Site) :=
  D.filter fun x => owner L σ x ∈ U

theorem precinct_mem : x ∈ precinct L σ U ↔ x ∈ D ∧ owner L σ x ∈ U := Finset.mem_filter

theorem precinct_sub : precinct L σ U ⊆ D := Finset.filter_subset ..

theorem precinct_room (t : p ∈ U) : room L σ p ⊆ precinct L σ U := by
  intro x v
  obtain ⟨l,y⟩ := area_mem.mp v
  exact precinct_mem.mpr ⟨l,y.symm ▸ t⟩

theorem precinct_misses (t : p ∉ U) : Disjoint (room L σ p) (precinct L σ U) :=
  Finset.disjoint_left.mpr fun _ v i => t ((area_mem.mp v).2 ▸ (precinct_mem.mp i).2)

theorem region_le : Garden.region g V S B ⊆ V :=
  body_le fun _ _ _ y => (disk_iff.mp y).1

theorem region_covers : cover L S ⊆ Garden.region g L.labels S B :=
  fun _ v => Finset.mem_union_left _ (grow_in (Finset.Subset.refl _) (by decide) v)

theorem walls_below (t : A ⊆ D) (j : e ∈ incident A) (y : e ∈ walls D) : e ∈ walls A := by
  rw [← parts] at j
  refine (Finset.mem_union.mp j).resolve_right fun v => ?_
  obtain ⟨a,b⟩ := core_iff.mp v
  exact Finset.disjoint_left.mp (apart D) y (core_iff.mpr ⟨t a,t b⟩)

theorem inside_link (t : e ∈ core (precinct L σ U)) : e ∉ walls D :=
  fun y => Finset.disjoint_left.mp (apart D) y
    (core_iff.mpr ⟨precinct_sub (core_iff.mp t).1,precinct_sub (core_iff.mp t).2⟩)

theorem eraser_room (y : e ∈ eraser L σ S) : ∃ p ∈ cover L S, e ∈ incident (room L σ p) := by
  obtain ⟨q,a,b⟩ := Finset.mem_biUnion.mp y
  obtain ⟨p,u,t,v⟩ := about_patch b
  exact ⟨_,grow_iff.mpr ⟨_,a,u,t.trans (by decide)⟩,v⟩

def cappedAt (s : ℝ) (L : Lattice k D) (σ : Site → Fin (k+1)) (U : Finset Site)
    (N : ℕ) (ω : Sample) := ∀ p ∈ U, Quiet s D (room L σ p) N ω

theorem cappedAt.count (v : cappedAt s L σ U N ω) (y : p ∈ U)
    (u : i < pieces s) (t : e ∈ walls (room L σ p)) (w : e ∈ walls D) :
    (ω i e).1 < N :=
  v p y (i,e) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr u,Finset.mem_inter.mpr ⟨t,w⟩⟩)

theorem unused (b : p ∈ L.labels) (t : e ∈ incident (room L σ p))
    (w : e ∉ eraser L σ S) : p ∉ S :=
  fun y => w (patch_sub y (patch_self b t))

theorem clear_space (q : Normal s k k g.h g.m) (r : Garden.Regular g)
    (b : N ≤ g.m) (j : eraser L σ S ⊆ F)
    (d : repair g L.labels (information L σ g s ω) z S B)
    (v : cappedAt s L σ (Garden.region g L.labels S B) N ω) :
    Space s ((Garden.region g L.labels S B).image (room L σ)) F g.m ω := by
  refine ⟨Set.Pairwise.mono ?_ (separate L σ injective_id),?_,?_,?_⟩
  · intro A t
    obtain ⟨p,l,rfl⟩ := Finset.mem_image.mp t
    exact (label_used injective_id).mpr ⟨_,region_le l,rfl⟩
  · intro A t
    obtain ⟨p,l,rfl⟩ := Finset.mem_image.mp t
    exact (dims q.base q.size (region_le l)).sides
  · intro A t i h e x
    obtain ⟨p,l,rfl⟩ := Finset.mem_image.mp t
    obtain ⟨u,y⟩ := Finset.mem_sdiff.mp x
    by_cases a : e ∈ walls D
    · exact (v.count l h u a).le.trans b
    obtain ⟨p',w,k⟩ := on_seam (region_le l) u a
    obtain ⟨l',w⟩ := disk_iff.mp w
    have n := unused l' (Finset.mem_filter.mp (selected_wall l' k)).1 (fun e => y (j e))
    rw [rad,separation_comm] at w
    have o := (d.weak r l' n l (w.trans (by decide))).1
    have f : g.b ≤ g.m := by have := r.height;have := r.order;omega
    exact (part_le h).trans ((tally_le k).trans (o.le.trans f))
  intro A t i h
  obtain ⟨p,l,rfl⟩ := Finset.mem_image.mp t
  by_cases w : p ∈ S
  · have e : walls (room L σ p) \ F = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr
      fun _ t => j (patch_sub w (patch_self (region_le l) (Finset.mem_filter.mp t).1))
    simp [e,Gapped,mem_ticks]
  have y := (d.weak r (region_le l) w l (by simp [rad])).2
  have a : Separated s (room L σ p) ω (extreme g.m) := not_not.mp y
  exact gapped_restrict (a _ h) Finset.sdiff_subset

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
