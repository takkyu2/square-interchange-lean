module

public import Toth.WalkSets

/-! A large square carries a funded small centre. Hence a repair can be recorded by a coarse tour of just the small centres. -/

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
namespace Garden

open Budgeting Layout

variable {V I B H G A F Z U : Finset Site} {x y z p q : Site}
  {r w d l k K i n b : ℕ} {ρ : Site → ℕ} {T : Site → Finset Site}

variable {g : Gauge} {f : Signal} {S : Finset Site}

theorem Joined.at_any (a : Joined V T I B z) (u : x ∈ body V T I B) :
    Joined V T I B x := by
  refine ⟨u,fun P t k => a.spread P ?_ k⟩
  by_contra v
  refine a.spread (fun y => ¬P y) v ⟨?_,?_⟩ x u t
  · exact fun i l y p n w q r => n (k.small _ l _ q r _ p)
  exact fun i l y p n w q r => n (k.big _ l _ q r _ p)

theorem repair.cells (a : repair g V f z I B) (r : Regular g) : B ⊆ I.image (tile g.w) := by
  intro x t
  let F := r.funds V f
  have j := (Complete.toCandidate a).chosen t
  have q := F.credit _ j
  have p := r.start.trans_le r.height₀
  have h : (sourceAt V g.w (danger g f) x).Nonempty := by
    by_contra! e
    rw [mass,e,Finset.sum_empty] at q
    exact (Nat.mul_pos p r.positive).not_ge q
  obtain ⟨y,u⟩ := h
  exact Finset.mem_image.mpr ⟨_,Complete.contains a F t u,(src.mp u).2.1⟩

def reach (w : ℕ) := 4*w+16

theorem close_disk (a : x ∈ disk V p d) (b : y ∈ disk V p d) : rad x y ≤ 2*d := by
  have t := (disk_iff.mp a).2
  rw [rad,separation_comm] at t
  rw [two_mul]
  exact (separation_triangle _ p _).trans (Nat.add_le_add t (disk_iff.mp b).2)

theorem repair.near (a : repair g V f z I B) (r : Regular g) (u : x ∈ region g V I B) :
    ∃ y ∈ I, rad x y ≤ reach g.w := by
  rcases Finset.mem_union.mp u with t|t
  · obtain ⟨y,h,_,v⟩ := grow_iff.mp t
    rw [rad,separation_comm] at v
    exact ⟨_,h,v.trans (by unfold reach;omega)⟩
  obtain ⟨p,t,v⟩ := Finset.mem_biUnion.mp t
  obtain ⟨y,h,rfl⟩ := Finset.mem_image.mp (a.cells r t)
  have i := (Complete.toCandidate a).sub h
  have e := within_tile r.W (y := y) (by simp [rad]) i
  exact ⟨_,h,(close_disk v e).trans (by unfold reach;omega)⟩

theorem repair.extend (a : repair g V f z I B) (r : Regular g) :
    Extendible V I (3*reach g.w) := by
  intro A j h m
  obtain ⟨x,v⟩ := h
  obtain ⟨y,i⟩ := m
  obtain ⟨l,b⟩ := Finset.mem_sdiff.mp i
  let P := fun x => ∃ y ∈ A, rad x y ≤ reach g.w
  have sub := (Complete.toCandidate a).sub
  have c := (Complete.toCandidate a).connected.at_any (Complete.core a (j v))
  by_contra H
  have close (x y) (o : P x) (t : rad x y ≤ reach g.w) (k : y ∈ region g V I B) : P y := by
    obtain ⟨p,d,e⟩ := o
    obtain ⟨q,u,w⟩ := a.near r k
    by_cases f : q ∈ A
    · exact ⟨_,f,w⟩
    refine (H ⟨_,d,_,Finset.mem_sdiff.mpr ⟨u,f⟩,disk_iff.mpr ⟨sub u,?_⟩⟩).elim
    rw [rad,separation_comm] at e
    exact (separation_triangle _ x _).trans ((Nat.add_le_add e
      ((separation_triangle _ y _).trans (Nat.add_le_add t w))).trans (by omega))
  have t : P y := by
    refine c.spread P ⟨_,v,by simp [rad]⟩ ⟨?_,?_⟩ _ (Complete.core a l)
    · exact fun _ m _ t o _ u => close _ _ o ((close_disk t u).trans (by unfold reach;omega))
        (body_left m u)
    exact fun _ m _ t o _ u => close _ _ o ((close_disk t u).trans (by unfold reach;omega))
      (body_right m u)
  obtain ⟨p,u,o⟩ := t
  rw [rad,separation_comm] at o
  exact H ⟨_,u,_,i,disk_iff.mpr ⟨sub l,o.trans (by omega)⟩⟩

end Garden
end Renewal
end Account
end Room
end Trace
end Toth
