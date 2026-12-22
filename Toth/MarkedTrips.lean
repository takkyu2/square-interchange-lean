module

public import Toth.RankLevels

/-! Read the interior of a marked arc in a boundary itinerary and separate it from the unmarked lap. -/

@[expose] public section
noncomputable section

open Classical Function Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace Toth
namespace Marks
namespace Bands
namespace Cover

open Cycles Trace Trace.Room Excursion Transit
open Trace.Room.Account Trace.Room.Account.Tube.Passage

variable {s : ℝ} {ω ξ : Sample} {D W I J : Finset Site} {A B U V : Set Site}
  {p q z : Point} {x y v a b u w : Site} {m i n j k r h d l N H : ℕ}
  {P Q R : List Point} {f g σ : Site → Site} {φ : Point → Point}
  {F G : Point → Point → Prop} {Y : ℕ → Set Sample} {η : Mask} {α β δ : ℝ}

variable {T : Finset Loop} {C : Loop} {b₀ b₁ stop : ℕ}

def markedBy (η : Mask) := {z | η z = true}

def Arm (v : Site) (F : Point → Point → Prop) (η : Mask) (a b : Site) (P : List Point) :=
  Corridor.Trip F (checkpoints v (markedBy η)) (stamp v a) (stamp v b) P

theorem marked_ports (u : η ∈ dark W) (x y : Site) : markedBy η ⊆ ports W x y :=
  fun z e => .inl fun t => Bool.false_ne_true ((u z t).symm.trans e)

theorem Models.arm (t : Models v W x y f F) (u : η ∈ dark W) (k : Arc f η a n) :
    ∃ P, Arm v F η a (f^[n+1] a) P :=
  t.lift (marked_ports u x y) k.1.1
    (iterator.mpr ⟨n,rfl,k.2,fun j hj => Bool.eq_false_iff.mp (k.1.2 j hj)⟩)

theorem Models.completed (t : Models v W x y f F) (u : η ∈ dark W)
    (a₀ : η a = true) (h : Arm v F η a b P) : ∃ n, Arc f η a n := by
  obtain ⟨n,e,w,l⟩ := iterator.mp ((t.hit _ (marked_ports u x y) a a₀ b).mp
    (Corridor.Trip.follow h))
  exact ⟨n,⟨a₀,fun _ i => Bool.eq_false_iff.mpr (l _ i)⟩,e.symm ▸ w⟩

theorem mid_dark (m : Arc f η a n) (h : w ∈ Marks.middle f a n) : η w = false := by
  obtain ⟨i,j,rfl⟩ := mem_middle.mp h
  exact m.1.2 i j

theorem mid_ne (m : Arc f η a n) (h : w ∈ Marks.middle f a n) : w ≠ a :=
  fun e => Bool.false_ne_true ((mid_dark m h).symm.trans (e.symm ▸ m.1.1))

theorem Models.arm_mem (t : Models v W x y f F) (u : η ∈ dark W) (k : Arc f η a n)
    (h : Arm v F η a b P) (e : w ∈ ports W x y) (ne : w ≠ a) :
    stamp v w ∈ P → w ∈ Marks.middle f a n := by
  intro g
  obtain ⟨q,d⟩ := ((t.mem (marked_ports u x y) k.1.1 h e).mp g).resolve_left ne
  obtain ⟨i,r,_,l⟩ := iterator.mp d
  refine mem_middle.mpr ⟨i,?_,r⟩
  rcases lt_trichotomy i n with t|rfl|t
  · exact t
  · exact (q (r ▸ k.2)).elim
  exact (l _ t (Set.mem_insert_of_mem _ k.2)).elim

theorem Models.in_arm (t : Models v W x y f F) (u : η ∈ dark W) (k : Arc f η a n)
    (h : Arm v F η a b P) (e : w ∈ ports W x y) (inj : Injective f)
    (m : w ∈ Marks.middle f a n) : stamp v w ∈ P := by
  apply (t.mem (marked_ports u x y) k.1.1 h e).mpr
  obtain ⟨i,hi,rfl⟩ := mem_middle.mp m
  refine .inr ⟨Bool.eq_false_iff.mp (k.1.2 _ hi),
    iterator.mpr ⟨i,rfl,Set.mem_insert ..,fun j hj k₀ => ?_⟩⟩
  rcases Set.mem_insert_iff.mp k₀ with g|g
  · have u := long_distinct inj k.1.long
      (x₁ := j+1) (x₂ := i+1) (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) g
    omega
  exact Bool.eq_false_iff.mp (k.1.2 j (by omega)) g

theorem Models.arm_score (t : Models v W x y f F) (u : η ∈ dark W) (k : Arc f η a n)
    (h : Arm v F η a b P) (inj : Injective f) (I : Finset Site) :
    Corridor.score (observe v W (I.erase a)) P = ((Marks.middle f a n ∩ I.erase a) \ W).card :=
  score_eq_card (Corridor.Trip.nodup h) _ (fun _ i m =>
    ⟨t.arm_mem u k h (.inl m) (Finset.mem_erase.mp i).1,t.in_arm u k h (.inl m) inj⟩)

theorem Models.disjoint_arm (t : Models v W x y f F) (u : η ∈ dark W) (k : Arc f η a n)
    (h : Arm v F η a (f^[n+1] a) P) (g : Lap v F y Q)
    (d : ∀ z ∈ loop f y, η z = false) : P.Disjoint Q := by
  have yp : y ∈ ports W x y := .inr (.inr rfl)
  have y₀ := t.period yp g
  have w : f^[n+1] a ∉ loop f y := fun m => Bool.false_ne_true ((d _ m).symm.trans k.2)
  apply Corridor.separate t.single (Corridor.Trip.route h) (Corridor.Trip.route g)
  · exact fun e => w ((stamp_injective v e).symm ▸ mem_self y₀)
  · exact fun e => w ((t.member yp g (marked_ports u x y k.2)).mp e)
  intro e
  have ny : y ≠ a := fun l => Bool.false_ne_true ((d _ (mem_self y₀)).symm.trans (l.symm ▸ k.1.1))
  obtain ⟨j,r,e⟩ := mem_middle.mp (t.arm_mem u k h yp ny e)
  exact w ((mem_loop ..).mpr ⟨y₀,n-j,by rw [← e,← iterate_add_apply,
    show n-j+(j+1) = n+1 by omega]⟩)

end Cover
end Bands
end Marks
end Toth
