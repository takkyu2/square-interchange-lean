module

public import Toth.ExteriorOrbits

/-! Counting exterior sites by complete first-return itineraries. -/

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

def Lap (v : Site) (F : Point → Point → Prop) (a : Site) (P : List Point) :=
  Corridor.Trip F (checkpoints v {a}) (stamp v a) (stamp v a) P

theorem Models.lap (t : Models v W x y f F) (u : a ∈ ports W x y)
    (h : 0 < minimalPeriod f a) : ∃ P, Lap v F a P := by
  obtain ⟨n,e⟩ : ∃ n, minimalPeriod f a = n+1 := ⟨minimalPeriod f a-1,by omega⟩
  exact t.lift (Set.singleton_subset_iff.mpr u) rfl
    (iterator.mpr ⟨n,(period_iff.mp e).2,rfl,(period_iff.mp e).1⟩)

theorem Models.period (t : Models v W x y f F) (u : a ∈ ports W x y)
    (h : Lap v F a P) : 0 < minimalPeriod f a := by
  obtain ⟨i,r,_⟩ := iterator.mp ((t.hit _ (Set.singleton_subset_iff.mpr u) _ rfl _).mp
    (Corridor.Trip.follow h))
  exact (show IsPeriodicPt f (i+1) a from r).minimalPeriod_pos (by omega)

theorem Models.member (t : Models v W x y f F) (u : a ∈ ports W x y)
    (h : Lap v F a P) (e : b ∈ ports W x y) :
    stamp v b ∈ P ↔ b ∈ loop f a := by
  rw [t.mem (Set.singleton_subset_iff.mpr u) rfl h e]
  constructor
  · rintro (rfl|⟨_,c⟩)
    · exact mem_self (t.period u h)
    obtain ⟨i,g,_⟩ := iterator.mp c
    exact (mem_loop ..).mpr ⟨t.period u h,_,g⟩
  intro k
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp k
  cases i with
  | zero => exact .inl rfl
  | succ i =>
    have inj := iterate_injOn_Iio_minimalPeriod (f := f) (x := a)
    have d := Finset.mem_range.mp hi
    have r : f^[i+1] a ≠ a := by
      intro m
      have := inj (x₁ := i+1) (x₂ := 0) d (show 0 < minimalPeriod f a by omega) m
      omega
    refine .inr ⟨r,iterator.mpr ⟨i,rfl,Set.mem_insert ..,?_⟩⟩
    intro j hj k
    have n : j+1 < minimalPeriod f a := by omega
    rcases Set.mem_insert_iff.mp k with l|l
    · have := inj n d l
      omega
    have := inj (x₁ := j+1) (x₂ := 0) n (show 0 < minimalPeriod f a by omega) l
    omega

theorem Models.distinct (t : Models v W x y f F) (u : a ∈ ports W x y) (e : b ∈ ports W x y)
    (h : Lap v F a P) (k : Lap v F b Q) (j : loop f a ≠ loop f b) :
    P.Disjoint Q := by
  apply Corridor.separate t.single (Corridor.Trip.route h) (Corridor.Trip.route k)
  · exact fun w => j (congrArg (loop f) (stamp_injective v w))
  · exact fun w => j (root_eq ((t.member e k u).mp w))
  exact fun w => j (root_eq ((t.member u h e).mp w)).symm

def observe (v : Site) (W I : Finset Site) (z : Point) :=
  ∃ a ∈ I, a ∉ W ∧ stamp v a = z

theorem observe_exterior (u : observe v (slide v D) I z) : z.1 ∉ D := by
  obtain ⟨a,_,t,rfl⟩ := u
  exact mt slide_mem.mpr t

theorem score_eq_card (d : P.Nodup) (J : Finset Site)
    (k : ∀ a ∈ I, a ∉ W → (stamp v a ∈ P ↔ a ∈ J)) :
    Corridor.score (observe v W I) P = ((J ∩ I) \ W).card := by
  have e : (P.filter (fun z => decide (observe v W I z))).toFinset =
      ((J ∩ I) \ W).image (stamp v) := by
    ext z
    rw [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,Finset.mem_image]
    constructor
    · rintro ⟨a,b,u,t,rfl⟩
      exact ⟨_,Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨(k _ u t).mp a,u⟩,t⟩,rfl⟩
    rintro ⟨a,u,rfl⟩
    obtain ⟨b,c⟩ := Finset.mem_sdiff.mp u
    obtain ⟨w,t⟩ := Finset.mem_inter.mp b
    exact ⟨(k _ t c).mpr w,_,t,c,rfl⟩
  rw [Corridor.score,← List.toFinset_card_of_nodup (d.filter _),e,
    Finset.card_image_of_injective _ (stamp_injective v)]

theorem Models.score (t : Models v W x y f F) (u : a ∈ ports W x y) (h : Lap v F a P)
    (I : Finset Site) :
    Corridor.score (observe v W I) P = ((loop f a ∩ I) \ W).card :=
  score_eq_card (Corridor.Trip.nodup h) _ (fun _ _ m => t.member u h (.inl m))

theorem later_card (t : Models v W x y f F) (t' : Models v W x y g G)
    (u : a ∈ ports W x y) (h : Lap v F a P) (h' : Lap v G a Q) (e : Q.Sublist P) :
    minimalPeriod g a ≤ minimalPeriod f a + W.card := by
  have k : loop g a ⊆ loop f a ∪ W := by
    intro z hz
    by_cases w : z ∈ W
    · exact Finset.mem_union_right _ w
    exact Finset.mem_union_left _ ((t.member u h (.inl w)).mp (e.subset
      ((t'.member u h' (.inl w)).mpr hz)))
  simpa using (Finset.card_le_card k).trans (Finset.card_union_le ..)

end Cover
end Bands
end Marks
end Toth
