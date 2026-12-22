module

public import Toth.Blocks

/-! Count only redraws on the outer fringe touched by a moving tick. Including interior ticks in the count also contributes to the Jacobian. -/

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


def footprint (G : Group) := G.biUnion incident

theorem footprint_mono : Monotone footprint := fun _ _ p _ e =>
  let ⟨A,k,t⟩ := Finset.mem_biUnion.mp e
  Finset.mem_biUnion.mpr ⟨A,p k,t⟩

theorem ticks_sub (c : Layer) (p : X ⊆ E) : ticks X c ⊆ ticks E c :=
  fun _ e => mem_ticks.mpr ⟨p (mem_ticks.mp e).1,(mem_ticks.mp e).2⟩

theorem active_sub (c : Layer) (p : X ⊆ E) (u : I ⊆ J) :
    Change.active I X c ⊆ Change.active J E c := by
  intro t v
  obtain ⟨e,f⟩ := Finset.mem_filter.mp v
  exact Finset.mem_filter.mpr ⟨ticks_sub c p e,u f⟩

def volumeIn (I : Set U) (G : Group) (c : Layer) :=
  (Change.active I (footprint G) c).card

theorem volumeIn_le (c : Layer) (p : G ⊆ H) (u : I ⊆ J) :
    volumeIn I G c ≤ volumeIn J H c :=
  Finset.card_le_card (active_sub c (footprint_mono p) u)

def fringe (W H : Group) (J : Set U) (c : Layer) :=
  (W \ H).filter fun A => ¬ untouched A (footprint H) J c

theorem fringe_sub : fringe W H J c ⊆ W := fun _ e =>
  (Finset.mem_sdiff.mp (Finset.mem_filter.mp e).1).1

theorem fringe_out (w : A ∈ fringe W H J c) : A ∉ H :=
  (Finset.mem_sdiff.mp (Finset.mem_filter.mp w).1).2

theorem elsewhere (w : A ∈ W) (p : A ∉ fringe W H J c) :
    untouched A (footprint H) J c := by
  by_cases k : A ∈ H
  · exact Or.inl fun _ h => Finset.mem_biUnion.mpr ⟨A,k,h⟩
  exact of_not_not fun h => p (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨w,k⟩,h⟩)

def Padded (W G H : Group) := G ⊆ H ∧ H ⊆ W ∧
  ∀ A ∈ W, A ∉ H → Disjoint (incident A) (footprint G)

theorem Padded.active (p : Padded W G H) (w : A ∈ fringe W H J c) :
    ∃ t ∈ Change.active J (footprint H) c \ Change.active J (footprint G) c,
      t.1 ∈ incident A := by
  have z := (not_or.mp (Finset.mem_filter.mp w).2).2
  obtain ⟨x,k,l⟩ := Finset.not_disjoint_iff.mp z
  obtain ⟨t,j,rfl⟩ := Finset.mem_image.mp k
  obtain ⟨i,u⟩ := Finset.mem_filter.mp j
  obtain ⟨e,r⟩ := mem_ticks.mp i
  refine ⟨t,Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨mem_ticks.mpr ⟨l,r⟩,u⟩,?_⟩,e⟩
  intro h
  exact Finset.disjoint_left.mp (p.2.2 _ (fringe_sub w) (fringe_out w)) e
    (mem_ticks.mp (Finset.mem_filter.mp h).1).1

theorem Padded.touched {B : Group} (p : Padded W G H) (l : Padded W H B) :
    fringe W H J c ⊆ B := by
  intro A w
  obtain ⟨t,v,e⟩ := p.active w
  exact of_not_not fun u => Finset.disjoint_left.mp (l.2.2 _ (fringe_sub w) u) e
    (mem_ticks.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp v).1).1).1


theorem fringe_size (u : Separate W) (p : Padded W G H) :
    (fringe W H J c).card ≤ 2*(volumeIn J H c - volumeIn J G c) := by
  let L := Change.active J (footprint H) c \ Change.active J (footprint G) c
  let Z := L.biUnion fun t => ({t.1.1,Toth.tip t.1} : Finset Site)
  have e : Z.card ≤ 2*(volumeIn J H c - volumeIn J G c) := by
    have v : L.card = volumeIn J H c - volumeIn J G c :=
      Finset.card_sdiff_of_subset (active_sub c (footprint_mono p.1) (Subset.refl J))
    have g : Z.card ≤ ∑ _ ∈ L, 2 := Finset.card_biUnion_le.trans (Finset.sum_le_sum
      fun t _ => (Finset.card_insert_le _ _).trans (by simp))
    simpa [v,mul_comm] using g
  have w : ∀ A ∈ fringe W H J c, ∃ x ∈ Z, x ∈ A := by
    intro A y
    obtain ⟨t,g,q⟩ := p.active y
    obtain ⟨x,k,l⟩ := incident_mem.mp q
    exact ⟨x,Finset.mem_biUnion.mpr ⟨t,g,by simpa [adjacent] using l⟩,k⟩
  choose! f a b using w
  refine le_trans (Finset.card_le_card_of_injOn f (fun _ x => a _ x) ?_) e
  intro A x B y h
  exact of_not_not fun t => Finset.disjoint_left.mp
    (u (fringe_sub x) (fringe_sub y) t) (b A x) (by rw [h];exact b B y)

theorem fringe_card {B : Group} (u : Separate W) (p : Padded W G H)
    (l : Padded W H B) (w : 2*b*(volumeIn J B c - volumeIn J G c) < volumeIn I G c) :
    b*(fringe W H J c).card < volumeIn I H c := by
  have z := fringe_size (J := J) (c := c) u p
  have i := volumeIn_le c l.1 (Subset.refl J)
  have q : (fringe W H J c).card ≤ 2*(volumeIn J B c - volumeIn J G c) := by omega
  have k := Nat.mul_le_mul_left b q
  rw [← mul_assoc,mul_comm b 2] at k
  exact lt_of_le_of_lt k (w.trans_le (volumeIn_le c p.1 (Subset.refl I)))


end Renewal
end Account
end Room
end Trace
end Toth
