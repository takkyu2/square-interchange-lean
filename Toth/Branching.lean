module

public import Toth.Sprout

/-! Connectivity of a union of small disks and large rectangles added during growth. -/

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

variable {P : Site → Prop}

def Field (V : Finset Site) := ∃ x y, V = Layout.rectangle x y

theorem Field.closer (f : Field V) (a : x ∈ V) (t : y ∈ V) (h : rad x y ≤ r+1) :
    ∃ z ∈ V, rad x z ≤ r ∧ rad z y ≤ 1 := by
  obtain ⟨p,q,rfl⟩ := f
  rw [square_mem] at a t
  let z : Site := (max (x.1 - r) (min (x.1 + r) y.1),max (x.2 - r) (min (x.2+r) y.2))
  refine ⟨z,?_,?_,?_⟩ <;> simp only [square_mem,z,rad,Budgeting.separation] at * <;> omega

def body (V : Finset Site) (T : Site → Finset Site) (I B : Finset Site) :=
  grow V I 8 ∪ B.biUnion T

def confined (P : Site → Prop) (U : Finset Site) :=
  ∀ x ∈ U, P x → ∀ y ∈ U, P y

structure Propagates (V : Finset Site) (T : Site → Finset Site) (I B : Finset Site)
    (P : Site → Prop) : Prop where
  small : ∀ i ∈ I, confined P (disk V i 8)
  big : ∀ j ∈ B, confined P (T j)

structure Joined (V : Finset Site) (T : Site → Finset Site) (I B : Finset Site) (z : Site) :
    Prop where
  here : z ∈ body V T I B
  spread : ∀ P : Site → Prop, P z → Propagates V T I B P → ∀ y ∈ body V T I B, P y

theorem body_left (a : x ∈ I) : disk V x 8 ⊆ body V T I B :=
  fun _ j => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_,a,j⟩)

theorem body_right (a : x ∈ B) : T x ⊆ body V T I B :=
  fun _ j => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,a,j⟩)

theorem body_le (j : ∀ x ∈ B, T x ⊆ V) : body V T I B ⊆ V := by
  intro x a
  rcases Finset.mem_union.mp a with q|q
  · exact grow_le q
  obtain ⟨y,b,c⟩ := Finset.mem_biUnion.mp q
  exact j y b c

theorem body_in (a : I ⊆ Z) (j : B ⊆ F) : body V T I B ⊆ body V T Z F :=
  Finset.union_subset_union (grow_in a le_rfl) (Finset.biUnion_subset_biUnion_of_subset_left _ j)

theorem Propagates.sub (s : Propagates V T Z F P) (a : I ⊆ Z) (j : B ⊆ F) :
    Propagates V T I B P := ⟨fun _ x => s.small _ (a x),fun _ x => s.big _ (j x)⟩

theorem one_small (a : z ∈ disk V x 8) (T : Site → Finset Site) : Joined V T {x} ∅ z := by
  refine ⟨body_left (Finset.mem_singleton_self x) a,?_⟩
  intro P e h
  simpa [body,grow]
    using h.small _ (Finset.mem_singleton_self x) _ a e

theorem one_big (a : z ∈ T x) (V : Finset Site) : Joined V T ∅ {x} z := by
  refine ⟨body_right (Finset.mem_singleton_self x) a,?_⟩
  intro P e h
  simpa [body,grow]
    using h.big _ (Finset.mem_singleton_self x) _ a e

theorem Joined.small (j : Joined V T I B z) (a : y ∈ body V T I B) (b : y ∈ disk V x 8) :
    Joined V T (insert x I) B z := by
  refine ⟨body_in (Finset.subset_insert ..) (Finset.Subset.refl _) j.here,?_⟩
  intro P e h w v
  have l := j.spread P e (h.sub (Finset.subset_insert ..) (Finset.Subset.refl _))
  rw [body,grow,Finset.biUnion_insert,Finset.union_assoc] at v
  exact (Finset.mem_union.mp v).elim (h.small x (Finset.mem_insert_self ..) _ b (l _ a) w) (l w)

theorem Joined.big (j : Joined V T I B z) (a : y ∈ body V T I B) (b : y ∈ T x) :
    Joined V T I (insert x B) z := by
  refine ⟨body_in (Finset.Subset.refl _) (Finset.subset_insert ..) j.here,?_⟩
  intro P e h w v
  have l := j.spread P e (h.sub (Finset.Subset.refl _) (Finset.subset_insert ..))
  rw [body,Finset.biUnion_insert,Finset.union_left_comm] at v
  exact (Finset.mem_union.mp v).elim (h.big x (Finset.mem_insert_self ..) _ b (l _ a) w) (l w)

theorem Joined.expand (j : Joined V T I B z) (f : Field V) (i : I ⊆ V) (r : ℕ) :
    Joined V T (grow V I r) B z := by
  refine ⟨body_in (centre i _) (Finset.Subset.refl _) j.here,?_⟩
  intro P e h w v
  have l := j.spread P e (h.sub (centre i _) (Finset.Subset.refl _))
  have u : ∀ d ≤ r, ∀ x ∈ grow V I d, P x := by
    intro d
    induction d with
    | zero =>
      intro _ x q
      obtain ⟨y,a,b,c⟩ := grow_iff.mp q
      exact l x (body_left a (disk_iff.mpr ⟨b,c.trans (by decide)⟩))
    | succ d ih =>
      intro w x q
      obtain ⟨y,a,b,c⟩ := grow_iff.mp q
      obtain ⟨v,b',e',r'⟩ := f.closer (i a) b c
      have t : v ∈ grow V I d := grow_iff.mpr ⟨y,a,b',e'⟩
      exact h.small v (grow_in (Finset.Subset.refl _) (by omega) t)
        v (disk_self b' _) (ih (by omega) _ t) x (disk_iff.mpr ⟨b,r'.trans (by decide)⟩)
  rcases Finset.mem_union.mp v with q|q
  · obtain ⟨x,d,b⟩ := Finset.mem_biUnion.mp q
    exact h.small x d x (disk_self (grow_le d) _) (u _ le_rfl _ d) w b
  exact l w (Finset.mem_union_right _ q)
end Garden
end Renewal
end Account
end Room
end Trace
end Toth
