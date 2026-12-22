module

public import Toth.ShortWay

/-! Uniform inner and outer area estimates for all labels. -/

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


theorem width (α : Axis k a b) : a + 18*k ≤ b :=
  (add_le_add_left α.start.ge _).trans
    ((α.gap (u := 0) le_rfl (by have := α.first;omega) (le_refl _)).trans α.stop.le)

theorem interval_length (a b t : ℤ) (k : ℕ)
    (lt : a ≤ t) (ut : t ≤ b) (l : a + 18*k ≤ b) :
    3*k + 1 ≤ (Finset.Icc (max a (t-3*k)) (min b (t+3*k))).card := by
  rw [Int.card_Icc]
  omega

def inner (L : Lattice k D) (p : Site) :=
  Finset.Icc (max L.lo.1 ((L.anchor p).1 - 3*k)) (min L.hi.1 ((L.anchor p).1 + 3*k)) ×ˢ
  Finset.Icc (max L.lo.2 ((L.anchor p).2 - 3*k)) (min L.hi.2 ((L.anchor p).2 + 3*k))

theorem inner_size (a : p ∈ L.labels) : (3*k+1)^2 ≤ (inner L p).card := by
  obtain ⟨⟨u,v⟩,⟨l,t⟩⟩ := (L.domain _).mp (L.site a)
  rw [inner,Finset.card_product,sq]
  exact Nat.mul_le_mul (interval_length _ _ _ _ u v (width L.col))
    (interval_length _ _ _ _ l t (width L.row))

theorem inner_in (a : p ∈ L.labels) : inner L p ⊆ room L σ p := by
  intro x b
  simp only [inner,Finset.mem_product,Finset.mem_Icc] at b
  apply near_anchor a
  · rw [L.domain];omega
  unfold rad Budgeting.separation
  omega

theorem lower (a : p ∈ L.labels) : (3*k+1)^2 ≤ (room L σ p).card :=
  (inner_size a).trans (Finset.card_le_card (inner_in a))

theorem upper (L : Lattice k D) (σ : Site → Fin (k+1)) (p : Site) :
    (room L σ p).card ≤ (28*k+1)^2 := by
  rw [show 28*k = 2*(14*k) by omega,← square_card]
  refine Finset.card_le_card_of_injOn (fun x => x - L.anchor p) ?_ ?_
  · intro x h
    have a := held_radius h
    unfold rad Budgeting.separation at a
    simp only [Finset.mem_coe,square,Finset.mem_product,Finset.mem_Icc,
      Prod.fst_sub,Prod.snd_sub]
    omega
  exact fun _ _ _ _ e => sub_left_inj.mp e

theorem perimeter (A : Finset Site) : (incident A).card ≤ A.card * 4 := by
  have h : Fintype.card Dir = 4 := by decide
  unfold incident
  refine Finset.card_biUnion_le.trans <| (Finset.sum_le_sum (g := fun _ => 4) ?_).trans ?_
  · intro i _
    exact Finset.card_image_le.trans ((Finset.card_univ ..).le.trans h.le)
  simp

theorem dims (z : Budgeting.Base s m (56*k)) (u : 4*(28*k+1)^2+1 ≤ m)
    (a : p ∈ L.labels) : Dimensions s m (56*k) (room L σ p) := by
  have i := upper L σ p
  have j := perimeter (room L σ p)
  refine ⟨short a,z.size,z.diam,z.parts,by omega,?_,?_⟩
  · have := Finset.card_filter_le (incident (room L σ p)) (door (room L σ p))
    unfold walls
    omega
  have t := Finset.card_le_card (Finset.subset_union_right (s₁ := walls (room L σ p))
    (s₂ := core (room L σ p)))
  rw [parts] at t
  omega

variable {I : Type*} {f : Site → I}

def partitionBy (L : Lattice k D) (σ : Site → Fin (k+1)) (f : Site → I) :=
  f ∘ owner L σ

theorem zone_of (e : Injective f) (a : owner L σ x = p) :
    area D (partitionBy L σ f) (partitionBy L σ f x) = room L σ p := by
  ext y
  rw [area_mem,room,area_mem]
  simp only [partitionBy,comp_apply,e.eq_iff,a]

theorem label_used (e : Injective f) :
    A ∈ rooms D (partitionBy L σ f) ↔ ∃ p ∈ L.labels, room L σ p = A := by
  constructor
  · intro h
    obtain ⟨x,u,rfl⟩ := Finset.mem_image.mp h
    exact ⟨_,(wins L σ u).label,(zone_of e rfl).symm⟩
  rintro ⟨p,u,rfl⟩
  have y := area_mem.mp (seated (σ := σ) u)
  exact Finset.mem_image.mpr ⟨_,y.1,zone_of e y.2⟩

theorem no_overlap (n : p ≠ q) : Disjoint (room L σ p) (room L σ q) :=
  Finset.disjoint_left.mpr fun _ l t =>
    n ((occupant.mp l).2.unique (occupant.mp t).2)

theorem separate (L : Lattice k D) (σ : Site → Fin (k+1)) (e : Injective f) :
    Separate (rooms D (partitionBy L σ f)) := by
  intro A a B b h
  obtain ⟨p,_,rfl⟩ := (label_used e).mp a
  obtain ⟨q,_,rfl⟩ := (label_used e).mp b
  exact no_overlap fun j => h (j ▸ rfl)

def name (L : Lattice k D) (σ : Site → Fin (k+1)) (A : Finset Site) :=
  if h : ∃ p ∈ L.labels, room L σ p = A then h.choose else (0:Site)

theorem name_of (a : p ∈ L.labels) : name L σ (room L σ p) = p := by
  have g : ∃ q ∈ L.labels, room L σ q = room L σ p := ⟨p,a,rfl⟩
  rw [name,dite_eq_left g]
  by_contra t
  exact Finset.disjoint_left.mp (no_overlap t)
    (g.choose_spec.2.symm ▸ seated (σ := σ) a) (seated a)

theorem connected_labels (a : p ∈ L.labels) (b : q ∈ L.labels)
    (h : ¬Disjoint (incident (room L σ p)) (incident (room L σ q))) : rad p q ≤ 1 := by
  obtain ⟨e,c,r⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨x,y,l⟩ := incident_mem.mp c
  obtain ⟨z,w,t⟩ := incident_mem.mp r
  apply L.close a b
  have i := (separation_comm ..).le.trans (held_radius y)
  have j := (separation_triangle x z _).trans (Nat.add_le_add (edge_near l t) (held_radius w))
  exact (separation_triangle _ x _).trans ((Nat.add_le_add i j).trans (by omega))

theorem plot (e : Injective f) (L : Lattice k D) (σ : Site → Fin (k+1))
    (z : Budgeting.Base s m (56*k)) (u : 4*(28*k+1)^2+1 ≤ m) :
    Plot s m (56*k) (rooms D (partitionBy L σ f)) (name L σ) := by
  refine ⟨⟨?_,?_⟩,separate L σ e,?_⟩
  · intro A a B b y
    obtain ⟨p,i,rfl⟩ := (label_used e).mp a
    obtain ⟨q,j,rfl⟩ := (label_used e).mp b
    rw [name_of i,name_of j] at y
    rw [y]
  · intro A a B b y
    obtain ⟨p,i,rfl⟩ := (label_used e).mp a
    obtain ⟨q,j,rfl⟩ := (label_used e).mp b
    rw [spacing,name_of i,name_of j]
    exact connected_labels i j y
  intro A a
  obtain ⟨p,i,rfl⟩ := (label_used e).mp a
  exact dims z u i

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
