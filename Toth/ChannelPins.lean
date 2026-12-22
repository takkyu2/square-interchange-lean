module

public import Toth.CommonBond

/-! Choose a distinct clock mark on a given bond for every channel, with no assumption on its layer. -/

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


variable {E : Finset Edge} {α : Type} {u₀ v₀ a b c : Point}
  {i₀ j₀ : α} {t₀ t₁ : List Garden.Link} {p₀ p₁ : Garden.Link}


def stamps (s : ℝ) (ω : Sample) (e : Edge) :=
  (Finset.range (pieces s)).biUnion (fun i => (Finset.range (ω i e).1).image (Prod.mk i))

theorem stamps_iff {g : ℕ × ℕ} : g ∈ stamps s ω e ↔
    g.1 < pieces s ∧ g.2 < (ω g.1 e).1 := by
  rcases g with ⟨i,j⟩
  simp [stamps]

theorem stamps_card (s : ℝ) (ω : Sample) (e : Edge) : (stamps s ω e).card = tally s ω e := by
  unfold stamps
  rw [Finset.card_biUnion]
  · simp only [Finset.card_image_of_injective _ (Prod.mk_right_injective _),Finset.card_range]
    rfl
  intro i _ j _ v
  exact Finset.disjoint_left.mpr fun _ a b => by
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨_,_,h⟩ := Finset.mem_image.mp b
    exact v (congrArg Prod.fst h.symm)

structure Assign (s : ℝ) (ω : Sample) (E : Finset Edge) (α : Type) where
  point : Edge → α → ℕ × ℕ
  valid : ∀ e ∈ E, ∀ i, point e i ∈ stamps s ω e
  inj : ∀ e ∈ E, Injective (point e)

theorem assign [Fintype α] (h : ∀ e ∈ E, Fintype.card α ≤ tally s ω e) :
    Nonempty (Assign s ω E α) := by
  have ex (e) (t : e ∈ E) : ∃ f : α → ℕ × ℕ, (∀ i, f i ∈ stamps s ω e) ∧ Injective f := by
    let g := ((Fintype.equivFin α).toEmbedding.trans
      (Fin.castLEEmb (show Fintype.card α ≤ Fintype.card ↥(stamps s ω e) by
        rw [Fintype.card_coe,stamps_card];exact h e t))).trans
          (Fintype.equivFin ↥(stamps s ω e)).symm.toEmbedding
    exact ⟨fun i => (g i).val,fun _ => Subtype.property _,Subtype.val_injective.comp g.injective⟩
  choose! f k using ex
  exact ⟨⟨f,fun e l => (k _ l).1,fun e l => (k _ l).2⟩⟩

def Assign.pin (h : Assign s ω E α) (e : Edge) (i : α) : Pin :=
  ((h.point e i).1,e,(h.point e i).2)

theorem Assign.used (h : Assign s ω E α) (a : e ∈ E) (i : α) :
    (h.pin e i).1 < pieces s ∧ occurs (ω (h.pin e i).1) (h.pin e i).2 :=
  stamps_iff.mp (h.valid e a i)

theorem Assign.same (h : Assign s ω E α) {e' : Edge} (v : e ∈ E)
    (j : h.pin e i₀ = h.pin e' j₀) : i₀ = j₀ := by
  obtain rfl := congrArg (fun p : Pin => p.2.1) j
  exact h.inj e v (congrArg (fun p : Pin => (p.1,p.2.2)) j)

def Assign.arrival (h : Assign s ω E α) (L : Lattice k D) (σ : Site → Fin (k+1))
    (i : α) (l : Garden.Link) := entry (room L σ l.2) (h.pin (bond L σ l) i)

structure Crossing (L : Lattice k D) (σ : Site → Fin (k+1)) (U : Finset Site)
    (s : ℝ) (ω : Sample) (C : Set Site) (l : Garden.Link) (a : Point) : Prop where
  first : l.1 ∈ U
  last : l.2 ∈ U
  source : mirror a ∈ gates s ω (room L σ l.1) C
  target : a ∈ gates s ω (room L σ l.2) C
  live : free (precinct L σ U) C a
  back : free (precinct L σ U) C (mirror a)

theorem BondLink.sides (a : BondLink L σ U e p q) :
    door (room L σ p) e ∧ door (room L σ q) e ∧
    src (room L σ q) e = dst (room L σ p) e := by
  have d := no_overlap (L := L) (σ := σ) a.distinct
  rcases a.bridge with ⟨x,y⟩|⟨x,y⟩
  · simp [door,Dial.src,dst,x,y,Finset.disjoint_left.mp d x,Finset.disjoint_right.mp d y]
  simp [door,Dial.src,dst,x,y,Finset.disjoint_left.mp d x,Finset.disjoint_right.mp d y]

theorem Assign.cross (h : Assign s ω E α) (i : α) (c : Set Site)
    (a : BondLink L σ U (bond L σ p₀) p₀.1 p₀.2) (j : bond L σ p₀ ∈ E) :
    Crossing L σ U s ω c p₀ (h.arrival L σ i p₀) := by
  obtain ⟨p,q,m⟩ := a.sides
  obtain ⟨u,v⟩ := h.used j i
  have k : mirror (h.arrival L σ i p₀) =
      entry (room L σ p₀.1) (h.pin (bond L σ p₀) i) := by
    rw [Assign.arrival,wall_mirror,entry]
    exact congrArg (fun x => (x,_,_)) m
  refine ⟨a.first,a.last,?_,?_,?_,?_⟩
  · rw [k];exact mem_gates.mpr (.inr ⟨_,_,u,v,p,rfl⟩)
  · exact mem_gates.mpr (.inr ⟨_,_,u,v,q,rfl⟩)
  · exact ⟨precinct_room a.last q.2,fun e => by cases e.2⟩
  rw [k]
  exact ⟨precinct_room a.first p.2,fun e => by cases e.2⟩

theorem Crossing.owners (a : Crossing L σ U s ω C p₀ u₀) :
    unit (owner L σ) (mirror u₀) = p₀.1 ∧ unit (owner L σ) u₀ = p₀.2 :=
  ⟨(area_mem.mp (mem_gates.mp a.source).inside).2,
   (area_mem.mp (mem_gates.mp a.target).inside).2⟩

theorem Assign.equal (h : Assign s ω E α)
    (a : Crossing L σ U s ω C p₀ (h.arrival L σ i₀ p₀))
    (b : Crossing L σ U s ω C p₁ (h.arrival L σ j₀ p₁))
    (v : bond L σ p₀ ∈ E)
    (w : h.arrival L σ i₀ p₀ = h.arrival L σ j₀ p₁) : i₀ = j₀ ∧ p₀ = p₁ := by
  have u := a.owners
  rw [w] at u
  refine ⟨h.same v (e' := bond L σ p₁) ?_,
    Prod.ext (u.1.symm.trans b.owners.1) (u.2.symm.trans b.owners.2)⟩
  exact Prod.ext (congrArg (fun p : Point => p.2.1) w)
    (Option.some.inj (congrArg (fun p : Point => p.2.2) w))

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
