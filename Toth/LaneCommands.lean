module

public import Toth.ChannelLine

/-! A family of disjoint channels induces a finite matching inside the requested rooms. -/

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


variable {l l' : List Point} {R : Log}

variable {x₀ y₀ : α → Point} {via : α → Site} {paths : α → List Point} {n : ℕ}


structure Lanes (L : Lattice k D) (σ : Site → Fin (k+1)) (U : Finset Site)
    (s : ℝ) (ω : Sample) (C : Set Site) (x₀ y₀ : α → Point) (via : α → Site)
    (paths : α → List Point) (n : ℕ) : Prop where
  req : Cue.Requests s ω (precinct L σ U) C x₀ y₀
  chain : ∀ i, Line L σ U s ω C (unit (owner L σ) (x₀ i)) (unit (owner L σ) (y₀ i)) (paths i)
  visit : ∀ i, via i ∈ (x₀ i :: paths i).map (unit (owner L σ))
  capped : ∀ i, (paths i).length ≤ n
  unique : ∀ i, (paths i).Nodup
  apart : ∀ i j, i ≠ j → (paths i).Disjoint (paths j)

theorem entry_room (u : a ∈ gates s ω (precinct L σ U) C) :
    a ∈ gates s ω (room L σ (unit (owner L σ) a)) C :=
  mem_gates.mpr ((mem_gates.mp u).smaller
    (precinct_room (precinct_mem.mp (mem_gates.mp u).inside).2)
    (area_mem.mpr ⟨precinct_sub (mem_gates.mp u).inside,rfl⟩))

theorem Lanes.avoid (a : Lanes L σ U s ω C x₀ y₀ via paths n) (i : α)
    (v : b ∈ gates s ω (precinct L σ U) C) :
    b ∉ paths i ∧ b ∉ (paths i).map mirror := by
  have t := (mem_gates.mp v).closed
  refine ⟨fun h => t ((a.chain i).live h).2,?_⟩
  intro h
  obtain ⟨w,g,rfl⟩ := List.mem_map.mp h
  rw [mirror_mirror] at t
  exact t ((a.chain i).live g).1

def tasks (x₀ y₀ : α → Point) (paths : α → List Point) (i : α) :=
  ordersFor (x₀ i) (paths i) (y₀ i)

def FamilyUnique {β γ : Type} (t : α → List β) (f : β → γ) :=
  (∀ i, ((t i).map f).Nodup) ∧ ∀ i j, i ≠ j → ((t i).map f).Disjoint ((t j).map f)

theorem Lanes.inputs (a : Lanes L σ U s ω C x₀ y₀ via paths n) :
    FamilyUnique (tasks x₀ y₀ paths) Prod.fst := by
  simp only [FamilyUnique,tasks,orders_left,List.nodup_cons,
    List.disjoint_cons_left,List.disjoint_cons_right]
  refine ⟨fun i => ⟨(a.avoid i (a.req.key i)).1,a.unique i⟩,fun i j h =>
    ⟨?_,(a.avoid j (a.req.key i)).1,a.apart i j h⟩⟩
  exact fun t => (List.mem_cons.mp t).elim (fun k => h (a.req.inj k.symm))
    (a.avoid i (a.req.key j)).1

theorem flip_inj : Injective mirror :=
  Involutive.injective mirror_mirror

theorem Lanes.outputs (a : Lanes L σ U s ω C x₀ y₀ via paths n) :
    FamilyUnique (tasks x₀ y₀ paths) Prod.snd := by
  simp only [FamilyUnique,tasks,orders_right]
  constructor
  · intro i
    refine List.nodup_append.mpr ⟨List.Nodup.map flip_inj (a.unique i),by simp,?_⟩
    intro x u y v h
    obtain rfl := List.mem_singleton.mp v
    exact (a.avoid i (a.req.endKey i)).2 (h ▸ u)
  intro i j e b u v
  rcases List.mem_append.mp u with w|w <;> rcases List.mem_append.mp v with t|t
  · obtain ⟨p,y,rfl⟩ := List.mem_map.mp w
    obtain ⟨q,k,h⟩ := List.mem_map.mp t
    exact a.apart i j e y (flip_inj h ▸ k)
  · exact (a.avoid i (a.req.endKey j)).2 ((List.mem_singleton.mp t) ▸ w)
  · exact (a.avoid j (a.req.endKey i)).2 ((List.mem_singleton.mp w) ▸ t)
  exact e (a.req.ends ((List.mem_singleton.mp w).symm.trans (List.mem_singleton.mp t)))

variable [Fintype α]

def instructions (x₀ y₀ : α → Point) (paths : α → List Point) : Log :=
  Finset.univ.biUnion fun i => (tasks x₀ y₀ paths i).toFinset

theorem in_instructions {d : Point × Point} :
    d ∈ instructions x₀ y₀ paths ↔ ∃ i, d ∈ tasks x₀ y₀ paths i := by
  simp [instructions]

theorem FamilyUnique.inj {β : Type} {f : Point × Point → β}
    (d : FamilyUnique (tasks x₀ y₀ paths) f) :
    Set.InjOn f ↑(instructions x₀ y₀ paths) := by
  intro x u y v h
  obtain ⟨i,a⟩ := in_instructions.mp u
  obtain ⟨j,b⟩ := in_instructions.mp v
  by_cases e : i = j
  · subst i
    exact List.inj_on_of_nodup_map (d.1 j) a b h
  exact (d.2 i j e (List.mem_map.mpr ⟨_,a,h⟩) (List.mem_map.mpr ⟨_,b,rfl⟩)).elim

structure Program (L : Lattice k D) (σ : Site → Fin (k+1)) (U : Finset Site)
    (s : ℝ) (ω : Sample) (C : Set Site) (F : Log) (n : ℕ) : Prop where
  valid : ∀ z ∈ F, Command L σ U s ω C z.1 z.2
  left : Set.InjOn Prod.fst (F : Set (Point × Point))
  right : Set.InjOn Prod.snd (F : Set (Point × Point))
  size : F.card ≤ n

theorem Lanes.program (a : Lanes L σ U s ω C x₀ y₀ via paths n) :
    Program L σ U s ω C (instructions x₀ y₀ paths) (Fintype.card α * (n+1)) := by
  refine ⟨?_,a.inputs.inj,a.outputs.inj,?_⟩
  · rintro ⟨x,y⟩ t
    obtain ⟨i,u⟩ := in_instructions.mp t
    exact (a.chain i).commands (entry_room (a.req.key i)) (entry_room (a.req.endKey i)) u
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ => n+1) ?_).trans
    (by simp))
  intro i _
  refine (List.toFinset_card_le _).trans ?_
  rw [tasks,← List.length_map (f := Prod.fst),orders_left,List.length_cons]
  exact Nat.succ_le_succ (a.capped i)

def ExecutesAll (F R : Log) := ∀ a b, (a,b) ∈ F → (a,mirror b) ∈ R

def Delivers (L : Lattice k D) (σ : Site → Fin (k+1)) (U : Finset Site)
    (C : Set Site) (x₀ y₀ : α → Point) (via : α → Site) (R : Log) :=
  ∀ i, Wiring.Ear.Detour (unit (owner L σ)) (Target.affected (precinct L σ U) (owner L σ))
    (mapOf D C R) (x₀ i) (toNext D C (mirror (y₀ i))) (via i)

theorem Lanes.deliver (a : Lanes L σ U s ω C x₀ y₀ via paths n)
    (m : Realized s D C (owner L σ) R) (h : ExecutesAll (instructions x₀ y₀ paths) R) :
    Delivers L σ U C x₀ y₀ via R := by
  intro i
  exact ⟨_,(a.chain i).through (entry_room (a.req.key i)) m
    (fun _ _ t => h _ _ (in_instructions.mpr ⟨i,t⟩)),a.visit i⟩

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
