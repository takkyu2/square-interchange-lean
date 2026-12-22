module

public import Toth.ChannelPins

/-! Concatenate labelled passages and compile them into individual commands at the room gates. -/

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

inductive Line (L : Lattice k D) (σ : Site → Fin (k+1))
    (U : Finset Site) (s : ℝ) (ω : Sample) (C : Set Site) : Site → Site → List Point → Prop
  | stay {x : Site} (a : x ∈ U) : Line L σ U s ω C x x []
  | next {x y z : Site} {a : Point} {l : List Point} (c : Crossing L σ U s ω C (x,y) a)
      (w : Line L σ U s ω C y z l) : Line L σ U s ω C x z (a :: l)

theorem Line.append (e : Line L σ U s ω C x y l) (f : Line L σ U s ω C y z l') :
    Line L σ U s ω C x z (l++l') := by
  induction e with
  | stay => exact f
  | next h _ ih => exact .next h (ih f)

theorem Line.left (e : Line L σ U s ω C x y l) : x ∈ U := by
  cases e with
  | stay a => exact a
  | next h => exact h.first

theorem Line.live (e : Line L σ U s ω C x y l) (v : a ∈ l) :
    free (precinct L σ U) C a ∧ free (precinct L σ U) C (mirror a) := by
  induction e with
  | stay => simp at v
  | next h _ ih =>
    rcases List.mem_cons.mp v with rfl|j
    · exact ⟨h.live,h.back⟩
    exact ih j

theorem Line.visit (e : Line L σ U s ω C x y l) (t : a ∈ gates s ω (room L σ x) C) :
    y ∈ (a::l).map (unit (owner L σ)) := by
  induction e generalizing a with
  | stay =>
    rw [List.map_cons]
    exact List.mem_cons.mpr (.inl (area_mem.mp (mem_gates.mp t).inside).2.symm)
  | next h _ ih =>
    exact .tail _ (ih h.target)

theorem Assign.line (h : Assign s ω E α) (c : Set Site) (i : α) (l : U ⊆ L.labels)
    (w : Trail U x y t₀) (g : ∀ p ∈ t₀, bond L σ p ∈ E) :
    Line L σ U s ω c x y (t₀.map (h.arrival L σ i)) := by
  induction w with
  | stay a => exact .stay a
  | next a e v ih =>
    have p := trail_bond (σ := σ) l (.next a e v) (.head _)
    exact .next (h.cross i c p (g _ (.head _))) (ih (fun _ q => g _ (.tail _ q)))

def ordersFor (a : Point) (l : List Point) (b : Point) : List (Point × Point) :=
  (a::l).zip (l.map mirror ++ [b])

theorem orders_empty (a b : Point) : ordersFor a [] b = [(a,b)] := rfl

theorem orders_step (a b c : Point) (l : List Point) :
    ordersFor a (c::l) b = (a,mirror c) :: ordersFor c l b := rfl

theorem orders_left (a b : Point) (l : List Point) :
    (ordersFor a l b).map Prod.fst = a::l := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => rw [orders_step,List.map_cons,ih]

theorem orders_right (a b : Point) (l : List Point) :
    (ordersFor a l b).map Prod.snd = l.map mirror ++ [b] := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => rw [orders_step,List.map_cons,ih];rfl

structure Command (L : Lattice k D) (σ : Site → Fin (k+1)) (U : Finset Site)
    (s : ℝ) (ω : Sample) (C : Set Site) (a b : Point) : Prop where
  label : unit (owner L σ) a ∈ U
  same : unit (owner L σ) a = unit (owner L σ) b
  first : feed s ω D C (owner L σ) a
  last : feed s ω D C (owner L σ) b

theorem command (v : x ∈ U) (t : a ∈ gates s ω (room L σ x) C)
    (w : b ∈ gates s ω (room L σ x) C) : Command L σ U s ω C a b := by
  have m : unit (owner L σ) a = x := (area_mem.mp (mem_gates.mp t).inside).2
  have n : unit (owner L σ) b = x := (area_mem.mp (mem_gates.mp w).inside).2
  refine ⟨m.symm ▸ v,m.trans n.symm,?_,?_⟩
  · unfold feed zone
    rw [m];exact mem_gates.mp t
  unfold feed zone
  rw [n];exact mem_gates.mp w

theorem Line.commands (e : Line L σ U s ω C x y l) (t : a ∈ gates s ω (room L σ x) C)
    (w : b ∈ gates s ω (room L σ y) C) (v : (u₀,v₀) ∈ ordersFor a l b) :
    Command L σ U s ω C u₀ v₀ := by
  induction e generalizing a with
  | stay h =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp v)
    exact command h t w
  | next h _ ih =>
    rw [orders_step] at v
    rcases List.mem_cons.mp v with k|k
    · cases k
      exact command h.first t h.source
    exact ih h.target w k

open Wiring.Ear

theorem Line.links (e : Line L σ U s ω C x y l)
    (m : Realized s D C (owner L σ) R)
    (h : ∀ u v, (u,v) ∈ ordersFor a l b → (u,mirror v) ∈ R) :
    Links (mapOf D C R) (a::l) (toNext D C (mirror b)) := by
  induction e generalizing a with
  | stay =>
    exact ⟨congrArg (toNext D C) (m.content (h _ _ (.head _))),trivial⟩
  | @next p q z d t k _ ih =>
    rw [orders_step] at h
    refine ⟨?_,ih (fun _ _ v => h _ _ (.tail _ v))⟩
    have v : free D C d := ⟨precinct_sub k.live.1,k.live.2⟩
    rw [mapOf,m.content (h _ _ (.head _)),mirror_mirror,toNext,ite_eq_left v]
    rfl

theorem Line.through (e : Line L σ U s ω C x y l)
    (t : a ∈ gates s ω (room L σ x) C)
    (m : Realized s D C (owner L σ) R)
    (h : ∀ u v, (u,v) ∈ ordersFor a l b → (u,mirror v) ∈ R) :
    Passage (Target.affected (precinct L σ U) (owner L σ)) (mapOf D C R) a
      (toNext D C (mirror b)) l := by
  refine ⟨e.links m h,fun d i => Target.inside ?_ _⟩
  rcases List.mem_cons.mp i with rfl|v
  · exact precinct_room e.left (mem_gates.mp t).inside
  exact (e.live v).1.1

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
