module

public import Toth.Abacus

/-! Recover outer endpoints and bounded local indices from the domains of the output ledger. -/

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

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D A : Finset Site} {C : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d : ℕ} {K : ℝ≥0∞}


open Wiring.Ear

def edgeKeys (A : Finset Site) (E : Finset Point) :=
  E.filter fun p => p.1 ∈ A ∧ (timeZero p ∨ (mirror p).1 ∉ A)

theorem whole_keys (u : Whole D A c) (s : ℝ) (ω : Sample) (C : Set Site) :
    edgeKeys A (keys (data s D C c ω)) = gates s ω A C := by
  ext p
  rw [edgeKeys,Finset.mem_filter,source_mem,mem_gates]
  constructor
  · rintro ⟨h,i,y⟩
    unfold feed at h
    generalize zone D c p = Z at h
    rcases h with t|⟨j,r,l,e,_,rfl⟩
    · exact .inl ⟨i,t.2⟩
    refine port_of_tick (entry_valid (a := real ω) (g := (j,r)) e Z) rfl l i ?_
    exact y.resolve_left (by simp [timeZero,entry])
  intro h
  have m := h.inside
  have w := h.feed_in c
  rw [feed,u.same m] at w
  refine ⟨w,m,?_⟩
  rcases h with t|⟨j,r,l,e,k,rfl⟩
  · exact .inl t.2.2
  right
  rw [wall_mirror]
  exact k.1

def outsideKeys (c : Site → I) (A : Finset Site) (E : Finset Point) :=
  E.filter fun p => ¬Target.affected A c p

theorem outside_eq (h : Cue.Silent s A ω ξ) (D : Finset Site) (C : Set Site) (c : Site → I) :
    outsideKeys c A (keys (data s D C c ξ)) = outsideKeys c A (keys (data s D C c ω)) := by
  ext p
  simp only [outsideKeys,Finset.mem_filter,source_mem]
  exact and_congr_left (fun k => (Target.remains h D C c).2 p k)

def classOf (c : Site → I) (E : Finset Point) (i : I) := E.filter fun p => unit c p = i

def locallyNumber {n : ℕ} (F : Finset Point) (h : F.card ≤ n) : ↥F ↪ Fin n :=
  (Fintype.equivFin ↥F).toEmbedding.trans (Fin.castLEEmb (by simpa using h))

def allowed (c : Site → I) (n : ℕ) (E : Finset Point) (p : Point) :=
  p ∈ E ∧ (classOf c E (unit c p)).card ≤ n

def localIndex (n : ℕ) (F : Finset Point) [NeZero n] (p : Point) : Fin n :=
  if h : p ∈ F ∧ F.card ≤ n then locallyNumber _ h.2 ⟨p,h.1⟩ else 0

def labelOf (c : Site → I) (n : ℕ) (E : Finset Point) [NeZero n] (p : Point) : Fin n :=
  localIndex n (classOf c E (unit c p)) p

theorem positions (c : Site → I) (n : ℕ) (E : Finset Point) [NeZero n] :
    Positions (unit c) (allowed c n E) (labelOf c n E) := by
  intro x y a b e t
  let F := classOf c E (unit c x)
  have h : x ∈ F ∧ F.card ≤ n := ⟨Finset.mem_filter.mpr ⟨a.1,rfl⟩,a.2⟩
  have k : y ∈ F ∧ F.card ≤ n := ⟨Finset.mem_filter.mpr ⟨b.1,e.symm⟩,a.2⟩
  rw [labelOf,labelOf,← e,localIndex,localIndex,dite_eq_left h,dite_eq_left k] at t
  exact congrArg Subtype.val ((locallyNumber F h.2).injective t)


def sockets (D : Finset Site) (C : Set Site) (d : ℕ) (E : Finset Point) (A : Finset Site) :=
  let F := (edgeKeys A E).image (fun p => toNext D C (mirror p))
  if F.card ≤ d then F else ∅

theorem sockets_le (D : Finset Site) (C : Set Site) (d : ℕ) (E : Finset Point) (A : Finset Site) :
    (sockets D C d E A).card ≤ d := by
  simp only [sockets]
  split <;> simp_all

theorem sockets_eq (h : Cue.Silent s A ω ξ) (u : Whole D A c)
    (b : (Target.outlets s ω A D C).card ≤ d) :
    sockets D C d (keys (data s D C c ξ)) A = Target.outlets s ω A D C := by
  simp only [sockets,whole_keys u,← h.gates_eq C]
  exact ite_eq_left b

variable {n : ℕ} {v : I → Bool}

def BoundedKeys (s : ℝ) (ω : Sample) (D : Finset Site) (C : Set Site)
    (c : Site → I) (v : I → Bool) (n : ℕ) :=
  ∀ p : Point, p.1 ∈ D → v (unit c p) = true → (gates s ω (zone D c p) C).card ≤ n

theorem BoundedKeys.eligible (b : BoundedKeys s ω D C c v n) (A : Finset Site)
    (m : feed s ω D C c p) (f : ¬Target.affected A c p) (u : v (unit c p) = true) :
    allowed c n (outsideKeys c A (keys (data s D C c ω))) p := by
  refine ⟨Finset.mem_filter.mpr ⟨source_mem.mpr m,f⟩,
    (Finset.card_le_card ?_).trans (b p m.mem u)⟩
  intro q h
  obtain ⟨a,d⟩ := Finset.mem_filter.mp h
  exact enters rfl d (Finset.mem_filter.mp a).1


end Account
end Room
end Trace
end Toth
