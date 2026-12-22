module

public import Toth.Cues

/-! Transport a whole gate map by inserting two bounded words right after the corresponding labelled rings. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

namespace Cue

open Slots Slots.Cuts

variable {s : ℝ} {ω ξ : Sample} {A : Finset Site} {C : Set Site}
  {i n : ℕ} {p q : Point} {g : Pin} {t : Tick} {j : Option Pin}

abbrev Code (A : Finset Site) := Option Pin → List (core A)

def after (u : Code A) (g : Pin) :=
  gate A g.1 g.2 :: (u (some g)).map (needle A)

def notes (u : Code A) (L : List Pin) :=
  (u none).map (needle A) ++ L.flatMap (after u)

def Applied (s : ℝ) (A : Finset Site) (C : Set Site) (ω ξ : Sample) (u : Code A) :=
  gates s ω A C = gates s ξ A C ∧
    hours ξ A (pieces s) = notes u (timeline A ω (pieces s))

theorem silence (A : Finset Site) (ω : Sample) (n : ℕ) :
    notes (blank (Option Pin) (core A)) (timeline A ω n) = hours ω A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [notes,blank,List.map_nil,List.nil_append] at ih ⊢
    rw [timeline,hours,List.flatMap_append,ih]
    congr 1
    generalize word (incident A) (ω n) = l
    induction l with
    | nil => rfl
    | cons t l h =>
      rw [List.map_cons,List.flatMap_cons,List.map_cons,h]
      rfl

theorem play_after (u : Code A) (C : Set Site) (L : List Pin) :
    chain (needle A) (action A C) u (L.map some) = play (L.flatMap (after u)) := by
  induction L with
  | nil => rfl
  | cons g l h =>
    rw [List.map_cons,chain,h,List.flatMap_cons,after,List.cons_append,
      action,ring]
    cases gate A g.1 g.2
    simp only [Panel.play,play_append,runWord]
    apply Equiv.ext
    intro z
    simp [Equiv.swap_apply_def]
    split_ifs <;> rfl

theorem behaves (u : Code A) (C : Set Site) (L : List (Option Pin))
    (k : ∀ j ∈ L, j ∈ schedule s A ω) :
    Executes (chain (needle A) (action A C) u L)
      (chain (contact A (gates s ω A C)) (fire s A ω C) u L) := by
  induction L with
  | nil => exact fun _ => rfl
  | cons j l ih =>
    exact (fire_val (k j (.head _)) C).trans ((run_inside A _ _).trans
      (ih (fun _ m => k _ (.tail _ m))))

theorem Applied.exec {u : Code A} (e : Applied s A C ω ξ u) :
    Executes (period s ξ A C)
      (chain (contact A (gates s ω A C)) (fire s A ω C) u (schedule s A ω)) := by
  have f := behaves u C (schedule s A ω) fun _ k => k
  rw [schedule,chain,play_after] at f
  rw [period,e.2,notes,play_append]
  exact f

theorem standard (s : ℝ) (A : Finset Site) (ω : Sample) (C : Set Site) :
    Applied s A C ω ω (blank (Option Pin) (core A)) :=
  ⟨rfl,(silence A ω _).symm⟩

theorem Applied.destinations {u : Code A} {f : Point → Point} {z}
    (e : Applied s A C ω ξ u) (h : realizesMap s A ω C z f) :
    (∀ p ∈ gates s ω A C, dest s ξ A C p = f p) ↔
    agreement (contact A (gates s ω A C)) (fire s A ω C) (schedule s A ω)
      (ribbon s A ω C) z u := by
  have a (p) : p ∈ gates s ω A C ↔ port s ξ A C p := by rw [e.1,mem_gates]
  constructor
  · intro k x hx
    obtain ⟨p,rfl⟩ := mem_exits.mp hx
    obtain ⟨q,b,c⟩ := h p
    rw [b]
    exact (dest_realized e.exec a p q).mpr ((k p p.property).trans c)
  intro k x hx
  let p := (⟨x,hx⟩ : ↥(gates s ω A C))
  obtain ⟨q,b,c⟩ := h p
  have v := k (.inr p) (mem_exits.mpr ⟨_,rfl⟩)
  rw [b] at v
  exact ((dest_realized e.exec a p q).mp v).trans c.symm

theorem recipe {d : ℕ} (short : Short A d)
    (cap : (gates s ω A C).card + 1 < A.card) (hx : p ∈ gates s ω A C) (hy : q ∈ gates s ω A C) :
    ∃ u v : List (core A), u.length + v.length ≤ 6*d ∧
      ∀ ξ, Applied s A C ω ξ (patch (anchor p) (anchor q) u v) →
        Changed s A C p q ω ξ := by
  let f := dest s ω A C
  have t : reports s A ω C f ω := by
    have e : replace (core A) ω ω = ω := by funext i z; simp [replace]
    intro z _
    rw [e]
  obtain ⟨z,h⟩ := t.produces
  have k := ((standard s A ω C).destinations h).mp fun _ _ => rfl
  let X := (⟨p,hx⟩ : ↥(gates s ω A C))
  let Y := (⟨q,hy⟩ : ↥(gates s ω A C))
  have b : 2 * (ribbon s A ω C).card + 1 < Fintype.card (Board s A ω C) := by
    simp only [ribbon,exits_card,Board,Deck,Fintype.card_sum,Fintype.card_coe]
    omega
  obtain ⟨u,v,l,h'⟩ := fits (traced s A ω C) (short.net _) (unique ..)
    (strikes (p := X)) (strikes (p := Y)) (pressed hx).1 (pressed hy).1 b k
  exact ⟨u,v,l,fun _ e r m => (e.destinations (h.swapped X Y)).mpr h' r (mem_gates.mpr m)⟩

end Cue
end Room
end Trace
end Toth
