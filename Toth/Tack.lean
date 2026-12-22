module

public import Toth.Weave

/-! Projection to a tile and compatibility of a single insertion with the programmed order. -/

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
open Named
variable {J : Block s → Type} {F : Finset Edge}
  {D : (i : Block s) → J i → Set unitInterval} {u v : File F J}
  {b : ℝ} {r h : ℕ} {W : List (Sigma J)} {a : Sigma J} {e : F}

variable {L M : List Pin} {w z : Code A}

def select (A : Finset Site) (L : List Pin) :=
  L.filter fun g => decide (g.2.1 ∈ incident A)

@[simp] theorem selected : g ∈ select A L ↔ g ∈ L ∧ g.2.1 ∈ incident A := by
  simp [select]

theorem Present.all (k : Present j (select A L)) : Present j L :=
  fun _ h => (selected.mp (k _ h)).1

theorem Positioned.select (t : Positioned j g L M)
    (k : Present j (Cue.select A L)) (x : g.2.1 ∈ incident A) :
    Positioned j g (Cue.select A L) (Cue.select A M) := by
  cases j with
  | none =>
    change M = g :: L at t
    simp [t,Cue.select,Positioned,x]
  | some a =>
    obtain ⟨p,q,rfl,rfl⟩ := t
    have h := (selected.mp (k a rfl)).2
    exact ⟨Cue.select A p,Cue.select A q,by simp [Cue.select,h],by simp [Cue.select,h,x]⟩

theorem Positioned.preserves (t : Positioned j g L M) {i : Option Pin} (k : Present i L) :
    Present i M := by
  intro a e
  have h := k a e
  cases j with
  | none => rw [show M = g :: L from t];exact .tail _ h
  | some a =>
    obtain ⟨p,q,rfl,rfl⟩ := t
    simp only [List.mem_append,List.mem_cons] at h ⊢
    tauto

theorem Positioned.nodup (t : Positioned j g L M) (o : L.Nodup) (a : g ∉ L) : M.Nodup := by
  cases j with
  | none => rw [show M = g :: L from t]; exact .cons a o
  | some f =>
    obtain ⟨p,q,rfl,rfl⟩ := t
    rw [List.nodup_append_comm] at o ⊢
    rw [List.cons_append,List.nodup_cons] at o
    simp only [List.mem_append,List.mem_cons,not_or] at a
    rw [List.cons_append,List.cons_append,List.nodup_cons,List.nodup_cons]
    exact ⟨by simp [Ne.symm a.2.1,o.1],by simp [a.1,a.2.2],o.2⟩

structure Extension (w z : Code A) (j : Option Pin) (d : core A) : Prop where
  graft : w j = z j ++ [d]
  same : ∀ i, i ≠ j → w i = z i

theorem Positioned.sound {d : core A} (t : Positioned j g L M) (o : L.Nodup)
    (h : g.2.1 = d.val) (b : Extension w z j d) (f : z (some g) = []) :
    notes z M = notes w L := by
  have y : after z g = [needle A d] := by
    simp [after,f,gate,h,needle,(Finset.mem_filter.mp d.property).2]
  have i (l : List Pin) (k : ∀ a ∈ l, some a ≠ j) :
      l.flatMap (after w) = l.flatMap (after z) :=
    List.flatMap_congr fun x m => by rw [after,after,b.same _ (k x m)]
  cases j with
  | none =>
    rw [show M = g :: L from t,notes,notes,List.flatMap_cons,y,b.graft,
      i L (by simp)]
    simp
  | some v =>
    obtain ⟨p,q,rfl,rfl⟩ := t
    have r := List.nodup_append.mp o
    have a := i p fun x m e => r.2.2 _ m v (.head _) (Option.some.inj e)
    have c := i q fun x m e => (List.nodup_cons.mp r.2.1).1 ((Option.some.inj e) ▸ m)
    simp only [notes,List.flatMap_append,List.flatMap_cons,y,b.same none (by simp),a,c]
    simp [after,b.graft]

end Cue
end Room
end Trace
end Toth
