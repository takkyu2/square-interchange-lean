module

public import Toth.RepairGuards

/-! Track exactly the three protected ports through a repair. -/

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

namespace Tube

open Planar Grid

namespace Passage

open Ear Pace Renewal Renewal.Layout Renewal.KeyEdit Real Filter Course.Bars
variable {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {C A W : Set Site}
  {lab : Site → Site} {p q z : Point} {x y w : Site} {l m n j k i r h d a N M : ℕ}
  {P Q F G R : Route} {H U V : Finset Site} {u t b e : List Point}
  {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}
  {z₀ : Point × Point} {R₀ R₁ : Event} {τ : Survey L}
  {E Y S : Set Sample} {ρ : Measure Sample}

variable {F₀ : Finset (Point × Point)} {η : Sample} {α : Type} [Fintype α]
  {x₀ y₀ : α → Point} {via : α → Site}

variable {j₀ : Phase} {F₁ : Finset (Point × Point)} {B : Finset Point}

def trio (x y : Site) (p : Point) : Finset Point := {base x,base y,p}

theorem mem_trio : z ∈ trio x y p ↔ z = base x ∨ z = base y ∨ z = p := by simp [trio]

theorem three_le (x y : Site) (p : Point) : (trio x y p).card ≤ 3 :=
  (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))

theorem ThreeOut.at_mem (v : ThreeOut s ω D x y p) (b : z ∈ trio x y p) :
    Cross s ω D {x,y} z := by
  rcases mem_trio.mp b with rfl|rfl|rfl
  · exact v.left
  · exact v.right
  exact v.extra

namespace Phase

theorem membership (j₀ : Phase) (x y : Site) (p : Point) :
    j₀.src x y ∈ trio x y p ∧ j₀.dst x p ∈ trio x y p ∧ j₀.spare y p x ∈ trio x y p := by
  cases j₀ <;> simp [mem_trio,src,dst,spare]

theorem parts (j₀ : Phase) (h : z ∈ trio x y p) :
    z = j₀.src x y ∨ z = j₀.dst x p ∨ z = j₀.spare y p x := by
  rw [mem_trio] at h
  cases j₀ <;> simp only [src,dst,spare] <;> tauto

theorem spare_ne (j₀ : Phase) (c : Central D n x y) (v : ThreeOut s ω D x y p) :
    j₀.spare y p x ≠ j₀.src x y ∧ j₀.spare y p x ≠ j₀.dst x p := by
  cases j₀
  · exact ⟨c.distinct.symm,v.distinct y⟩
  · exact ⟨(v.distinct y).symm,(v.distinct x).symm⟩
  exact ⟨c.distinct,v.distinct x⟩

def step (x y : Site) (p : Point) (j₀ : Phase) := Equiv.swap (j₀.src x y) (j₀.dst x p)

theorem stable (j₀ : Phase) (h : z ∈ trio x y p) : j₀.step x y p z ∈ trio x y p :=
  swap_closed (j₀.membership ..).1 (j₀.membership ..).2.1 h

theorem outside (j₀ : Phase) (h : z ∉ trio x y p) : j₀.step x y p z = z :=
  Equiv.swap_apply_of_ne_of_ne (by rintro rfl;exact h (j₀.membership ..).1)
    (by rintro rfl;exact h (j₀.membership ..).2.1)

def Aligned (s : ℝ) (D : Finset Site) (x y : Site) (p : Point) (ω ξ : Sample) (j₀ : Phase) :=
  (∀ z, Room.port s ω D {x,y} z ↔ Room.port s ξ D {x,y} z) ∧
    ∀ z ∈ trio x y p, dest s ξ D {x,y} z = dest s ω D {x,y} (j₀.step x y p z)

theorem Aligned.triple (h : j₀.Aligned s D x y p ω ξ) (v : ThreeOut s ω D x y p) :
    ThreeOut s ξ D x y p := by
  have w (z) (m : z ∈ trio x y p) : Cross s ξ D {x,y} z :=
    ⟨(h.1 z).mp (v.at_mem m).1,by rw [h.2 z m];exact (v.at_mem (j₀.stable m)).2⟩
  exact ⟨v.nt,w _ (by simp [mem_trio]),w _ (by simp [mem_trio]),w _ (by simp [mem_trio])⟩

theorem repaired (v : Rebuilt L σ U s {x,y} P Q ω ξ F₀)
    (c : Central D n x y) (t : j₀.valid s D (owner L σ) n x y p ω)
    (i : Starts s ω D {x,y} (owner L σ) (j₀.src x y) P)
    (j : Starts s ω D {x,y} (owner L σ) (j₀.dst x p) Q)
    (l : U ⊆ L.labels) (b : ∀ z ∈ U, z ∈ band L n j₀.radius)
    (h : touch L σ U s {x,y} ω (j₀.spare y p x) →
      (j₀.spare y p x,j₀.spare y p x) ∈ F₀) :
    j₀.Aligned s D x y p ω ξ ∧ j₀.done s D (owner L σ) n x y p ξ := by
  obtain ⟨F,G,f,g,a,d,o⟩ := v.primary i j l b
  have w : j₀.Aligned s D x y p ω ξ := by
    refine ⟨v.ports,?_⟩
    intro z m
    rcases j₀.parts m with rfl|rfl|rfl
    · rw [step,Equiv.swap_apply_left,← f.end_eq,a,j.end_eq]
    · rw [step,Equiv.swap_apply_right,← g.end_eq,d,i.end_eq]
    obtain ⟨e₁,e₂⟩ := j₀.spare_ne c t.1
    obtain ⟨R,r⟩ := (t.1.at_mem m).1.start (owner L σ)
    obtain ⟨R',r',k,_⟩ := v.diagonal i r e₁ h
    rw [step,Equiv.swap_apply_of_ne_of_ne e₁ e₂,← r'.end_eq,k,r.end_eq]
  exact ⟨w,w.triple t.1,guard_rebuilt v t i j l b h f g o⟩

end Phase

end Passage
end Tube
end Account
end Room
end Trace
end Toth
