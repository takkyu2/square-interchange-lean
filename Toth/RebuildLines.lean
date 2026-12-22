module

public import Toth.ExtraLines

/-! Reassemble the routes carried by supplementary channels. -/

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

structure Rebuilt (L : Lattice k D) (σ : Site → Fin (k+1)) (U : Finset Site)
    (s : ℝ) (C : Set Site) (P Q : Route) (ω ξ : Sample) (F₀ : Finset (Point × Point)) : Prop where
  ports : ∀ z, Room.port s ω D C z ↔ Room.port s ξ D C z
  same : ∀ z, z ∉ P.letters → ¬patch L σ U z →
    routes s ξ D C (owner L σ) z = routes s ω D C (owner L σ) z
  main : Pieces (owner L σ) (patch L σ U) (routes s ξ D C (owner L σ)) P Q true
  other : Supplied L σ U s C ω ξ F₀

theorem supply_rebuilt (i : Starts s ω D C (owner L σ) p P)
    (j : Starts s ω D C (owner L σ) q Q) (ne : p ≠ q) (l : U ⊆ L.labels)
    (f : Corridor.Partial (extra L σ U s C ω p q) F₀)
    (o : ∀ ξ, Rebuilt L σ U s C P Q ω ξ F₀ → ξ ∈ Y) :
    Supplies (Bool ⊕ Fin F₀.card) L σ g s C U P Q true Y ω := by
  apply supply_extra i j ne f
  intro η e a ξ v m w
  have k := count_gates (e.compose (reported_outer v.1)) C
  refine o ξ ⟨fun z => by rw [← mem_gates,← mem_gates,k],?_,?_,w⟩
  · intro z hz h
    simpa only [recordsAt,read_map] using
      (v.2.2.2 z hz).trans (a.map (mt (affected_iff l).mpr h) D C)
  simpa only [readout,recordsAt,read_map] using m

namespace Rebuilt

variable (v : Rebuilt L σ U s C P Q ω ξ F₀)
include v

theorem along (i : Starts s ω D C (owner L σ) p P)
    (j : Starts s ω D C (owner L σ) q R) (e : q ≠ p)
    (a : u.Sublist R.letters) (b : Free (patch L σ U) u) :
    ∀ z ∈ u, routes s ξ D C (owner L σ) z = routes s ω D C (owner L σ) z :=
  fun z hz => v.same z
    (List.disjoint_left.mp (j.2.1.disjoint i.2.1 (j.ne i e)) (a.subset hz)) (b z hz)

theorem fixed (i : Starts s ω D C (owner L σ) p P)
    (j : Starts s ω D C (owner L σ) q R) (e : q ≠ p) (b : ¬touch L σ U s C ω q) :
    Starts s ξ D C (owner L σ) q R :=
  ⟨(v.ports _).mp j.1,Links.change j.2.1 (v.along i j e (.refl _) (by
    by_contra h
    exact b ⟨j.1,_,j,h⟩)),j.2.2⟩

theorem splice (i : Starts s ω D C (owner L σ) p P)
    (h : (q,z) ∈ F₀) (c : touch L σ U s C ω q) (d : touch L σ U s C ω z)
    (e : q ≠ p) (f : z ≠ p) :
    ∃ l, Starts s ξ D C (owner L σ) q ⟨c.pick.pre ++ l,d.pick.route.terminal⟩ := by
  have m := v.other (q,z) h c d
  simp only [readout,recordsAt,read_map] at m
  obtain ⟨t,b⟩ := m
  have a := (c.pick.cut.left c.pick.run.2.1).change
    (v.along i c.pick.run e c.pick.cut.sub.1 c.pick.clear)
  have r := (d.pick.cut.foot d.pick.run.2.1).change
    (v.along i d.pick.run f d.pick.cut.sub.2 d.pick.cut.clear)
  refine ⟨(c.pick.head::t) ++ d.pick.post,(v.ports q).mp c.1,b.glue r a,?_⟩
  change source (c.pick.pre ++ _) _ = _
  rw [source_append]
  exact c.pick.cut.inlet.symm.trans c.pick.run.2.2

theorem connects (i : Starts s ω D C (owner L σ) p P)
    (h : z₀ ∈ F₀) (c : extra L σ U s C ω p q z₀.1) (d : extra L σ U s C ω p q z₀.2) :
    Room.port s ξ D C z₀.1 ∧ dest s ξ D C z₀.1 = dest s ω D C z₀.2 := by
  obtain ⟨_,w⟩ := v.splice i h c.1 d.1 c.2.1 d.2.1
  exact ⟨w.1,w.end_eq.symm.trans d.1.pick.run.end_eq⟩

theorem diagonal (i : Starts s ω D C (owner L σ) p P)
    (j : Starts s ω D C (owner L σ) q R) (e : q ≠ p)
    (u : touch L σ U s C ω q → (q,q) ∈ F₀) :
    ∃ R', Starts s ξ D C (owner L σ) q R' ∧ R'.terminal = R.terminal ∧
      (R' = R ∨ ∃ b c d z, R.letters = b ++ z::c ∧ patch L σ U z ∧ R'.letters = b ++ d) := by
  by_cases h : touch L σ U s C ω q
  · obtain ⟨l,w⟩ := v.splice i (u h) h h e e
    obtain ⟨r,m⟩ := h.pick.cut.begins
    obtain rfl := j.unique h.pick.run
    exact ⟨_,w,rfl,.inr ⟨_,r,_,_,m,h.pick.cut.atHead,rfl⟩⟩
  exact ⟨_,v.fixed i j e h,rfl,.inl rfl⟩

end Rebuilt

end Passage
end Tube
end Account
end Room
end Trace
end Toth
