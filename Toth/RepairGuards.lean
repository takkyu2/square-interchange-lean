module

public import Toth.RebuildLines

/-! The first and last affected points preserve the two separate guards of the relay. -/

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

def SwitchedAt (D : Finset Site) (lab : Site → Site) (n r : ℕ) (Q F G : Route) :=
  (∃ u v z t, Q.letters = u ++ z::t ∧ Close D lab n r z ∧ F.letters = v ++ t) ∧
  ∃ u v z t, Q.letters = u ++ z::t ∧ Close D lab n r z ∧ G.letters = u ++ z::v

theorem band_close (l : U ⊆ L.labels) (b : ∀ z ∈ U, z ∈ band L n r)
    (h : patch L σ U z) : Close D (owner L σ) n r z :=
  in_band (l (affected_le h)) (b _ (affected_le h))

theorem Rebuilt.primary (v : Rebuilt L σ U s C P Q ω ξ F₀)
    (i : Starts s ω D C (owner L σ) p P) (j : Starts s ω D C (owner L σ) q Q)
    (l : U ⊆ L.labels) (b₀ : ∀ z ∈ U, z ∈ band L n r) :
    ∃ F G, Starts s ξ D C (owner L σ) p F ∧ Starts s ξ D C (owner L σ) q G ∧
      F.terminal = Q.terminal ∧ G.terminal = P.terminal ∧
      SwitchedAt D (owner L σ) n r Q F G := by
  obtain ⟨p₁,q₁,u,b,c,r₁,t₁,o₁,o₂,_,h₁,d₁,d₂,d₃,d₄,H⟩ := v.main
  obtain ⟨⟨v',a'⟩,w',b',_⟩ : Permit (patch L σ U) (routes s ξ D C (owner L σ)) b (Ear.tip Q t₁) ∧
    Detour (unit (owner L σ)) (patch L σ U) (routes s ξ D C (owner L σ)) c
      (Ear.tip P r₁) (unit (owner L σ) b) := H
  let F : Route := ⟨u ++ ((b::v') ++ t₁),Q.terminal⟩
  let G : Route := ⟨q₁ ++ ((c::w') ++ r₁),P.terminal⟩
  refine ⟨F,G,⟨(v.ports _).mp i.1,a'.glue d₄ d₁,?_⟩,⟨(v.ports _).mp j.1,b'.glue d₃ d₂,?_⟩,
    rfl,rfl,?_,?_⟩
  · change source (u ++ ((b::v') ++ t₁)) _ = _
    rw [source_append]
    exact h₁.trans i.2.2
  · change source (q₁ ++ ((c::w') ++ r₁)) _ = _
    rw [source_append]
    exact o₂.inlet.symm.trans j.2.2
  · obtain ⟨t,d,e,h⟩ := o₂.ends
    exact ⟨t,u ++ (b::v'),d,t₁,e,band_close l b₀ h,(List.append_assoc ..).symm⟩
  obtain ⟨t,e⟩ := o₂.begins
  exact ⟨q₁,w'++r₁,c,t,e,band_close l b₀ o₂.atHead,rfl⟩

namespace Phase

variable {j₀ : Phase}

theorem guard_rebuilt (v : Rebuilt L σ U s {x,y} P Q ω ξ F₀)
    (t₀ : j₀.valid s D (owner L σ) n x y p ω)
    (i : Starts s ω D {x,y} (owner L σ) (j₀.src x y) P)
    (j : Starts s ω D {x,y} (owner L σ) (j₀.dst x p) Q)
    (l : U ⊆ L.labels) (b : ∀ z ∈ U, z ∈ band L n j₀.radius)
    (h : touch L σ U s {x,y} ω (j₀.spare y p x) →
      (j₀.spare y p x,j₀.spare y p x) ∈ F₀)
    (a : Starts s ξ D {x,y} (owner L σ) (j₀.src x y) F)
    (d : Starts s ξ D {x,y} (owner L σ) (j₀.dst x p) G)
    (o : SwitchedAt D (owner L σ) n j₀.radius Q F G) :
    j₀.guardOut s D (owner L σ) n x y p ξ := by
  obtain ⟨t,m⟩ := t₀
  obtain ⟨⟨u,w,z,e,k,y₀,h₁⟩,u',w',z',e',k',y₁,h₂⟩ := o
  cases j₀ with
  | inner =>
    obtain ⟨R,q,h⟩ := m
    obtain rfl := j.unique q
    refine ⟨⟨_,a,?_⟩,_,d,?_⟩
    · rw [h₁]
      exact h.2.2.stays k y₀ w
    rw [h₂]
    exact h.2.1.stays k' (y₁.enlarge (by decide)) _
  | middle =>
    obtain ⟨_,R,r,h₀⟩ := m
    obtain ⟨R',f,_,o⟩ := v.diagonal i r (t.distinct y).symm h
    refine ⟨_,f,Front.whole ?_⟩
    rcases o with rfl|⟨a',c,v',z'',o,b',k⟩
    · exact h₀
    rw [k]
    exact h₀.stays o (band_close l b b') _
  | outer =>
    exact notices_mem.mpr ⟨t.nt,_,d,y₁.near (by simp [h₂])⟩

end Phase

end Passage
end Tube
end Account
end Room
end Trace
end Toth
