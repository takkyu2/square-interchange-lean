module

public import Toth.RoomEntries

/-! Add all supplementary channels to the two distinguished channels. -/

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

abbrev touch (L : Lattice k D) (σ : Site → Fin (k+1)) (U : Finset Site)
    (s : ℝ) (C : Set Site) (ω : Sample) :=
  ChangedRoom D (owner L σ) (precinct L σ U) s C ω

abbrev patch (L : Lattice k D) (σ : Site → Fin (k+1)) (U : Finset Site) :=
  Target.affected (precinct L σ U) (owner L σ)

abbrev readout (L : Lattice k D) (σ : Site → Fin (k+1)) (s : ℝ) (C : Set Site) (ξ : Sample) :=
  mapOf D C (recordsAt L σ s C ξ)

def extra (L : Lattice k D) (σ : Site → Fin (k+1)) (U : Finset Site)
    (s : ℝ) (C : Set Site) (ω : Sample) (p q : Point) (z : Point) :=
  touch L σ U s C ω z ∧ z ≠ p ∧ z ≠ q

def Supplied (L : Lattice k D) (σ : Site → Fin (k+1)) (U : Finset Site)
    (s : ℝ) (C : Set Site) (ω ξ : Sample) (F₀ : Finset (Point × Point)) :=
  ∀ z ∈ F₀, ∀ (c : touch L σ U s C ω z.1) (d : touch L σ U s C ω z.2),
    Permit (patch L σ U) (readout L σ s C ξ) c.pick.head (Ear.tip d.pick.route d.pick.post)

theorem combine_inj {I J : Type} {f : I → Point} {v : J → Point}
    (i : Injective f) (u : Injective v) (e : ∀ j k, v j ≠ f k) :
    Injective (Sum.elim f v) := by
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (i h)
  · exact (e b a h.symm).elim
  · exact (e a b h).elim
  exact congrArg Sum.inr (u h)

theorem supply_extra (i : Starts s ω D C (owner L σ) p P)
    (j : Starts s ω D C (owner L σ) q Q) (ne : p ≠ q)
    (f : Corridor.Partial (extra L σ U s C ω p q) F₀)
    (o : ∀ η, OuterEq D s ω η →
      Untouched (owner L σ) U (recordsAt L σ s C ω) (recordsAt L σ s C η) →
      ∀ ξ, Acts L σ g s C P Q true η ξ →
        Pieces (owner L σ) (patch L σ U) (readout L σ s C ξ) P Q true →
        Supplied L σ U s C ω ξ F₀ → ξ ∈ Y) :
    Supplies (Bool ⊕ Fin F₀.card) L σ g s C U P Q true Y ω := by
  intro l r x m t y a b
  let e := F₀.equivFin.symm
  have w := Target.requested whole_precinct i j ne a b true
  have v (z) := f.1 _ (e z).property
  let c (z) := (v z).1.1.pick
  let d (z) := (v z).2.1.pick
  have ci : Injective (fun z => (c z).head) := by
    intro z z' r
    by_contra hn
    exact (c z).pair (c z').cut (c z').run (fun h => hn (e.injective
      (Subtype.ext (f.2.1 (e z).property (e z').property h)))) r
  have di : Injective (fun z => (d z).finish) := by
    intro z z' r
    by_contra hn
    exact (d z).distinct whole_precinct (d z').cut (d z').run (fun h => hn (e.injective
      (Subtype.ext (f.2.2 (e z).property (e z').property h)))) r
  refine ⟨Sum.elim (Target.two x y) (fun z => (c z).head),
    Sum.elim (Target.reverseAt true (Ear.tip P r) (Ear.tip Q t)) (fun z => (d z).finish),
    fun _ => unit (owner L σ) x,⟨?_,?_,combine_inj w.inj ci ?_,combine_inj w.ends di ?_⟩,
    fun _ => affected_le a.atHead,?_⟩
  · rintro (z|z)
    · exact w.key _
    exact (c z).entry_key whole_precinct
  · rintro (z|z)
    · exact w.endKey _
    exact ((d z).exit_key whole_precinct).1
  · rintro z (_|_)
    · exact (c z).pair a i (v z).1.2.1
    exact (c z).pair b j (v z).1.2.2
  · rintro z (_|_)
    · exact (d z).distinct whole_precinct b j (v z).2.2.2
    exact (d z).distinct whole_precinct a i (v z).2.2.1
  intro η h
  refine ⟨⟨h.visible,h.outer,h.border,h.exterior,fun z => h.done (.inl z)⟩,?_⟩
  intro ξ v₀ u₀ r₀
  apply o η h.outer h.exterior ξ v₀ r₀
  intro z hz
  obtain ⟨n,hn⟩ := e.surjective ⟨z,hz⟩
  have z' : (e n).val = z := congrArg Subtype.val hn
  subst z
  intro c₀ d₀
  have g₀ := h.done (.inr n)
  simp only [Sum.elim_inr,((d n).exit_key whole_precinct).2] at g₀
  obtain ⟨t₀,⟨r₁,u₁⟩,_⟩ := g₀
  exact ⟨t₀,r₁.change (fun z hz => u₀ _ (u₁ z hz)),u₁⟩

end Passage
end Tube
end Account
end Room
end Trace
end Toth
