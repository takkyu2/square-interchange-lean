module

public import Toth.ThreePorts

/-! Encode the exterior steps used by a finite family of itineraries. -/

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

variable {Z Z' : Finset Point} {φ φ' : Point → Point} {T : Set Point} {B₀ : Set Point}
  {I : Type} [Fintype I] {R₀' : I → List Point} {W₀ : Point → Prop}

def reportsAt (s : ℝ) (D : Finset Site) (Z : Finset Point) (ω : Sample) (p q : Z) : Bool :=
  if p.val.1 ∉ D ∧ Valid ω p ∧ Hop s ω p q then true else false

theorem reportsAt_ext (s : ℝ) (D : Finset Site) (Z : Finset Point) :
    Exterior D (reportsAt s D Z) := by
  intro f
  constructor
  · have h : Measurable (reportsAt s D Z) := by
      apply Measurable.of_eval
      intro p
      apply Measurable.of_eval
      intro q
      simp only [reportsAt]
      have v : MeasurableSet {ω : Sample | p.val.1 ∉ D ∧ Valid ω p ∧ Hop s ω p q} :=
        (Measurable.and measurable_const ((measurableSet_setOfPred.mp (measurable_valid p)).and
          (measurable_hop s p q))).setOf
      exact Measurable.ite v measurable_const measurable_const
    exact h (measurableSet_singleton _)
  intro ω e ξ w
  change reportsAt s D Z ω = f at e
  subst f
  have sk : Skin s D ∅ ω ξ := by
    apply skin_of_outside
    intro i x h j l
    apply w
    intro u
    exact h (l.elim (fun a => a.symm ▸ (core_iff.mp u).1) (fun a => a.symm ▸ (core_iff.mp u).2))
  funext p q
  have a : (p.val.1 ∉ D ∧ Valid ξ p ∧ Hop s ξ p q) ↔
      (p.val.1 ∉ D ∧ Valid ω p ∧ Hop s ω p q) := by
    refine (and_congr_right fun h => ?_)
    rw [← sk.2.1 _ h]
    exact and_congr_right fun v => (sk.2.2 _ _ h v).symm
  simp only [reportsAt,a]

def journey (s : ℝ) (D : Finset Site) (C : Set Site) (B : Set Point)
    (φ : Point → Point) (ω : Sample) (p q : Point) :=
  if p.1 ∈ D then Room.port s ω D C (φ p) ∧ dest s ω D C (φ p) = q
  else p ∈ B ∧ q ∈ B ∧ Valid ω p ∧ Hop s ω p q

theorem step_unique (s : ℝ) (D : Finset Site) (C : Set Site) (B : Set Point)
    (φ : Point → Point) (ω : Sample) : Corridor.Unique (journey s D C B φ ω) := by
  intro p q r h v
  unfold journey at h v
  split at h <;> rename_i t
  · rw [ite_eq_left t] at v
    exact h.2.symm.trans v.2
  rw [ite_eq_right t] at v
  exact h.2.2.2.unique v.2.2.2

theorem step_outer (e : reportsAt s D Z ξ = reportsAt s D Z ω) (h : p.1 ∉ D)
    (t : journey s D C Z φ ω p q) : journey s D C Z φ' ξ p q := by
  rw [journey,ite_eq_right h] at t ⊢
  have a := congrFun (congrFun e ⟨p,t.1⟩) ⟨q,t.2.1⟩
  simp [reportsAt,h,t.2.2.1,t.2.2.2] at a
  exact ⟨t.1,t.2.1,a⟩

theorem step_mono {A₁ : Set Point} (h : B₀ ⊆ A₁) (t : journey s D C B₀ φ ω p q) :
    journey s D C A₁ φ ω p q := by
  unfold journey at *
  split_ifs at * with v
  · exact t
  exact ⟨h t.1,h t.2.1,t.2.2⟩

def Stable (x y : Site) (p : Point) (φ : Point → Point) :=
  (∀ z ∈ trio x y p, φ z ∈ trio x y p) ∧ ∀ z ∉ trio x y p, φ z = z

def advanceBy (j₀ : Phase) (x y : Site) (p : Point) (φ : Point → Point) :=
  j₀.step x y p ∘ φ

theorem Stable.advance (h : Stable x y p φ) (j₀ : Phase) : Stable x y p (advanceBy j₀ x y p φ) :=
  ⟨fun _ i => j₀.stable (h.1 _ i),fun z t => by rw [advanceBy,comp_apply,h.2 _ t,j₀.outside t]⟩

theorem initial_stable (x y : Site) (p : Point) : Stable x y p (Equiv.swap (base x) (base y)) :=
  ⟨fun _ i => swap_closed (by simp [mem_trio]) (by simp [mem_trio]) i,fun z t =>
    Equiv.swap_apply_of_ne_of_ne (by rintro rfl;exact t (by simp [mem_trio]))
      (by rintro rfl;exact t (by simp [mem_trio]))⟩

theorem step_aligned (h : Stable x y p φ) (a : ThreeOut s ω D x y p) (v : j₀.Aligned s D x y p ω ξ)
    (m : z ∈ trio x y p) (i : z.1 ∈ D) (r : journey s D {x,y} Z φ ω z q) :
    journey s D {x,y} Z (advanceBy j₀ x y p φ) ξ z q := by
  rw [journey,ite_eq_left i] at r ⊢
  unfold advanceBy
  rw [comp_apply,v.2 _ (j₀.stable (h.1 _ m)),Phase.step,Equiv.swap_apply_self]
  exact ⟨(v.1 _).mp (a.at_mem (j₀.stable (h.1 _ m))).1,r.2⟩

theorem relay_id (c : Central D n x y) (v : ThreeOut s ω D x y p) :
    advanceBy .outer x y p (advanceBy .middle x y p (advanceBy .inner x y p
      (Equiv.swap (base x) (base y)))) = id := by
  funext z
  have u := congrFun (Wiring.swap_relay (d := @id Point) c.distinct (v.distinct x)
    (v.distinct y)) z
  simp only [comp_apply,id_eq] at u
  simp only [advanceBy,Phase.step,Phase.src,Phase.dst,comp_apply,← u,Equiv.swap_apply_self,id_eq]

theorem step_plain (h : Stable x y p φ)
    (v : Turn s D {x,y} (j₀.src x y) (j₀.dst x p) ω ξ)
    (a : ThreeOut s ω D x y p) (e : reportsAt s D Z ξ = reportsAt s D Z ω)
    (r : journey s D {x,y} Z φ ω z q) :
    journey s D {x,y} Z (advanceBy j₀ x y p φ) ξ z q := by
  by_cases i : z.1 ∈ D
  · by_cases t : z ∈ trio x y p
    · exact step_aligned h a ⟨v.1,fun _ u => v.2 _ (a.at_mem u).1⟩ t i r
    rw [journey,ite_eq_left i,h.2 _ t] at r
    rw [journey,ite_eq_left i,advanceBy,comp_apply,h.2 _ t,j₀.outside t,v.2 _ r.1,
      show Equiv.swap (j₀.src x y) (j₀.dst x p) z = z from j₀.outside t]
    exact ⟨(v.1 _).mp r.1,r.2⟩
  exact step_outer e i r

end Passage
end Tube
end Account
end Room
end Trace
end Toth
