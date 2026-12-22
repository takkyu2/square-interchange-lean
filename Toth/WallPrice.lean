module

public import Toth.Release

/-! Conditional price of an actual switch, with the entire table of other destinations held fixed. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

open Slots Slots.Cuts MeasureTheory
open scoped ENNReal

variable {s : ℝ} {ω ζ : Sample} {A : Finset Site} {C : Set Site}
  {P : Finset Point} {d : ℕ} {K : ℝ≥0∞}

theorem onBoard (x : A) : (Sum.inl x : Deck A P) ∉ exits A P := by simp [mem_exits]

def joined (A : Finset Site) (x y : A) :=
  ∃ e : core A, (e.val.1 = x.val ∧ tip e.val = y.val) ∨
    (e.val.1 = y.val ∧ tip e.val = x.val)

def Short (A : Finset Site) (d : ℕ) :=
  ∀ x y : A, ∃ n ≤ d, Along (joined A) x y n

theorem contact_allowed {x y : A} (h : joined A x y) (P : Finset Point) :
    Allowed (contact A P) (.inl x) (.inl y) := by
  obtain ⟨e,m|m⟩ := h
  · have a : (contact A P e).1 = .inl x := congrArg Sum.inl (Subtype.ext m.1)
    have b : (contact A P e).2 = .inl y := congrArg Sum.inl (Subtype.ext m.2)
    exact ⟨e,by rw [a,b]⟩
  have a : (contact A P e).1 = .inl y := congrArg Sum.inl (Subtype.ext m.1)
  have b : (contact A P e).2 = .inl x := congrArg Sum.inl (Subtype.ext m.2)
  exact ⟨e,by rw [a,b];exact @Equiv.swap_comm _ (fun a b => propDecidable (a=b)) _ _⟩

theorem Short.net (h : Short A d) (P : Finset Point) :
    Network (contact A P) (exits A P) d := by
  refine ⟨fun e => ⟨onBoard _,onBoard _⟩,?_⟩
  rintro (x|x) hx (y|y) hy
  · obtain ⟨n,hn,w⟩ := h x y
    refine ⟨n,hn,?_⟩
    clear hx hy
    induction w with
    | refl => exact .refl _
    | more a l ih => exact .more (contact_allowed a P) (ih (by omega))
  all_goals simp [mem_exits] at *

def realizesMap (s : ℝ) (A : Finset Site) (ω : Sample) (C : Set Site)
    (z : Board s A ω C → Board s A ω C) (f : Point → Point) :=
  ∀ p : ↥(gates s ω A C), ∃ q, z (.inr p) = .inr q ∧ f p.val = mirror q.val

def reports (s : ℝ) (A : Finset Site) (ω : Sample) (C : Set Site) (f : Point → Point)
    (ζ : Sample) :=
  ∀ p ∈ gates s ω A C, dest s (replace (core A) ω ζ) A C p = f p

theorem reports.produces {f : Point → Point} (h : reports s A ω C f ζ) :
    ∃ z, realizesMap s A ω C z f := by
  have a (p : ↥(gates s ω A C)) : mirror (f p.val) ∈ gates s ω A C := by
    rw [← h p.val p.property]
    have d := same_gates A s ω ζ C
    exact d.ge (mem_gates.mpr (mem_gates.mp (d.le p.property)).destination.1)
  let z : Board s A ω C → Board s A ω C := fun u =>
    match u with
    | .inl x => .inl x
    | .inr p => .inr ⟨_,a p⟩
  exact ⟨z,fun p => ⟨⟨_,a p⟩,rfl,(mirror_mirror _).symm⟩⟩

theorem realizesMap.swapped {z f} (h : realizesMap s A ω C z f) (x y : ↥(gates s ω A C)) :
    realizesMap s A ω C
      (z ∘ @Equiv.swap (Board s A ω C) (fun a b => propDecidable (a=b)) (.inr x) (.inr y))
      (f ∘ Equiv.swap x.val y.val) := by
  intro p
  simp only [Function.comp_apply,Equiv.swap_apply_def,Sum.inr.injEq,
    Subtype.val_inj]
  split_ifs <;> exact h _

theorem realizesMap.agrees {z f} (a : Distinct ω) (b : Distinct (replace (core A) ω ζ))
    (h : realizesMap s A ω C z f) :
    reports s A ω C f ζ ↔
      agreement (contact A (gates s ω A C)) (release C) (rows s A ω)
        (ribbon s A ω C) z (inside s A ω ζ) := by
  have e (p) : p ∈ gates s ω A C ↔ port s (replace (core A) ω ζ) A C p := by
    rw [same_gates A s ω ζ C,mem_gates]
  constructor
  · intro g x hx
    obtain ⟨p,rfl⟩ := mem_exits.mp hx
    obtain ⟨q,u,v⟩ := h p
    rw [u]
    exact (dest_realized (actual a b C s) e p q).mpr ((g p p.property).trans v)
  intro g x hx
  let p := (⟨x,hx⟩ : ↥(gates s ω A C))
  obtain ⟨q,u,v⟩ := h p
  have k := g (.inr p) (mem_exits.mpr ⟨_,rfl⟩)
  rw [u] at k
  exact ((dest_realized (actual a b C s) e p q).mp k).trans v.symm


def Fair (s : ℝ) (ω : Sample) (A : Finset Site) :=
  Distinct ω ∧ ∀ᵐ ζ ∂law s, Distinct (replace (core A) ω ζ)

theorem fair (s : ℝ) (A : Finset Site) : ∀ᵐ ω ∂law s, Fair s ω A :=
  (Reversal.no_ties s).and (Measure.ae_ae_of_ae_prod
    ((measure_replace s (core A)).quasiMeasurePreserving.ae (Reversal.no_ties s)))

structure Priced (s : ℝ) (A : Finset Site) (ω : Sample) (C : Set Site)
    (d : ℕ) (K : ℝ≥0∞) : Prop where
  short : Short A d
  capacity : (gates s ω A C).card + 1 < A.card
  large : 1 ≤ K
  charged : ∀ j : Row s A ω, Within (core A) (Board s A ω C) (rates (windows s A ω) j) d K

theorem Priced.size (h : Priced s A ω C d K) :
    2 * (ribbon s A ω C).card + 1 < Fintype.card (Board s A ω C) := by
  simp only [ribbon,exits_card,Board,Deck,Fintype.card_sum,Fintype.card_coe]
  have := h.capacity
  omega

theorem Priced.bound (h : Priced s A ω C d K) (a : Fair s ω A)
    {x y : Point} (hx : x ∈ gates s ω A C) (hy : y ∈ gates s ω A C) (f : Point → Point) :
    law s {ζ | reports s A ω C f ζ} ≤ K^2 *
      law s {ζ | reports s A ω C (f ∘ Equiv.swap x y) ζ} := by
  by_cases b : ∃ ζ, reports s A ω C f ζ
  · obtain ⟨ζ,u⟩ := b
    obtain ⟨z,v⟩ := u.produces
    have c := pulses a.1 A C s
    let X := (⟨x,hx⟩ : ↥(gates s ω A C))
    let Y := (⟨y,hy⟩ : ↥(gates s ω A C))
    obtain ⟨i,mi,hi⟩ := c (.inr X) (mem_exits.mpr ⟨_,rfl⟩)
    obtain ⟨j,mj,hj⟩ := c (.inr Y) (mem_exits.mpr ⟨_,rfl⟩)
    have w := (divisions s A ω).switch c (h.short.net _) (up_nodup ..) hi hj mi mj h.size
      (h.charged i) (h.charged j) h.large z
    refine le_trans (measure_congr ?_).le (w.trans (mul_le_mul_of_nonneg_left
      (measure_congr ?_).le bot_le))
    · filter_upwards [a.2] with ξ k
      exact v.agrees a.1 k
    filter_upwards [a.2] with ξ k
    exact ((v.swapped X Y).agrees a.1 k).symm
  push Not at b
  simp [b]


end Room
end Trace
end Toth
