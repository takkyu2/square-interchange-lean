module

public import Toth.FinalRates

/-! Padded neighbourhoods and the selection of usable levels. -/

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

open Real Filter

variable {s : ℝ} {D A B : Finset Site} {ω ζ ξ η : Sample} {X : Finset Edge}
  {C : Set Site} {H W W₀ : Group} {p v : Score} {k : ℝ≥0∞} {d b : ℕ}

namespace Budgeting

open Shell
variable {m n i j t ℓ : ℕ} {x y : ℝ}

abbrev Distances := Finset Site → Finset Site → ℕ

variable {ρ : Distances} {Y Z G : Group} {r : ℕ}


def neighbourhood (W : Group) (ρ : Distances) (A : Finset Site) (r : ℕ) :=
  W.filter fun B => ρ A B ≤ r

structure Geography (W : Group) (ρ : Distances) (m : ℕ) : Prop where
  self : ∀ A ∈ W, ρ A A = 0
  near : ∀ A ∈ W, ∀ B ∈ W, ¬Disjoint (incident A) (incident B) → ρ A B ≤ 1
  diff : ∀ A ∈ W, ∀ B ∈ W, ∀ D ∈ W, Nat.dist (ρ A B) (ρ A D) ≤ ρ B D
  size : W.card ≤ m^5000
  localSize : ∀ A ∈ W, (neighbourhood W ρ A (m^20)).card ≤ m^80

theorem neighbour :
    B ∈ neighbourhood W ρ A r ↔ B ∈ W ∧ ρ A B ≤ r := Finset.mem_filter

theorem neighbour_le : neighbourhood W ρ A r ⊆ W := Finset.filter_subset ..

theorem nested (W : Group) (ρ : Distances) (A : Finset Site) :
    Monotone (neighbourhood W ρ A) :=
  fun _ _ h _ w => neighbour.mpr ⟨(neighbour.mp w).1,(neighbour.mp w).2.trans h⟩

theorem Geography.padded (h : Geography W ρ m) (u : A ∈ W) (r : ℕ) :
    Padded W (neighbourhood W ρ A r) (neighbourhood W ρ A (r+1)) := by
  refine ⟨nested _ _ _ (Nat.le_succ _),neighbour_le,?_⟩
  intro B b e
  refine Finset.disjoint_left.mpr fun x k y => ?_
  obtain ⟨D,g,f⟩ := Finset.mem_biUnion.mp y
  obtain ⟨g,q⟩ := neighbour.mp g
  have a := (h.diff A u D g B b).trans (h.near D g B b fun w =>
    Finset.disjoint_left.mp w f k)
  unfold Nat.dist at a
  exact e (neighbour.mpr ⟨b,by omega⟩)

theorem Geography.quiet (h : Geography W ρ m) (u : A ∈ W)
    (k : (neighbourhood W ρ A t).card ≤ j)
    (sub : neighbourhood W ρ A t ⊆ W₀)
    (few : 2*(neighbourhood W ρ A t \ Y).card ≤ t)
    (g : ∀ᵐ ω ∂law s, v ω ≠ 0 → Bound s (barriers (neighbourhood W ρ A t)) n ω) :
    QuietArea s W W₀ Y A v n j t := by
  let N := neighbourhood W ρ A
  let I := (N t \ Y).image fun B => ρ A B - 1
  refine ⟨N,Finset.range t \ I,neighbour.mpr ⟨u,(h.self _ u).le⟩,neighbour_le,
    k,nested ..,Finset.sdiff_subset,?_,?_,sub,g⟩
  · have a := Finset.le_card_sdiff (t := Finset.range t) (s := I)
    have b : I.card ≤ (N t \ Y).card := Finset.card_image_le
    rw [Finset.card_range] at a
    change 2*(N t \ Y).card ≤ t at few
    omega
  intro l w
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp w
  refine ⟨h.padded u l,?_⟩
  intro B y z
  by_contra e
  have v' := neighbour.mp y
  have q : ¬ρ A B ≤ l := fun e => z (neighbour.mpr ⟨v'.1,e⟩)
  exact b (Finset.mem_image.mpr ⟨B,Finset.mem_sdiff.mpr
    ⟨nested _ _ _ (show l+1 ≤ t from Finset.mem_range.mp a) y,e⟩,by omega⟩)

def vicinity (Z : Group) (f : Finset Site → ℕ) (t l : ℕ) :=
  Z.filter fun B => Nat.dist (2*(l+1)) (f B) ≤ t

theorem vicinity_card (Z : Group) (f : Finset Site → ℕ) (t : ℕ) (I : Finset ℕ) :
    ∑ l ∈ I, (vicinity Z f t l).card ≤ Z.card*(2*t+1) := by
  have q (l : ℕ) : (vicinity Z f t l).card =
      ∑ B ∈ Z, if Nat.dist (2*(l+1)) (f B) ≤ t then 1 else 0 := by
    rw [Finset.sum_boole,Nat.cast_id];rfl
  simp_rw [q]
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum (g := fun _ => 2*t+1) ?_) (by simp)
  intro B _
  rw [Finset.sum_boole,Nat.cast_id]
  let F := I.filter fun l => Nat.dist (2*(l+1)) (f B) ≤ t
  have h : F.card ≤ (Finset.Icc (f B - t) (f B + t)).card := by
    refine Finset.card_le_card_of_injOn (fun l => 2*(l+1)) ?_ ?_
    · intro l w
      have a := (Finset.mem_filter.mp w).2
      simp only [Nat.dist] at a
      exact Finset.mem_Icc.mpr (by constructor <;> dsimp <;> omega)
    intro i _ j _ e
    dsimp at e
    omega
  rw [Nat.card_Icc] at h
  change F.card ≤ _
  omega


def strain (Z G : Group) (f : Finset Site → ℕ) (t l : ℕ) :=
  (vicinity Z f t l).card + t*((vicinity Z f 0 l).card + (vicinity G f t l).card)

def clear (Z G : Group) (f : Finset Site → ℕ) (t l : ℕ) :=
  2*strain Z G f t l < t

theorem blocked (Z G : Group) (f : Finset Site → ℕ) (ht : 0 < t) (I : Finset ℕ) :
    (I.filter fun l => ¬clear Z G f t l).card ≤ 8*Z.card+6*t*G.card := by
  let J := I.filter fun l => ¬clear Z G f t l
  have h : J.card*t ≤ ∑ l ∈ J, 2*strain Z G f t l := by
    have h (l) (g : l ∈ J) : t ≤ 2*strain Z G f t l :=
      not_lt.mp (Finset.mem_filter.mp g).2
    simpa using Finset.sum_le_sum h
  simp only [strain,← Finset.mul_sum,Finset.sum_add_distrib] at h
  have w := vicinity_card Z f t J
  have x := vicinity_card Z f 0 J
  have y := vicinity_card G f t J
  have o : 2*t+1 ≤ 3*t := by omega
  have e := w.trans (Nat.mul_le_mul_left _ o)
  have g := y.trans (Nat.mul_le_mul_left _ o)
  have k := Nat.mul_le_mul_left t (Nat.add_le_add x g)
  apply le_of_mul_le_mul_right _ ht
  change J.card*t ≤ _
  linarith


theorem Geography.clear_level (h : Geography W ρ m) (a : A ∈ W) (u : B ∈ W)
    (e : ρ A B = 2*(ℓ+1)) (c : clear (W \ Y) G (ρ A) t ℓ) :
    B ∈ Y ∧ 2*(neighbourhood W ρ B t \ Y).card ≤ t ∧
      Disjoint (neighbourhood W ρ B t) G := by
  unfold clear strain at c
  have z : (vicinity (W \ Y) (ρ A) 0 ℓ).card + (vicinity G (ρ A) t ℓ).card = 0 := by
    by_contra a
    have b := Nat.mul_le_mul_left t (show 1 ≤ (vicinity (W \ Y) (ρ A) 0 ℓ).card +
      (vicinity G (ρ A) t ℓ).card from Nat.one_le_iff_ne_zero.mpr a)
    omega
  refine ⟨?_,?_,Finset.disjoint_left.mpr ?_⟩
  · by_contra b
    have g : B ∈ vicinity (W \ Y) (ρ A) 0 ℓ :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨u,b⟩,by simp [e]⟩
    have := Finset.card_pos.mpr ⟨_,g⟩
    omega
  · have w : neighbourhood W ρ B t \ Y ⊆ vicinity (W \ Y) (ρ A) t ℓ := by
      intro D i
      obtain ⟨k,l⟩ := Finset.mem_sdiff.mp i
      obtain ⟨k,q⟩ := neighbour.mp k
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨k,l⟩,e ▸ (h.diff A a B u D k).trans q⟩
    have := Finset.card_le_card w
    omega
  intro D k p
  obtain ⟨k,q⟩ := neighbour.mp k
  have i : D ∈ vicinity G (ρ A) t ℓ :=
    Finset.mem_filter.mpr ⟨p,e ▸ (h.diff A a B u D k).trans q⟩
  have := Finset.card_pos.mpr ⟨_,i⟩
  omega

end Budgeting
end Renewal
end Account
end Room
end Trace
end Toth
