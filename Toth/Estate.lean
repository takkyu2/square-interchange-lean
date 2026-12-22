module

public import Toth.Quarters

/-! Index the rooms by a subset of a square lattice. -/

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
  {C : Set Site} {H W : Group} {p v : Score} {k : ℝ≥0∞} {d b : ℕ}

namespace Budgeting

open Shell
variable {m n i j t ℓ : ℕ} {x y : ℝ}

variable {ρ : Distances} {Y Z G : Group} {r : ℕ}


abbrev Labelling := Finset Site → Site

variable {f : Labelling}

def separation (x y : Site) := max (x.1-y.1).natAbs (x.2-y.2).natAbs

@[simp] theorem separation_self (x : Site) : separation x x = 0 := by simp [separation]

theorem separation_comm (x y : Site) : separation x y = separation y x := by
  unfold separation
  omega

theorem separation_triangle (x y z : Site) :
    separation x z ≤ separation x y + separation y z := by
  unfold separation
  omega

theorem separation_dist (x y z : Site) :
    Nat.dist (separation x y) (separation x z) ≤ separation y z := by
  have h := separation_triangle x y z
  have q := separation_triangle x z y
  rw [separation_comm z y] at q
  unfold Nat.dist
  omega

def spacing (f : Labelling) (A B : Finset Site) := separation (f A) (f B)

structure Labels (W : Group) (f : Labelling) : Prop where
  uniq : InjOn f W
  touches : ∀ A ∈ W, ∀ B ∈ W, ¬Disjoint (incident A) (incident B) → spacing f A B ≤ 1

theorem Labels.sub (h : Labels W f) (e : H ⊆ W) : Labels H f :=
  ⟨h.uniq.mono e,fun A a B b => h.touches A (e a) B (e b)⟩

theorem Labels.volume (h : Labels W f) (A : Finset Site) (r : ℕ) :
    (neighbourhood W (spacing f) A r).card ≤ (2*r+1)^2 := by
  rw [← square_card]
  refine Finset.card_le_card_of_injOn (fun B => f A - f B) ?_ ?_
  · intro B b
    have y := (neighbour.mp b).2
    simp only [spacing,separation] at y
    simp only [Finset.mem_coe,square,Finset.mem_product,Finset.mem_Icc,
      Prod.fst_sub,Prod.snd_sub]
    omega
  intro B b D u k
  exact h.uniq (neighbour_le b) (neighbour_le u) (sub_right_inj.mp k)

def campus (W : Group) (f : Labelling) (A : Finset Site) (m : ℕ) :=
  neighbourhood W (spacing f) A (100*m^1600)

theorem Base.surface (z : Base s m d) (k : Level m i r) (p : (i+3)*2 ≤ j) :
    (2*r+1)^2 ≤ m^j := by
  apply Nat.cast_le (α := ℝ) |>.mp
  simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  exact (((z.c2.mul k).add z.c1).pow 2).up (by omega)

theorem Labels.geography (h : Labels W f) (z : Base s m d) (A : Finset Site) :
    Geography (campus W f A m) (spacing f) m := by
  have l := h.sub (show campus W f A m ⊆ W from neighbour_le)
  refine ⟨fun _ _ => separation_self _,l.touches,fun _ _ _ _ _ _ => separation_dist ..,
    (h.volume ..).trans (z.surface ?_ (i := 1601) (by decide)),?_⟩
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    exact z.c100.mul (z.nPower 1600)
  intro B _
  exact (l.volume ..).trans (z.surface (z.nPower 20) (by decide))
end Budgeting
end Renewal
end Account
end Room
end Trace
end Toth
