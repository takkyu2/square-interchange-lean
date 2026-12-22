module

public import Toth.CoarseTour

/-! Uniform rooted shape inventory and its price, independent of the size of the observation window. -/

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
namespace Garden

open Budgeting Layout

variable {V I B H G A F Z U : Finset Site} {x y z p q : Site}
  {r w d l k K i n b : ℕ} {ρ : Site → ℕ} {T : Site → Finset Site}

variable {g : Gauge} {f : Signal} {S : Finset Site}

def origins (V : Finset Site) (w : ℕ) (x : Site) (n : ℕ) :=
  ((disk V x (3*reach w)).biUnion (fun y => visits V (3*reach w) y (2*n))).filter
    (fun I => I.card ≤ n)

def shapes (V : Finset Site) (w : ℕ) (x : Site) (n : ℕ) :=
  (origins V w x n).biUnion fun I => ((I.image (tile w)).powerset).image (Prod.mk I)

def letters (w : ℕ) := (2*(3*reach w)+1)^2

def alphabet (w : ℕ) := letters w ^ 3 * 2

theorem letters_ge (w : ℕ) : 1 ≤ letters w := by
  unfold letters
  exact Nat.one_le_pow _ _ (by omega)

theorem origins_size (V : Finset Site) (w : ℕ) (x : Site) (n : ℕ) :
    (origins V w x n).card ≤ letters w ^ (2*n+1) := by
  rw [pow_succ']
  refine (Finset.card_filter_le ..).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (fun y _ => visits_size V (3*reach w) (2*n) y)).trans ?_))
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (disk_size ..)

theorem shapes_size (V : Finset Site) (w : ℕ) (x : Site) (a : 0 < n) :
    (shapes V w x n).card ≤ alphabet w ^ n := by
  rw [alphabet,mul_pow,← pow_mul]
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ => 2^n) ?_).trans ?_)
  · intro I h
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by decide) (Finset.card_image_le.trans (Finset.mem_filter.mp h).2)
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((origins_size ..).trans
    (Nat.pow_le_pow_right (letters_ge _) (by omega)))

theorem repair.listed (a : repair g V f z I B) (r : Regular g)
    (t : x ∈ region g V I B) (l : I.card ≤ n) : (I,B) ∈ shapes V g.w x n := by
  obtain ⟨y,u,e⟩ := a.near r t
  have v := (Complete.toCandidate a).sub u
  have o : I ∈ origins V g.w x n :=
    Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨y,disk_iff.mpr ⟨v,e.trans (by omega)⟩,
      (a.extend r).tour v u l⟩,l⟩
  exact Finset.mem_biUnion.mpr ⟨_,o,Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr
    (a.cells r))⟩

theorem repair.positive (a : repair g V f z I B) (r : Regular g) : 0 < I.card := by
  obtain ⟨y,t,_⟩ := a.near r (Complete.toCandidate a).connected.here
  exact Finset.card_pos.mpr ⟨_,t⟩

def allowance (g : Gauge) (n : ℕ) := 102401*g.l^2*n/g.b

theorem repair.extent_le (a : repair g V f z I B) (r : Regular g) (v : mass (rateAt g f) I ≤ n) :
    extent g.w I B ≤ allowance g n := by
  rw [allowance,Nat.le_div_iff_mul_le r.start,mul_comm]
  exact (a.size r).trans (Nat.mul_le_mul_left _ v)

theorem repair.rooted (a : repair g V f z I B) (r : Regular g) (v : mass (rateAt g f) I ≤ n)
    (t : x ∈ region g V I B) : (I,B) ∈ shapes V g.w x (allowance g n) :=
  a.listed r t (le_trans (Nat.le_add_right I.card _) (a.extent_le r v))

end Garden
end Renewal
end Account
end Room
end Trace
end Toth
