module

public import Toth.VisitOrder
public import Toth.OpenCells
public import Toth.ClosedCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! How the uniformity condition controls all admissible modification squares at once. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit


variable {m i : ℕ} {J D U C : Finset Site} {k : Site → ℝ}

def covered (m i : ℕ) (D : Finset Site) :=
  ∃ U ⊆ cell i, 192*U.card ≤ 2^i ∧ cell (m+i) ∩ D ⊆ U.biUnion (box m)

structure Spread (m i : ℕ) (J : Finset Site) : Prop where
  member : J ⊆ cell (m+i)
  lower : dense J m i
  upper : ∀ u ∈ cell i, 2*(cell i).card*(J ∩ box m u).card ≤ 3*J.card

theorem Spread.small (h : Spread m i J) (hd : covered m i D) : small J i D := by
  obtain ⟨U,hU,hn,hD⟩ := hd
  have sub : J ∩ D ⊆ U.biUnion (fun u => J ∩ box m u) := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
    obtain ⟨u,hu,hx⟩ := mem_biUnion.mp (hD (Finset.mem_inter.mpr ⟨h.member a,b⟩))
    exact mem_biUnion.mpr ⟨u,hu,Finset.mem_inter.mpr ⟨a,hx⟩⟩
  have a := (Finset.card_le_card sub).trans card_biUnion_le
  have b := Nat.mul_le_mul_left (2*(cell i).card) a
  rw [Finset.mul_sum] at b
  have c := b.trans (Finset.sum_le_sum fun u hu => h.upper _ (hU hu))
  rw [Finset.sum_const,smul_eq_mul,cell_card,mul_comm 2 i,pow_mul] at c
  have t := Nat.mul_le_mul_right J.card hn
  unfold Bands.small
  apply (Nat.mul_le_mul_left_iff (by positivity : 0 < 2^i)).mp
  linarith only [c,t]

theorem vol_mul (m i : ℕ) : vol (m+i) = vol m*vol i := by
  rw [vol,vol,vol,mul_add,pow_add]

theorem spread (hJ : J ⊆ cell (m+i)) (hk : balanced i k)
    (he : (cell i).expect k = J.card/vol (m+i))
    (hu : ∀ u ∈ cell i, k u = (J ∩ box m u).card/vol m) : Spread m i J := by
  have hm := vol_pos m
  have hi := vol_pos i
  have g (u) (hv : u ∈ cell i) :
      J.card < 2*(cell i).card*(J ∩ box m u).card ∧
      2*(cell i).card*(J ∩ box m u).card ≤ 3*J.card := by
    have a := abs_lt.mp (hk _ hv)
    rw [he,hu u hv,vol_mul] at a
    obtain ⟨a,b⟩ := a
    field_simp at a b
    have p : (J.card:ℝ) < 2*(cell i).card*((J ∩ box m u).card:ℝ) := by
      rw [cell_vol]; linarith
    have q : 2*(cell i).card*((J ∩ box m u).card:ℝ) ≤ 3*(J.card:ℝ) := by
      rw [cell_vol]; linarith
    exact ⟨by exact_mod_cast p,by exact_mod_cast q⟩
  exact ⟨hJ,fun u v => (g _ v).1,fun u v => (g _ v).2⟩

theorem cycle_spread (h : balanced i (fun u => weightC (box m u) C)) :
    Spread m i (C ∩ cell (m+i)) := by
  refine spread Finset.inter_subset_right h ?_ ?_
  · have e : weightC (cell (m+i)) C = (cell i).expect fun u => weightC (box m u) C :=
      matrix m i _
    rw [← e,weight_eq,cell_vol]
    rfl
  intro u hu
  have e : C ∩ cell (m+i) ∩ box m u = C ∩ box m u := by
    rw [Finset.inter_assoc,Finset.inter_eq_right.mpr (inside hu)]
  rw [e,weight_eq,box,slide_card,cell_vol]
  rfl

def crew (s : ℝ) (a : Site) (I : Finset Site) (w : World) :=
  I.filter fun x => starts s a x w

theorem crew_card (s : ℝ) (a : Site) (I : Finset Site) (w : World) :
    share s I a w = (crew s a I w).card / (I.card:ℝ) := by
  rw [share,expect_eq_sum_div_card,Finset.sum_boole,crew]

theorem arc_spread {s : ℝ} {a : Site} {w : World}
    (h : balanced i (fun u => share s (box m u) a w)) :
    Spread m i (crew s a (cell (m+i)) w) := by
  refine spread (filter_subset ..) h ?_ ?_
  · have e : share s (cell (m+i)) a w = (cell i).expect fun u => share s (box m u) a w :=
      matrix m i _
    rw [← e,crew_card,cell_vol]
  intro u hu
  have e : crew s a (cell (m+i)) w ∩ box m u = crew s a (box m u) w := by
    ext x
    by_cases hx : x ∈ box m u
    · simp [crew,hx,inside hu hx]
    simp [crew,hx]
  rw [e,crew_card,box,slide_card,cell_vol]
end Bands
end Marks
end Toth
