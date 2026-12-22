module

public import Toth.Load

/-! The sum of the numbers of whole periods over all incoming paths is at most the volume. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

open Wiring

variable {I : Type*} {s : ℝ} {ω : Sample} {D : Finset Site} {U C W : Set Site}
  {p q r z : Point} {x y : Site} {P Q : Route} {l m : List Point} {c : Site → I}

open Pace

def roll (s : ℝ) (ω : Sample) (D : Finset Site) (C : Set Site) (p : Point) :=
  D.filter fun x => port s ω D C p ∧ ∃ l, Trail s ω D C p (dest s ω D C p) l ∧ base x ∈ l

theorem total_laps (s : ℝ) (ω : Sample) (D : Finset Site) (C : Set Site) (F : Finset Point) :
    ∑ p ∈ F, (roll s ω D C p).card ≤ D.card := by
  have a : (F:Set Point).PairwiseDisjoint (roll s ω D C) := by
    intro p _ q _ h
    refine Finset.disjoint_left.mpr ?_
    intro x hx ix
    obtain ⟨_,a,l,t,w⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,b,m,u,v⟩ := Finset.mem_filter.mp ix
    exact h (dest_inj _ _ _ _ a b (t.common a.stop u b.stop w v))
  rw [← Finset.card_biUnion a]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨_,_,i⟩ := Finset.mem_biUnion.mp hx
  exact (Finset.mem_filter.mp i).1

theorem Trail.roll_le (t : Trail s ω D C p q l) (h : ¬free D C q) (a : port s ω D C p) :
    laps l ≤ (roll s ω D C p).card := by
  rw [laps_eq,← List.toFinset_card_of_nodup ((t.nodup h).filter _)]
  apply le_trans _ (Finset.card_image_le (f := base))
  refine Finset.card_le_card ?_
  intro z hz
  obtain ⟨i,b⟩ := List.mem_filter.mp (List.mem_toFinset.mp hz)
  have g := eq_base (of_decide_eq_true b)
  refine Finset.mem_image.mpr ⟨z.1,Finset.mem_filter.mpr ⟨t.mem i,a,l,?_,?_⟩,g.symm⟩
  · rwa [a.end_iff.mpr ⟨t.trip,h⟩]
  rwa [← g]

variable {T N B : ℝ} {F : Finset Point} {n : ℕ}

def select (s : ℝ) (ω : Sample) (D : Finset Site) (C : Set Site) (T : ℝ) (F : Finset Point) :=
  F.filter fun p => ((roll s ω D C p).card:ℝ) ≤ T

theorem select_size (a : 0 < T) (b : (D.card:ℝ) ≤ T * n) (v : 2*n ≤ F.card) :
    n ≤ (select s ω D C T F).card := by
  let G := F.filter fun p => ¬((roll s ω D C p).card:ℝ) ≤ T
  have k : (G.card:ℝ)*T ≤ D.card := calc
    _ = ∑ _ ∈ G, T := by simp
    _ ≤ ∑ p ∈ G, ((roll s ω D C p).card:ℝ) := Finset.sum_le_sum fun p h =>
      le_of_not_ge (Finset.mem_filter.mp h).2
    _ ≤ D.card := by exact_mod_cast total_laps s ω D C G
  have j : G.card ≤ n := by
    rw [mul_comm] at k
    exact_mod_cast le_of_mul_le_mul_left (k.trans b) a
  have f : (select s ω D C T F).card + G.card = F.card := Finset.card_filter_add_card_filter_not ..
  omega

theorem Starts.selected (a : Starts s ω D C c p P) (u : p ∈ select s ω D C T F)
    (h : Temperate s N B D ω) (w : 1 ≤ N) :
    (P.letters.length:ℝ) ≤ N * (T+2+B) := by
  obtain ⟨l,t,_,r⟩ := a.recorded
  obtain ⟨_,_,z⟩ := a.shape
  have b := (Nat.cast_le.mpr (t.roll_le z.finish a.1)).trans (Finset.mem_filter.mp u).2
  exact (Nat.cast_le.mpr r.length).trans ((t.clock z.finish a.1 h w).trans
    (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans w)))

end Room
end Trace
end Toth
