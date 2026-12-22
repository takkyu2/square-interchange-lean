module

public import Toth.Cutting
import Mathlib.Tactic.FieldSimp

/-! Moving a family of distinguished cycles by exterior witnesses. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit

namespace Cover

open Cycles

variable {p q : Site → Site} {a x y : Site} {W I C D : Finset Site}
  {b l i n : ℕ} {v d : ℝ} {U : Set Site}

def penalty (i : ℕ) : ℝ := 128*2^i

theorem penalty_pos (i : ℕ) : 0 < penalty i := by unfold penalty; positivity

def visible (W I : Finset Site) (v : ℝ) (C : Loop) :=
  v ≤ (((C ∩ I) \ W).card:ℝ)

def pool (p : Site → Site) (I W : Finset Site) (b : ℕ) (v : ℝ) :=
  (loops p I b Set.univ).filter (visible W I v)

theorem transfer_count (h : Same U p q) (u : ∀ z ∉ W, z ∈ U)
    (ha : a ∈ U) (m : visible W I v (loop p a)) :
    v ≤ count I (loop q a) := by
  apply m.trans
  refine Nat.cast_le.mpr (Finset.card_le_card fun z hz => ?_)
  obtain ⟨t,w⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨k,e⟩ := Finset.mem_inter.mp t
  exact Finset.mem_inter.mpr ⟨h.moves ha (u _ w) k,e⟩

theorem transfer_loop {n : ℕ} (h : Same U p q) (u : ∀ z ∉ W, z ∈ U) (ha : a ∈ U)
    (r : 0 < minimalPeriod p a) (s : minimalPeriod p a ≤ b)
    (l' : b + W.card ≤ l) (m : visible W (cell n) (v * vol n) (loop p a)) :
    contains q a v n l :=
  ⟨h.period ha r,(transfer_count h u ha m).trans (by
    rw [count,← loop_card]
    exact Nat.cast_le.mpr (Finset.card_le_card inter_subset_left)),
    (h.card u ha).trans ((Nat.add_le_add_right s _).trans l')⟩

theorem extract_root (hv : 0 < v) (f : C ∈ pool p I W b v) :
    ∃ a, a ∈ C ∧ a ∈ I ∧ a ∉ W := by
  have t := (Finset.mem_filter.mp f).2
  unfold visible at t
  obtain ⟨a,k⟩ := Finset.card_pos.mp (Nat.cast_pos.mp (hv.trans_le t))
  obtain ⟨e,l⟩ := Finset.mem_sdiff.mp k
  exact ⟨a,(Finset.mem_inter.mp e).1,(Finset.mem_inter.mp e).2,l⟩

theorem transfer_pool (h : Same U p q) (u : ∀ z ∉ W, z ∈ U)
    (hv : 0 < v) (hl : b + W.card ≤ l) :
    ∃ G ⊆ loops q I l Set.univ, (pool p I W b v).card ≤ G.card ∧ ∀ C ∈ G, v ≤ count I C := by
  let P := pool p I W b v
  let G := (loops q I l Set.univ).filter (fun C => v ≤ count I C)
  choose! f hf using fun C (a : C ∈ P) => extract_root hv a
  have one (C) (e : C ∈ P) := about (Finset.mem_filter.mp e).1 (hf C e).1
  refine ⟨G,Finset.filter_subset ..,?_,fun C e => (Finset.mem_filter.mp e).2⟩
  apply Finset.card_le_card_of_injOn (fun C => loop q (f C))
  · intro C hC
    obtain ⟨_,a,t⟩ := hf C hC
    obtain ⟨e,m,r⟩ := one C hC
    have y := u (f C) t
    refine Finset.mem_filter.mpr ⟨(present a).mpr ⟨h.period y m,
      (h.card u y).trans ((Nat.add_le_add_right r _).trans hl),Set.mem_univ _⟩,
      transfer_count h u y ?_⟩
    rw [e]
    exact (Finset.mem_filter.mp hC).2
  intro C hc D hd e
  change loop q (f C) = loop q (f D) at e
  have j := u _ (hf C hc).2.2
  have k := u _ (hf D hd).2.2
  have v : f C ∈ loop q (f D) := e ▸ mem_self (h.period j (one C hc).2.1)
  exact (one C hc).1.symm.trans ((root_eq (h.symm.moves k j v)).trans (one D hd).1)

theorem enough.dilute {J F : Finset Site} (k : enough J i F)
    (r : d ≤ J.card/vol n) : d / penalty i * vol n ≤ F.card := by
  have u : (J.card:ℝ) ≤ penalty i * F.card := by unfold penalty;exact_mod_cast k
  rw [div_mul_eq_mul_div,div_le_iff₀ (penalty_pos i),mul_comm (F.card:ℝ)]
  exact ((le_div_iff₀ (vol_pos n)).mp r).trans u

theorem survived {J : Finset Site} (k : small J i W) : enough J i (J \ W) := by
  have t : 2 ≤ 128 * 2^i := by
    have u : 0 < (2:ℕ)^i := by positivity
    omega
  have v := Nat.mul_le_mul_right (J ∩ W).card t
  have l := Nat.mul_le_mul_right (J \ W).card t
  have r := Finset.card_sdiff_add_card_inter J W
  unfold enough
  unfold small at k
  omega

theorem split_bound (k : enough D i C) (r : d ≤ D.card/vol n)
    (sub : C ⊆ (loop p x ∩ cell n) \ W) :
    visible W (cell n) (d/penalty i * vol n) (loop p x) :=
  (enough.dilute k r).trans (Nat.cast_le.mpr (Finset.card_le_card sub))

end Cover
end Bands
end Marks
end Toth
