module

public import Toth.Cycles

/-! Order statistics of the raw occupancies, with zero padding. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Cycles


def place (I : Finset Site) (L : Finset Loop) (i : ℕ) : ℝ :=
  (L.sup fun C => if i ≤ (L.filter fun D => (C ∩ I).card ≤ (D ∩ I).card).card
    then (C ∩ I).card else 0 : ℕ)

variable {I C : Finset Site} {L K : Finset Loop} {i : ℕ} {r : ℝ}

theorem count_nn (I C : Finset Site) : 0 ≤ count I C := Nat.cast_nonneg _
theorem total_nn (I : Finset Site) (L : Finset Loop) : 0 ≤ total I L :=
  Finset.sum_nonneg fun _ _ => count_nn _ _
theorem place_nn (I : Finset Site) (L : Finset Loop) (i : ℕ) : 0 ≤ place I L i :=
  Nat.cast_nonneg _

theorem place_le (I : Finset Site) (L : Finset Loop) (i : ℕ) : place I L i ≤ I.card := by
  refine Nat.cast_le.mpr (Finset.sup_le fun C _ => ?_)
  split
  · exact Finset.card_le_card Finset.inter_subset_right
  exact Nat.zero_le _

theorem place_ge (h : K ⊆ L) (hn : K.Nonempty) (hi : i ≤ K.card)
    (hr : ∀ C ∈ K, r ≤ count I C) : r ≤ place I L i := by
  obtain ⟨C,hC,hmin⟩ := K.exists_min_image (fun D => (D ∩ I).card) hn
  have e : i ≤ (L.filter fun D => (C ∩ I).card ≤ (D ∩ I).card).card :=
    hi.trans (Finset.card_le_card fun D hD => Finset.mem_filter.mpr ⟨h hD,hmin D hD⟩)
  refine (hr C hC).trans (Nat.cast_le.mpr (le_trans ?_ (Finset.le_sup (h hC))))
  simp only [e, ↓reduceIte,le_refl]

theorem le_top (I : Finset Site) (h : C ∈ L) : count I C ≤ place I L 1 :=
  place_ge (Finset.singleton_subset_iff.mpr h) (Finset.singleton_nonempty _)
    (by simp) (by simp)

theorem place_extract (hr : 0 < r) (h : r ≤ place I L i) :
    ∃ K ⊆ L, K.card = i ∧ ∀ C ∈ K, r ≤ count I C := by
  obtain he|hn := L.eq_empty_or_nonempty
  · simp [place,he,not_le.mpr hr] at h
  unfold place at h
  obtain ⟨C,hC,eq⟩ := L.exists_mem_eq_sup hn
    (fun C => if i ≤ (L.filter fun D => (C ∩ I).card ≤ (D ∩ I).card).card
      then (C ∩ I).card else 0)
  rw [eq] at h
  split at h
  · rename_i hi
    obtain ⟨K,hk,hn⟩ := Finset.exists_subset_card_eq hi
    exact ⟨K,hk.trans (Finset.filter_subset ..),hn,fun D hD =>
      h.trans (Nat.cast_le.mpr (Finset.mem_filter.mp (hk hD)).2)⟩
  simp [not_le.mpr hr] at h

theorem top_at_least {π : Site → Site} {b : ℕ} {E : Set Loop} (h : C ∈ loops π I b E) : 1 ≤ place I (loops π I b E) 1 := by
  refine le_trans ?_ (le_top I h)
  exact Nat.one_le_cast.mpr (Finset.card_pos.mpr (overlap h))

theorem place_subset (h : K ⊆ L) (i : ℕ) (hi : 0 < i) (I : Finset Site) :
    place I K i ≤ place I L i := by
  by_cases e : 0 < place I K i
  · obtain ⟨D,hd,n,g⟩ := place_extract e le_rfl
    exact place_ge (hd.trans h) (Finset.card_pos.mp (n.symm ▸ hi)) n.ge g
  exact (le_of_not_gt e).trans (place_nn ..)

end Cycles
end Marks
end Toth
