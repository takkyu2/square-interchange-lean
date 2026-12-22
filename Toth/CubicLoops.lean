module

public import Toth.Lengths
import Mathlib.Tactic.Linarith

/-! Cubic power sum and order statistics after discarding cycles shorter than the threshold. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Cycles


def cubes (I : Finset Site) (L : Finset Loop) := ∑ C ∈ L, count I C ^ 3

def mass3 (s : ℝ) (I : Finset Site) (b : ℕ) (ω : Sample) :=
  cubes I (loops (plane s ω) I b univ)

def closed (s : ℝ) (I : Finset Site) (b : ℕ) :=
  ∫ ω, mass3 s I b ω ∂law s

variable {s a c H : ℝ} {I C : Finset Site} {L : Finset Loop} {b i : ℕ}
  {E : Set Loop} {π : Site → Site}

theorem cubes_nn (I : Finset Site) (L : Finset Loop) : 0 ≤ cubes I L :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (count_nn ..) _

theorem cubes_subset {K : Finset Loop} (I : Finset Site) (h : K ⊆ L) :
    cubes I K ≤ cubes I L :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => pow_nonneg (count_nn ..) _

theorem count_le_total (I : Finset Site) (h : C ∈ L) : count I C ≤ total I L :=
  Finset.single_le_sum (fun D _ => count_nn I D) h

theorem cubes_le (_ha : 0 ≤ a) (h : ∀ C ∈ L, count I C ≤ a) :
    cubes I L ≤ a^2 * total I L := by
  rw [total,Finset.mul_sum]
  refine Finset.sum_le_sum fun C hC => ?_
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (count_nn ..) (h C hC) _) (count_nn ..)

theorem cubes_le_total (I : Finset Site) (L : Finset Loop) :
    cubes I L ≤ total I L ^ 3 := by
  rw [pow_succ]
  exact cubes_le (total_nn ..) (fun _ h => count_le_total _ h)

theorem ranked_le_cubes (hi : 0 < i) (I : Finset Site) (L : Finset Loop) :
    place I L i ^ 3 ≤ cubes I L := by
  rcases (place_nn I L i).eq_or_lt with e|h
  · rw [← e,zero_pow (by decide : 3 ≠ 0)]
    exact cubes_nn ..
  obtain ⟨K,hK,hn,hc⟩ := place_extract h le_rfl
  obtain ⟨C,hC⟩ := Finset.card_pos.mp (show 0 < K.card from hn.symm ▸ hi)
  exact (pow_le_pow_left₀ (place_nn ..) (hc C hC) _).trans
    (Finset.single_le_sum (fun D _ => pow_nonneg (count_nn I D) 3) (hK hC))

theorem loops_mono {d : ℕ} {F : Set Loop} (h : b ≤ d) (k : E ⊆ F) :
    loops π I b E ⊆ loops π I d F := by
  intro C hc
  obtain ⟨u,v,w,z⟩ := mem_loops.mp hc
  exact mem_loops.mpr ⟨u,v,w.trans h,k z⟩

theorem count_le_card (I C : Finset Site) : count I C ≤ C.card :=
  Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)

theorem split_loops (ha : 0 ≤ a) (π : Site → Site) (I : Finset Site) (b : ℕ) :
    cubes I (loops π I b univ) ≤ a^2 * I.card + total I (loops π I b (large a))^3 := by
  let E := (large a)ᶜ
  have e : loops π I b univ = loops π I b E ∪ loops π I b (large a) := by
    ext C
    simp only [mem_loops,Finset.mem_union,E,mem_compl_iff,mem_univ]
    by_cases g : C ∈ large a <;> simp [g]
  have d : Disjoint (loops π I b E) (loops π I b (large a)) :=
    Finset.disjoint_left.mpr fun _ h k => (mem_loops.mp h).2.2.2 (mem_loops.mp k).2.2.2
  rw [e,cubes,Finset.sum_union d]
  refine add_le_add (le_trans (cubes_le ha fun C h => ?_)
    (mul_le_mul_of_nonneg_left (total_bound ..) (sq_nonneg _))) (cubes_le_total ..)
  exact (count_le_card ..).trans (le_of_not_ge (mem_loops.mp h).2.2.2)

theorem split_rank (ha : 0 ≤ a) (π : Site → Site) (I : Finset Site) (b i : ℕ)
    (hi : 0 < i) :
    place I (loops π I b univ) i ^ 3 ≤ a^3 + place I (loops π I b (large a)) i ^ 3 := by
  rcases le_or_gt (place I (loops π I b univ) i) a with h|h
  · exact (pow_le_pow_left₀ (place_nn ..) h _).trans
      (le_add_of_nonneg_right (pow_nonneg (place_nn ..) _))
  obtain ⟨K,hK,hn,hc⟩ := place_extract (ha.trans_lt h) le_rfl
  refine le_trans (pow_le_pow_left₀ (place_nn ..)
    (place_ge ?_ (Finset.card_pos.mp (show 0 < K.card from hn.symm ▸ hi)) hn.ge hc) _)
    (le_add_of_nonneg_left (pow_nonneg ha _))
  intro C hC
  obtain ⟨u,v,w,_⟩ := mem_loops.mp (hK hC)
  exact mem_loops.mpr ⟨u,v,w,h.le.trans ((hc C hC).trans (count_le_card ..))⟩


theorem mass3_meas (s : ℝ) (I : Finset Site) (b : ℕ) : Measurable (mass3 s I b) :=
  measurable_observation s I b univ (cubes I)

theorem mass3_int (s : ℝ) (I : Finset Site) (b : ℕ) : Integrable (mass3 s I b) (law s) :=
  (raw_pow s I b univ 3).mono' (mass3_meas ..).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [mass3,Real.norm_of_nonneg (cubes_nn ..)]
      exact cubes_le_total ..)

theorem closed_nn (s : ℝ) (I : Finset Site) (b : ℕ) : 0 ≤ closed s I b :=
  integral_nonneg fun _ => cubes_nn ..

theorem closed_bound (s : ℝ) (I : Finset Site) (b : ℕ) :
    closed s I b ≤ (I.card:ℝ)^3 := by
  simpa [closed] using integral_mono (mass3_int s I b) (integrable_const ((I.card:ℝ)^3)) (fun _ =>
    (cubes_le_total ..).trans (pow_le_pow_left₀ (total_nn ..) (total_bound ..) 3))

theorem closed_mono {d : ℕ} (hb : b ≤ d) (s : ℝ) (I : Finset Site) :
    closed s I b ≤ closed s I d :=
  integral_mono (mass3_int ..) (mass3_int ..)
    (fun _ => cubes_subset _ (loops_mono hb Subset.rfl))

theorem mean_rank_le (hi : 0 < i) (s : ℝ) (I : Finset Site) (b : ℕ) (E : Set Loop) :
    (∫ ω, ranked s I b E i ω ^ 3 ∂law s) ≤ closed s I b :=
  integral_mono (ranked_pow ..) (mass3_int ..) (fun _ => (ranked_le_cubes hi ..).trans
    (cubes_subset _ (loops_mono le_rfl (subset_univ _))))

theorem inclusive (hs : 0 < s) (hc : 0 < c) (hm : mean s I b E ≤ c) :
    (∫ ω, raw s I b E ω ^ 3 ∂law s) ≤
      (2/fraction)^3 * (∫ ω, ranked s I b univ 1 ω ^ 3 ∂law s) + expense * c^3 :=
  (total_cube hs hc hm).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (integral_mono (ranked_pow ..) (ranked_pow ..)
      fun _ => pow_le_pow_left₀ (place_nn ..) (place_subset (loops_mono le_rfl
        (subset_univ _)) _ (by norm_num) _) _) (by have := fraction_pos; positivity)) _)

theorem closed_first (hs : 0 < s) (ha : 0 ≤ a) (hc : 0 < c) (hm : mean s I b (large a) ≤ c) :
    closed s I b ≤ a^2 * I.card +
      ((2/fraction)^3 * (∫ ω, ranked s I b univ 1 ω ^ 3 ∂law s) + expense * c^3) := by
  have h := raw_pow s I b (large a) 3
  have k := integral_mono (mass3_int s I b) ((integrable_const (a^2 * (I.card:ℝ))).add h)
    (fun ω => split_loops ha (plane s ω) I b)
  simp only [Pi.add_apply,integral_add (integrable_const _) h,integral_const,probReal_univ,
    one_smul] at k
  exact k.trans (add_le_add_right (inclusive hs hc hm) _)

theorem closed_last (hs : 0 < s) (ha : 0 ≤ a) (hc : 0 < c) (hH : 1 ≤ H)
    (hm : mean s I b (large a) ≤ c) :
    (∫ ω, ranked s I b univ 64 ω ^ 3 ∂law s) ≤
      a^3 + ((2/H)^3 * closed s I b + (1+16*fee H) * c^3) := by
  have h := ranked_pow s I b (large a) 64 3
  have k := integral_mono (ranked_pow s I b univ 64 3) ((integrable_const (a^3)).add h)
    (fun ω => split_rank ha (plane s ω) I b _ (by norm_num))
  simp only [Pi.add_apply,integral_add (integrable_const _) h,integral_const,probReal_univ,
    one_smul] at k
  exact k.trans (add_le_add_right ((rank_cube hs hH hc hm).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (mean_rank_le (by decide : 0 < 1) ..)
      (by have := zero_lt_one.trans_le hH; positivity)) _)) _)

end Cycles
end Marks
end Toth
