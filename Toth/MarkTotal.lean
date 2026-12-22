module

public import Toth.MarkAQ
public import Toth.Dot

/-! Second moments of the total squared distance between successive marks with starts in a finite set. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

variable {s t : ℝ}

def lengthSq (s : ℝ) (x : Site) (w : World) := sqDist x (forward s true x w)

def lengthPay : Pay := fun x _ y _ => sqDist x y

theorem payout_length (s : ℝ) (x : Site) :
    payout s Set.univ Set.univ lengthPay x = lengthSq s x := by
  funext w
  rw [payout,select_univ,lengthSq,forward]
  by_cases e : ∃ n, Arc (plane s w.1) w.2 x n
  · obtain ⟨n,h⟩ := e
    rw [h.reward_eq (mem_univ n),h.end_eq]
    rfl
  have a : point (plane s w.1) w.2 x true = x := by
    by_contra h
    obtain ⟨n,k⟩ := moved_iff.mp h
    exact e ⟨n,k.arc⟩
  rw [reward_zero (fun ⟨n,_,h⟩ => e ⟨n,h⟩),a]
  simp [sqDist]

theorem sqDist_add (a b c : Site) : sqDist (a+c) (b+c) = sqDist a b := by
  simp [sqDist]

theorem length_translate (hs : 0 < s) (t : ℝ) (v x : Site) :
    ∀ᵐ w ∂joint s t, lengthSq s (x+v) w = lengthSq s x (translate v w) := by
  filter_upwards [shift_valid s t hs] with w h
  rw [lengthSq,lengthSq,← forward_shift (s := s) (w := w) (h v).1 true x,sqDist_add]

theorem length_integral (hs : 0 < s) (ht : 1 ≤ t) (x : Site) :
    MemLp (lengthSq s x) 2 (joint s t) ∧
    ∫ w, lengthSq s x w ^ 2 ∂joint s t = t⁻¹ * moment s 2 t := by
  obtain ⟨a,b⟩ := point_moment hs ht true (k := 2) (by decide)
  have e : ∀ᵐ w ∂joint s t, lengthSq s x w ^ 2 = lengthSq s 0 (translate x w) ^ 2 := by
    filter_upwards [length_translate hs t x 0] with w h
    simp only [zero_add] at h
    rw [h]
  have m : Measurable (lengthSq s x) := (measurable_of_countable (sqDist x)).comp
    (measurable_forward s true x)
  exact ⟨(memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr
    (((measure_translate s t x).integrable_comp_of_integrable a).congr (e.mono fun _ he => he.symm)),
    (integral_congr_ae e).trans ((integral_translate s t x a).trans b)⟩

def total (s : ℝ) (A : Finset Site) (w : World) := ∑ x ∈ A, lengthSq s x w

theorem total_mem (hs : 0 < s) (ht : 1 ≤ t) (A : Finset Site) :
    MemLp (total s A) 2 (joint s t) :=
  memLp_finsetSum A fun _ _ => (length_integral hs ht _).1

theorem total_var (hs : 0 < s) (ht : 1 ≤ t) (A : Finset Site) :
    Readers.Var (joint s t) (total s A) ≤ 16 * A.card * t⁻¹ * moment s 2 t := by
  have h := reader_var (X := lengthPay) hs ht Set.univ A (fun a _ => by
    rw [payout_length]; exact (length_integral hs ht a).1)
  simp only [payout_length,(length_integral hs ht _).2,Finset.sum_const,nsmul_eq_mul] at h
  exact h.trans (le_of_eq (by ring))

end Marks
end Toth
