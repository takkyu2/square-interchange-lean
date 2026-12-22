module

public import Toth.Partition
import Mathlib.Tactic.Linarith

/-! Convexity for the actual marked intervals on the plane, including a single mark on a finite cycle. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit


variable {s t : ℝ} {i m : ℕ} {v : Site} {w : World} {I J : Finset Site}

def ValidSlide (s : ℝ) (v : Site) (w : World) :=
  (∀ i, Regular (shift v w.1 i)) ∧ (∀ i, Regular (shift v (Reversal.backward s w.1) i))

theorem prev_slide (h : ValidSlide s v w) (x : Site) :
    previous s false (x+v) w = previous s false x (translate v w) + v :=
  (forward_shift (s := s) (w := flip s w) h.2 false x).symm

theorem active_slide (h : ValidSlide s v w) (x : Site) :
    active s (x+v) w ↔ active s x (translate v w) := by
  rw [active,active,prev_slide h,← forward_shift h.1]
  simp

theorem share_slide (h : ValidSlide s v w) (I : Finset Site) (a : Site) :
    share s (slide v I) (a+v) w = share s I a (translate v w) := by
  rw [share,share,slide_expect]
  exact Finset.expect_congr rfl fun x _ => by
    simp only [starts,active_slide h,prev_slide h,add_left_inj]
    split
    · rename_i he
      exact (ite_eq_left he).symm
    rename_i he
    exact (ite_eq_right he).symm

theorem cubic_slide (hs : 0 < s) (t : ℝ) (v : Site) (I : Finset Site) :
    cubic s t (slide v I) = cubic s t I := by
  unfold cubic
  rw [← integral_translate s t v (avg_integrable (F := I) (u := portion s I)
    fun _ _ => portion_integrable ..)]
  apply integral_congr_ae
  filter_upwards [shift_valid s t hs] with w hw
  have h : ValidSlide s v w := hw v
  rw [avg,slide_expect]
  exact Finset.expect_congr rfl fun x _ => by
    simp only [portion,active_slide h,prev_slide h,share_slide h]

def roots (s : ℝ) (I : Finset Site) (w : World) :=
  I.image fun x => previous s false x w

theorem share_sum_eq (s : ℝ) (h : J ⊆ I) (w : World) :
    avg J (portion s J) w = ∑ a ∈ roots s I w, share s J a w ^ 3 := by
  have u := shares_sum J (roots s I w) s w (fun a => share s J a w ^ 2) (fun x => portion s J x w)
    (fun _ _ h => by simp [portion,h.1,h.2]) (fun _ h => by simp [portion,h])
  simp only [← pow_succ' _ 2] at u
  rw [u]
  exact Finset.expect_congr rfl fun x hx =>
    (ite_eq_left (show previous s false x w ∈ roots s I w from
      Finset.mem_image.mpr ⟨x,h hx,rfl⟩)).symm

def gainT (s : ℝ) (m i : ℕ) (w : World) :=
  avg (cell i) (fun u => avg (box m u) (portion s (box m u))) w -
    avg (cell (m+i)) (portion s (cell (m+i))) w

theorem gainT_eq (s : ℝ) (m i : ℕ) (w : World) :
    gainT s m i w = ∑ a ∈ roots s (cell (m+i)) w,
      defect i (fun u => share s (box m u) a w) := by
  rw [gainT,avg,share_sum_eq s (Subset.refl (cell (m+i))) w]
  have h := Finset.expect_congr (s := cell i) rfl fun u hu =>
    share_sum_eq s (inside (m := m) hu) w
  rw [h,Finset.expect_sum_comm,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : share s (cell (m+i)) a w = (cell i).expect fun u => share s (box m u) a w :=
    matrix m i _
  rw [defect,e]

theorem gainT_nn (s : ℝ) (m i : ℕ) (w : World) : 0 ≤ gainT s m i w := by
  rw [gainT_eq]
  exact Finset.sum_nonneg fun _ _ => defect_nn fun _ _ => share_nonneg ..

theorem cube_int (s t : ℝ) (I : Finset Site) :
    Integrable (avg I (portion s I)) (joint s t) :=
  avg_integrable fun _ _ => portion_integrable ..

theorem gainT_int (s t : ℝ) (m i : ℕ) : Integrable (gainT s m i) (joint s t) :=
  (avg_integrable (F := cell i) (u := fun u => avg (box m u) (portion s (box m u)))
    (fun _ _ => cube_int ..)).sub (cube_int ..)

theorem gainT_mean (hs : 0 < s) (t : ℝ) (m i : ℕ) :
    (∫ w, gainT s m i w ∂joint s t) = T s t m-T s t (m+i) := by
  have h (u) (_ : u ∈ cell i) := cube_int s t (box m u)
  have e (u : Site) : (∫ w, avg (box m u) (portion s (box m u)) w ∂joint s t) = T s t m :=
    cubic_slide hs t _ _
  unfold gainT
  rw [integral_sub (avg_integrable h) (cube_int ..),avg_integral h]
  simp only [e,expect_const (cell_ne i)]
  rfl

theorem T_anti (hs : 0 < s) (h : m ≤ i) (t : ℝ) : T s t i ≤ T s t m := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← sub_nonneg,← gainT_mean hs]
  exact integral_nonneg fun _ => gainT_nn ..

theorem unbalancedT (s : ℝ) (m i : ℕ) (w : World) :
    (∑ a ∈ (roots s (cell (m+i)) w).filter
        (fun a => ¬ balanced i (fun u => share s (box m u) a w)),
          share s (cell (m+i)) a w ^ 3) ≤ 2*vol i * gainT s m i w := by
  rw [gainT_eq,Finset.mul_sum]
  refine le_trans (b := ∑ a ∈ (roots s (cell (m+i)) w).filter
      (fun a => ¬ balanced i (fun u => share s (box m u) a w)),
      2*vol i * defect i (fun u => share s (box m u) a w)) ?_ ?_
  · refine Finset.sum_le_sum fun a ha => ?_
    have e : share s (cell (m+i)) a w = (cell i).expect fun u => share s (box m u) a w :=
      matrix m i _
    rw [e]
    exact defect_pay (fun _ _ => share_nonneg ..) (mem_filter.mp ha).2
  exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun a _ _ =>
    mul_nonneg (mul_nonneg (by norm_num) (vol_pos ..).le)
      (defect_nn fun _ _ => share_nonneg ..)
end Bands
end Marks
end Toth
