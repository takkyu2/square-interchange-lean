module

public import Toth.Grouped

/-! Packing a square of translates of a mean-zero local density. Only pairwise orthogonality is used. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

variable {s t B : ℝ} {r : ℕ} {g : World → ℝ}

theorem translate_add (u v : Site) (w : World) :
    translate u (translate v w) = translate (u+v) w := by
  refine Prod.ext ?_ ?_
  · funext i a
    change w.1 i (edgeShift v (edgeShift u a)) = w.1 i (edgeShift (u+v) a)
    exact congrArg (w.1 i) (Prod.ext (add_assoc ..) rfl)
  funext x
  exact congrArg w.2 (add_assoc ..)

theorem translate_zero (w : World) : translate 0 w = w := by
  refine Prod.ext ?_ ?_
  · funext i a
    change w.1 i (edgeShift 0 a) = w.1 i a
    exact congrArg (w.1 i) (Prod.ext (add_zero _) rfl)
  funext x
  exact congrArg w.2 (add_zero _)

structure Local (s t : ℝ) (g : World → ℝ) (r : ℕ) (B : ℝ) : Prop where
  nn : 0 ≤ B
  mem : MemLp g 2 (joint s t)
  mean : ∫ w, g w ∂joint s t = 0
  second : ∫ w, g w^2 ∂joint s t ≤ B^2
  apart : ∀ v ∉ square r, ∫ w, g w * g (translate v w) ∂joint s t = 0

def near (g : World → ℝ) (v : Site) (w : World) := g (translate v w)

theorem Local.near_mem (h : Local s t g r B) (v : Site) :
    MemLp (near g v) 2 (joint s t) :=
  h.mem.comp_measurePreserving (measure_translate s t v)

theorem Local.near_second (h : Local s t g r B) (v : Site) :
    ∫ w, near g v w ^ 2 ∂joint s t ≤ B^2 :=
  (integral_translate s t v h.mem.integrable_sq).le.trans h.second

theorem Local.pair_le (h : Local s t g r B) (u v : Site) :
    ∫ w, near g u w * near g v w ∂joint s t ≤ if v-u ∈ square r then B^2 else 0 := by
  split
  · rw [sq]
    exact (le_abs_self _).trans (cs_le (h.near_mem u) (h.near_mem v) h.nn h.nn
      (h.near_second u) (h.near_second v))
  next hne =>
    have i : Integrable (fun w => g w * g (translate (v-u) w)) (joint s t) :=
      h.mem.integrable_mul (h.near_mem _)
    have e := integral_translate s t u i
    simp only [translate_add,sub_add_cancel] at e
    exact (e.trans (h.apart _ hne)).le

theorem Local.row (h : Local s t g r B) (F : Finset Site) (u : Site) :
    ∫ w, near g u w * avg F (near g) w ∂joint s t ≤ (square r).card * B^2 / F.card := by
  have i (v : Site) (_ : v ∈ F) :
      Integrable (fun w => near g u w * near g v w) (joint s t) :=
    (h.near_mem u).integrable_mul (h.near_mem v)
  have e : (fun w => near g u w * avg F (near g) w) =
      avg F (fun v w => near g u w * near g v w) := by
    funext w
    rw [avg,avg,Finset.mul_expect]
  rw [e,avg_integral i,Finset.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (Finset.sum_le_sum fun v _ => h.pair_le u v).trans
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg B)
  apply Nat.cast_le.mpr
  exact Finset.card_le_card_of_injOn (fun v => v-u) (fun _ hv => (Finset.mem_filter.mp hv).2)
    (fun _ _ _ _ e => sub_left_inj.mp e)

theorem Local.avg_second (h : Local s t g r B) (F : Finset Site) (hf : F.Nonempty) :
    ∫ w, avg F (near g) w ^ 2 ∂joint s t ≤ (square r).card * B^2 / F.card := by
  have i (u : Site) (_ : u ∈ F) :
      Integrable (fun w => near g u w * avg F (near g) w) (joint s t) :=
    (h.near_mem u).integrable_mul (avg_lp fun v _ => h.near_mem v)
  have e : (fun w => avg F (near g) w ^ 2) =
      avg F (fun v w => near g v w * avg F (near g) w) := by
    funext w
    simp [sq,avg,← Finset.expect_mul]
  rw [e,avg_integral i]
  exact Finset.expect_le hf fun u _ => h.row F u

theorem Local.avg_zero (h : Local s t g r B) (F : Finset Site) :
    ∫ w, avg F (near g) w ∂joint s t = 0 := by
  rw [avg_integral (fun v _ => (h.near_mem v).integrable (by norm_num))]
  have e (v : Site) : ∫ w, near g v w ∂joint s t = 0 :=
    (integral_translate s t v (h.mem.integrable (by norm_num))).trans h.mean
  simp [e]

theorem square_ne (n : ℕ) : (square n).Nonempty := by
  rw [← Finset.card_pos,square_card]
  positivity

theorem square_width (n : ℕ) : ((square n).card : ℝ) = (2*(n:ℝ)+1)^2 := by
  rw [square_card]
  push_cast
  rfl

theorem centered_cs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hz : ∫ w, g w ∂μ = 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (va : Readers.Var μ f ≤ a^2) (vb : ∫ w, g w^2 ∂μ ≤ b^2) :
    |∫ w, f w * g w ∂μ| ≤ a*b := by
  let c := ∫ w, f w ∂μ
  have i : MemLp (fun w => f w - c) 2 μ := hf.sub (memLp_const c)
  have j := (hf.integrable (by norm_num)).const_mul (2*c)
  have e : (∫ w, (f w-c)^2 ∂μ) ≤ a^2 := by
    simp_rw [show ∀ w, (f w-c)^2 = f w^2-2*c*f w+c^2 by intro;ring]
    have k : Integrable (fun w => f w ^ 2 - 2*c*f w) μ := hf.integrable_sq.sub j
    rw [integral_add k (integrable_const _),integral_sub hf.integrable_sq j,integral_const_mul]
    simp only [integral_const,probReal_univ,one_smul]
    unfold Readers.Var at va
    unfold c
    linarith
  have h := cs_le i hg ha hb e vb
  have l : Integrable (fun w => f w * g w) μ := hf.integrable_mul hg
  simp only [sub_mul] at h
  rw [integral_sub l ((hg.integrable (by norm_num)).const_mul c),integral_const_mul,hz,
    mul_zero,sub_zero] at h
  exact h

theorem Local.correlation (h : Local s t g r B) (hs : 0 < s) (ht : 1 ≤ t) (n : ℕ) :
    |∫ w, total s (square (2*n)) w * avg (square n) (near g) w ∂joint s t| ≤
      8 * (2*r+1 : ℝ) * B * Real.sqrt t⁻¹ * scale4 s t := by
  let a := 4 * (2*((2*n:ℕ):ℝ)+1) * Real.sqrt t⁻¹ * scale4 s t
  let b := (2*(r:ℝ)+1) * B / (2*(n:ℝ)+1)
  have hn := h.nn
  have hp := scale4_pos s ht
  have ht' : 0 < t := by linarith
  have va : Readers.Var (joint s t) (total s (square (2*n))) ≤ a^2 := by
    apply (total_var hs ht _).trans
    rw [square_width]
    apply (mul_le_mul_of_nonneg_left (moment_scale s ht)
      (by positivity : 0 ≤ 16 * (2*((2*n:ℕ):ℝ)+1)^2 * t⁻¹)).trans
    unfold a
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  have vb : ∫ w, avg (square n) (near g) w ^ 2 ∂joint s t ≤ b^2 := by
    apply (h.avg_second _ (square_ne n)).trans
    rw [square_width,square_width]
    unfold b
    rw [div_pow,mul_pow]
  apply (centered_cs (total_mem hs ht _) (avg_lp fun _ _ => h.near_mem _)
    (h.avg_zero _) (by unfold a; positivity) (by unfold b; positivity) va vb).trans
  unfold a b
  push_cast
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [show 0 ≤ (2*(r:ℝ)+1) * B * Real.sqrt t⁻¹ * scale4 s t by positivity]

end Marks
end Toth
