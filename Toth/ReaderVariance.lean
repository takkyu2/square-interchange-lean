module

public import Toth.ReaderSelection
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exponential and variance inequalities for arbitrarily adaptive two-reader systems. -/

@[expose] public section

namespace Toth

namespace Readers

open Finset Function Real

noncomputable section

variable {G V : Type*} [Fintype G] [Fintype V] [DecidableEq G]
  {p : G → Law V} {i j : G} {f g : (G → V) → ℝ}

variable {I : Type*} [Fintype I]
  {T : I → (G → V) → Finset G} {X : I → (G → V) → ℝ}

omit [Fintype G] [Fintype V] in
theorem Reads.post {A : (G → V) → Finset G} {Y : (G → V) → ℝ} (h : Reads A Y)
    (g : ℝ → ℝ) : Reads A (fun x => g (Y x)) :=
  ⟨h.same, fun x j hj a => congrArg _ (h.value x j hj a)⟩

theorem log_exp_sum (p : G → Law V) (hr : ∀ i, Reads (T i) (X i)) (h : ReadTwo T) :
    16 * mgfLog (joint p) (fun x => ∑ i, X i x) ≤
      ∑ i, mgfLog (joint p) (fun x => 16 * X i x) := by
  classical
  let P := joint p
  let Y (x : G → V) := ∑ i, X i x
  let D := density P Y
  have hd : ∀ x, 0 < D x := density_pos P Y
  have hn : (joint p).E D = 1 := density_mean P Y
  obtain ⟨U,W,C,l⟩ := ledger_exists p univ D hd hn (by simp)
  have hb := bills_le l hd hn hr h
  have he := sum_le_sum fun i (_ : i ∈ univ) =>
    l.lower hd hn ((hr i).post fun z => 16 * z)
  rw [sum_add_distrib,← Law.sum _ _ (fun i x => D x * (16 * X i x))] at he
  have eq (x : G → V) : (∑ i, D x * (16 * X i x)) = 16 * (D x * Y x) := by
    rw [← mul_sum,← mul_sum,mul_left_comm]
  simp_rw [eq] at he
  rw [Law.const_mul] at he
  have eg : (joint p).E (fun x => D x * Y x) = KL (joint p) D + mgfLog (joint p) Y :=
    gibbs_eq P Y
  change 16 * mgfLog (joint p) Y ≤ _
  linarith only [hb,he,eg]

theorem log_exp_sub_one (p : G → Law V) (hr : ∀ i, Reads (T i) (X i)) (h : ReadTwo T) :
    16 * mgfLog (joint p) (fun x => ∑ i, X i x) ≤
      (joint p).E (fun x => ∑ i, (exp (16 * X i x) - 1)) := by
  apply (log_exp_sum p hr h).trans
  rw [Law.sum _ _ (fun i x => exp (16 * X i x) - 1)]
  apply sum_le_sum
  intro i _
  rw [Law.sub,Law.const]
  exact log_le_sub_one_of_pos ((joint p).pos fun _ => exp_pos _)

open Filter Topology

theorem min_second {F H : ℝ → ℝ} {d : ℝ} (h : ∀ t, F 0 ≤ F t)
    (hh : ∀ t, HasDerivAt F (H t) t) (h0 : H 0 = 0) (hd : HasDerivAt H d 0) :
    0 ≤ d := by
  by_contra! hneg
  have hlt := (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).eventually_lt_const hneg
  obtain ⟨t,ht,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hlt
  obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope F H ht
    (fun x _ => (hh x).continuousAt.continuousWithinAt) (fun x _ => hh x)
  have hle : 0 ≤ H u := eq.symm ▸ div_nonneg (sub_nonneg.mpr (h t)) (sub_nonneg.mpr ht.le)
  have hl : slope H 0 u < 0 := he hu
  rw [slope_def_field,h0] at hl
  exact (div_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hu.1.le)).not_gt hl

variable {Ω : Type*} [Fintype Ω]

def variance (P : Law Ω) (Y : Ω → ℝ) := P.E (fun x => Y x ^ 2) - (P.E Y)^2

def cgf (P : Law Ω) (Y : Ω → ℝ) (t : ℝ) := mgfLog P (fun x => t * Y x)

def cgfSlope (P : Law Ω) (Y : Ω → ℝ) (t : ℝ) :=
  P.E (fun x => exp (t * Y x) * Y x) / P.E (fun x => exp (t * Y x))

theorem Law.slope (P : Law Ω) {a : Ω → ℝ → ℝ} {b : Ω → ℝ} {t : ℝ}
    (h : ∀ x, HasDerivAt (a x) (b x) t) :
    HasDerivAt (fun u => P.E (fun x => a x u)) (P.E b) t :=
  HasDerivAt.fun_sum (A := fun x u => P.mass x * a x u) fun x _ =>
    (h x).const_mul (P.mass x)

theorem e_slope (P : Law Ω) (Y : Ω → ℝ) (t : ℝ) :
    HasDerivAt (fun u => P.E fun x => exp (u * Y x))
      (P.E fun x => exp (t * Y x) * Y x) t := by
  apply P.slope (a := fun x u => exp (u * Y x))
  intro x
  simpa using ((hasDerivAt_id' t).mul_const (Y x)).exp

theorem cgf_slope (P : Law Ω) (Y : Ω → ℝ) (t : ℝ) :
    HasDerivAt (cgf P Y) (cgfSlope P Y t) t :=
  (e_slope P Y t).log (P.pos fun _ => exp_pos _).ne'

@[simp] theorem cgf_zero (P : Law Ω) (Y : Ω → ℝ) : cgf P Y 0 = 0 := by
  simp [cgf,mgfLog]

@[simp] theorem cgfSlope_zero (P : Law Ω) (Y : Ω → ℝ) : cgfSlope P Y 0 = P.E Y := by
  simp [cgfSlope]

theorem cgf_second (P : Law Ω) (Y : Ω → ℝ) :
    HasDerivAt (cgfSlope P Y) (variance P Y) 0 := by
  have he : HasDerivAt (fun t => P.E fun x => exp (t * Y x) * Y x)
      (P.E fun x => Y x ^ 2) 0 := by
    apply P.slope (a := fun x u => exp (u * Y x) * Y x)
    intro x
    simpa [sq] using (((hasDerivAt_id' (0:ℝ)).mul_const (Y x)).exp.mul_const (Y x))
  have h := he.fun_div (e_slope P Y 0) (P.pos fun _ => exp_pos _).ne'
  unfold cgfSlope
  simpa [variance,sq] using! h

theorem variance_scale (P : Law Ω) (Y : Ω → ℝ) (c : ℝ) :
    variance P (fun x => c * Y x) = c^2 * variance P Y := by
  simp only [variance,mul_pow,Law.const_mul]
  ring

/-- AQ1 for general real outputs. -/
theorem variance_sum (p : G → Law V) (hr : ∀ i, Reads (T i) (X i)) (h : ReadTwo T) :
    variance (joint p) (fun x => ∑ i, X i x) ≤ 16 * ∑ i, variance (joint p) (X i) := by
  let P := joint p
  let Y (x : G → V) := ∑ i, X i x
  let Z (i : I) (x : G → V) := 16 * X i x
  let F (t : ℝ) := (∑ i, cgf P (Z i) t) - 16 * cgf P Y t
  let H (t : ℝ) := (∑ i, cgfSlope P (Z i) t) - 16 * cgfSlope P Y t
  have hm (t : ℝ) : F 0 ≤ F t := by
    have h0 : F 0 = 0 := by simp [F]
    rw [h0]
    apply sub_nonneg.mpr
    have e := log_exp_sum p (fun i => (hr i).post (fun x => t * x)) h
    simp only [← mul_sum,mul_left_comm 16 t] at e
    exact e
  have hd (t : ℝ) : HasDerivAt F (H t) t :=
    (HasDerivAt.fun_sum (A := fun i => cgf P (Z i)) (A' := fun i => cgfSlope P (Z i) t)
      fun _ _ => cgf_slope _ _ _).fun_sub ((cgf_slope P Y t).const_mul 16)
  have hz : H 0 = 0 := by
    simp only [H,cgfSlope_zero,Y,Z,Law.const_mul,Law.sum _ _ X,mul_sum,sub_self]
  have hs : HasDerivAt H ((∑ i, variance P (Z i)) - 16 * variance P Y) 0 :=
    (HasDerivAt.fun_sum (A := fun i => cgfSlope P (Z i)) (A' := fun i => variance P (Z i))
      fun _ _ => cgf_second _ _).fun_sub ((cgf_second P Y).const_mul 16)
  have ha := min_second hm hd hz hs
  simp only [Z,variance_scale,← mul_sum] at ha
  change variance P Y ≤ 16 * ∑ i, variance P (X i)
  linarith only [ha]

end

end Readers
end Toth
