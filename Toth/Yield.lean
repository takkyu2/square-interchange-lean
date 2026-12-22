module

public import Toth.Weighted
import Mathlib.Tactic.Linarith

/-! Certificates on the new loops and on the remaining part of an active arc. -/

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

variable {s u η B : ℝ} {n b k stop : ℕ} {x y : Site} {ω : Sample} {w : World}

def contains (q : Site → Site) (x : Site) (v : ℝ) (n b : ℕ) :=
  0 < minimalPeriod q x ∧ v * vol n ≤ minimalPeriod q x ∧ minimalPeriod q x ≤ b

def Raises (q : Site → Site) (x y : Site) (v : ℝ) (n b k : ℕ) :=
  contains q x v n b ∧ contains q y v n b ∧
  ∃ G ⊆ loops q (cell n) b Set.univ, k + 1 ≤ G.card ∧
    ∀ C ∈ G, v * vol n ≤ count (cell n) C

def Divides (s : ℝ) (w : World) (x y : Site) (v : ℝ) (n b : ℕ) :=
  contains (plane s w.1) y v n b ∧ v ≤ percentage s (cell n) x w

theorem bit_nn (s η : ℝ) (n b : ℕ) (x : Site) (ω : Sample) : 0 ≤ bit s η n b x ω := by
  simp [bit,indicator]; split <;> norm_num

theorem bit_meas (s η : ℝ) (n b : ℕ) (x : Site) : Measurable (bit s η n b x) :=
  measurable_one.indicator (length_meas ..)

theorem rank_le (s : ℝ) (n b k : ℕ) (ω : Sample) : rankShare s n b k ω ≤ 1 := by
  rw [rankShare,div_le_iff₀ (vol_pos n),one_mul,← cell_vol]
  exact place_le ..

theorem portion_le (s : ℝ) (n : ℕ) (x : Site) (w : World) : percentage s (cell n) x w ≤ 1 := by
  unfold percentage
  split
  · exact share_le ..
  exact zero_le_one

theorem rank_nn (s η : ℝ) (n b stop k : ℕ) (x y : Site) (ω : Sample) :
    0 ≤ rankResult s η n b stop k x y ω :=
  mul_nonneg (mul_nonneg (bit_nn ..) (bit_nn ..)) (div_nonneg (place_nn ..) (vol_pos n).le)

theorem arc_nn (s η : ℝ) (n b : ℕ) (x y : Site) (w : World) :
    0 ≤ arcResult s η n b x y w := by
  refine mul_nonneg ?_ (bit_nn ..)
  unfold percentage
  split
  · exact share_nonneg ..
  exact le_rfl

theorem rank_meas (s η : ℝ) (n b stop k : ℕ) (x y : Site) :
    Measurable (rankResult s η n b stop k x y) :=
  ((bit_meas ..).mul (bit_meas ..)).mul ((ranked_meas ..).div_const _)

theorem arc_meas (s η : ℝ) (n b : ℕ) (x y : Site) : Measurable (arcResult s η n b x y) :=
  (percentage_meas ..).mul ((bit_meas ..).comp measurable_fst)

theorem contains.keeps (h : contains (plane s ω) x u n b) (l : η^2 ≤ u) (hb : b ≤ stop) :
    bit s η n stop x ω = 1 :=
  indicator_of_mem (show ω ∈ accepted s η n stop x from ⟨h.1,
    (mul_le_mul_of_nonneg_right l (vol_pos n).le).trans h.2.1,h.2.2.trans hb⟩) _

theorem Raises.monotone (h : Raises (plane s ω) x y u n b k) (hb : b ≤ stop) (η : ℝ) :
    u ≤ η^2 + rankResult s η n b stop k x y ω := by
  rcases le_total u (η^2) with e|e
  · exact le_add_of_le_of_nonneg e (rank_nn ..)
  apply le_add_of_nonneg_of_le (sq_nonneg _)
  rw [rankResult,h.1.keeps e hb,h.2.1.keeps e hb,one_mul,one_mul,rankShare,le_div_iff₀ (vol_pos _)]
  obtain ⟨G,hg,kg,vg⟩ := h.2.2
  exact place_ge hg (card_pos.mp (by omega)) kg vg

theorem Divides.monotone (h : Divides s w x y u n b) (η : ℝ) :
    u ≤ η^2 + arcResult s η n b x y w := by
  rcases le_total u (η^2) with e|e
  · exact le_add_of_le_of_nonneg e (arc_nn ..)
  apply le_add_of_nonneg_of_le (sq_nonneg _)
  rw [arcResult,h.1.keeps e le_rfl,mul_one]
  exact h.2

theorem pay_le {a b : ℝ≥0∞} {v : ℝ} (h : 0 < B) (u₀ : u/B ≤ v)
    (d : a*ENNReal.ofReal B ≤ b) :
    a * ENNReal.ofReal u ≤ b * ENNReal.ofReal v := by
  have g := ENNReal.ofReal_le_ofReal ((div_le_iff₀' h).mp u₀)
  rw [ENNReal.ofReal_mul h.le] at g
  apply (mul_le_mul_of_nonneg_left g (zero_le (a := a))).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right d bot_le


def far (s : ℝ) (x : Site) (b : ℕ) : Set World :=
  {w | Long (plane s w.1) x b ∧ ∀ j ∈ range b, w.2 ((plane s w.1)^[j] x) = false}

theorem far_meas (s : ℝ) (x : Site) (b : ℕ) : MeasurableSet (far s x b) := by
  have m (y : Site) : Measurable fun w : World => plane s w.1 y :=
    (measurable_plane s y).comp measurable_fst
  exact (measurable_long m x b).inter (Measurable.forall fun j => measurable_const.imp
    ((measurable_bit measurable_snd (measurable_iterate m x j)).eq_const false)).setOf

variable {t : ℝ} {W : Finset Site} {H : ℕ}

theorem far_le (hs : 0 < s) (ht : 1 ≤ t) (hb : 0 < b) (x : Site) :
    joint s t (far s x b) ≤ ENNReal.ofReal (2*t/b) := by
  rw [joint,Measure.prod_apply (far_meas ..)]
  apply (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (2*t/b)) ?_).trans (by simp)
  filter_upwards [(construction s hs).2.2] with ω h
  by_cases u : Long (plane s ω) x b
  · have e := field_pattern ht (range b) (fun i => (plane s ω)^[i] x)
      ((long_distinct h.1.1 u).mono (Finset.coe_subset.mpr
        (Finset.range_mono (Nat.le_succ _)))) (fun _ => false)
    have k : (fieldLaw t).real (Prod.mk ω ⁻¹' far s x b) = (1-t⁻¹)^b := by
      simpa [far,u,prob,Set.preimage_ofPred_eq] using e
    rw [← ofReal_measureReal (μ := fieldLaw t),k]
    have z := mark_power ht hb
    exact ENNReal.ofReal_le_ofReal (z.trans
      (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
  simp [far,u]

def banned (s : ℝ) (x : Site) (W : Finset Site) (b : ℕ) :=
  (Prod.snd ⁻¹' (dark W)ᶜ : Set World) ∪ far s x b

theorem banned_meas (s : ℝ) (x : Site) (W : Finset Site) (b : ℕ) :
    MeasurableSet (banned s x W b) :=
  ((dark_meas W).compl.preimage measurable_snd).union (far_meas ..)

theorem banned_le (hs : 0 < s) (ht : 1 ≤ t) (hb : 0 < b)
    (hw : W.card ≤ H*2^(2*n)) (v : vol n/t ≤ η) (u : 2*t/b ≤ η) (x : Site) :
    joint s t (banned s x W b) ≤ ENNReal.ofReal ((H+1:ℝ)*η) := by
  have ms : MeasurePreserving Prod.snd (joint s t) (fieldLaw t) := measurePreserving_snd
  apply (measure_union_le ..).trans
  rw [ms.measure_preimage (dark_meas W).compl.nullMeasurableSet]
  apply (add_le_add (mark_risk ht W) (far_le hs ht hb x)).trans
  have p : 0 < t := zero_lt_one.trans_le ht
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [add_mul,one_mul,← div_eq_mul_inv]
  apply add_le_add _ u
  have m : (W.card:ℝ) ≤ H * vol n := by unfold vol;exact_mod_cast hw
  exact (div_le_div_of_nonneg_right m p.le).trans (by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left v (Nat.cast_nonneg _))


end Cover
end Bands
end Marks
end Toth
