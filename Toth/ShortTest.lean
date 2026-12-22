module

public import Toth.Lengths
public import Toth.Fields
import Mathlib.Tactic.Linarith

/-! Exceptions when the complement of an active interval is tested by short cycles. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Cycles


def tiny (a : ℝ) : Set Loop := {C | (C.card:ℝ) < a}

def trouble (π : Site → Site) (x : Site) (a : ℝ) (b : ℕ) (ξ : Mask) :=
  (∃ j ∈ Finset.range (⌈a⌉₊+1), ξ (π^[j] x) = true) ∨
    (Long π x b ∧ ∀ j ∈ Finset.range b, ξ (π^[j] x) = false)

def broken (s a : ℝ) (b : ℕ) (x : Site) :=
  {w : World | trouble (plane s w.1) x a b w.2}

def flag (s a : ℝ) (b : ℕ) (x : Site) := (broken s a b x).indicator (1 : World → ℝ)

def penalty (t a : ℝ) (b : ℕ) := (⌈a⌉₊+1:ℕ)*t⁻¹ + (1-t⁻¹)^b

variable {s t a : ℝ} {x : Site} {π : Site → Site} {b : ℕ} {ξ : Mask}

theorem trouble_prob (ht : 1 ≤ t) (hf : Injective π) (x : Site) (a : ℝ) (b : ℕ) :
    (fieldLaw t).real {ξ | trouble π x a b ξ} ≤ penalty t a b := by
  let B := fun i : ℕ => {ξ : Mask | ξ (π^[i] x) = true}
  let A := {ξ : Mask | Long π x b ∧ ∀ j ∈ Finset.range b, ξ (π^[j] x) = false}
  have e : {ξ | trouble π x a b ξ} = (⋃ i ∈ Finset.range (⌈a⌉₊+1), B i) ∪ A := by
    ext ξ; simp only [trouble,A,B,mem_iUnion,mem_union,mem_ofPred_eq,exists_prop]
  rw [e]
  refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (measureReal_biUnion_finset_le _ B).trans ?_
    have h (i : ℕ) : (fieldLaw t).real (B i) = t⁻¹ := by
      have mp := measurePreserving_eval_infinitePi (fun _ : Site => coin t) (π^[i] x)
      exact (mp.measureReal_preimage (measurableSet_singleton true).nullMeasurableSet).trans
        (coin_prob ht true)
    simp only [h,Finset.sum_const,Finset.card_range,nsmul_eq_mul,le_refl]
  by_cases hl : Long π x b
  · have hd := (long_distinct hf hl).mono
      (Finset.coe_subset.mpr (Finset.range_mono (Nat.le_succ b)))
    refine le_trans (measureReal_mono (show A ⊆ {ξ | ∀ j ∈ Finset.range b, ξ (π^[j] x) = false} from fun ξ he => he.2) (measure_ne_top _ _)) ?_
    rw [field_pattern ht _ _ hd (fun _ => false),Finset.prod_const,Finset.card_range]
    exact le_rfl
  rw [show A = ∅ by ext; simp [A,hl],measureReal_empty]
  exact pow_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht)) _

theorem broken_meas (s a : ℝ) (b : ℕ) (x : Site) : MeasurableSet (broken s a b x) := by
  have h (j) : Measurable fun w : World => w.2 ((plane s w.1)^[j] x) :=
    measurable_bit measurable_snd ((measurable_iterate (measurable_plane s) x j).comp measurable_fst)
  have l : Measurable fun w : World => Long (plane s w.1) x b :=
    measurableSet_setOfPred.mp ((measurable_long (measurable_plane s) x b).preimage measurable_fst)
  exact ((Measurable.exists fun j => measurable_const.and ((h j).eq_const true)).or
    (l.and (Measurable.forall fun j => measurable_const.imp ((h j).eq_const false)))).setOf

theorem flag_mem (s t a : ℝ) (b : ℕ) (x : Site) : MemLp (flag s a b x) 2 (joint s t) :=
  (memLp_const (1:ℝ)).indicator (broken_meas ..).nullMeasurableSet

theorem flag_mean (hs : 0 < s) (ht : 1 ≤ t) (a : ℝ) (b : ℕ) (x : Site) :
    (∫ w, flag s a b x w ^ 2 ∂joint s t) ≤ penalty t a b := by
  have e : (fun w => flag s a b x w ^ 2) = flag s a b x := by
    funext w
    simp [flag,indicator]
  have hm := broken_meas s a b x
  have hi : Integrable (flag s a b x) ((law s).prod (fieldLaw t)) :=
    (flag_mem ..).integrable (by norm_num)
  rw [e,joint,integral_prod _ hi]
  have eq : (∫ _ : Sample, penalty t a b ∂law s) = penalty t a b := by simp
  refine le_trans (integral_mono_ae hi.integral_prod_left (integrable_const _) ?_) eq.le
  filter_upwards [(construction s hs).2.2] with ω hω
  have m : MeasurableSet {ξ | trouble (plane s ω) x a b ξ} :=
    hm.preimage (measurable_const.prodMk (measurable_id (α := Mask)) :
      Measurable fun ξ => (ω,ξ))
  change (∫ ξ, {ξ | trouble (plane s ω) x a b ξ}.indicator (1 : Mask → ℝ) ξ ∂fieldLaw t) ≤ _
  rw [integral_indicator_one m]
  exact trouble_prob ht hω.1.1 _ _ _


variable {I : Finset Site} {w : World}

theorem tiny_absent (hx : x ∈ I) (h : loop π x ∈ loops π I b (tiny a))
    (he : ¬trouble π x a b ξ) : ¬Seen π ξ x := by
  obtain ⟨hp,_,hk⟩ := (present hx).mp h
  change ((loop π x).card:ℝ) < a at hk
  rw [loop_card] at hk
  rintro ⟨j,hj⟩
  have l := Nat.mod_lt j hp
  have u := Nat.cast_lt (α := ℝ) |>.mp (hk.trans_le (Nat.le_ceil _))
  exact he (.inl ⟨j % minimalPeriod π x,Finset.mem_range.mpr (by omega),
    by rwa [(isPeriodicPt_minimalPeriod π x).iterate_mod_apply]⟩)

theorem active_if_long (h : Long (plane s w.1) x b)
    (he : w ∉ broken s a b x) (k : forward s false x w ≠ x ↔ previous s false x w ≠ x) :
    active s x w := by
  have h1 : w.2 x = false := Bool.eq_false_iff.mpr fun m => he
    (.inl ⟨0,Finset.mem_range.mpr (by omega),m⟩)
  have h2 : Seen (plane s w.1) w.2 x := by
    by_contra hn
    exact he (.inr ⟨h,fun j _ => Bool.eq_false_iff.mpr fun m => hn ⟨j,m⟩⟩)
  exact ⟨k.mp (opened_iff.mpr ⟨h1,h2⟩),opened_iff.mpr ⟨h1,h2⟩⟩

def presentBit (I : Finset Site) (b : ℕ) (E : Set Loop) (π : Site → Site) (x : Site) : ℝ :=
  if loop π x ∈ loops π I b E then 1 else 0

theorem point_error (hx : x ∈ I) (k : forward s false x w ≠ x ↔ previous s false x w ≠ x)
    (a : ℝ) (b : ℕ) :
    |1-z s x w-presentBit I b (tiny a) (plane s w.1) x| ≤
      presentBit I b (large a) (plane s w.1) x + flag s a b x w := by
  have abs1 : |1-z s x w-presentBit I b (tiny a) (plane s w.1) x| ≤ 1 := by
    unfold z presentBit
    split_ifs <;> norm_num
  by_cases he : w ∈ broken s a b x
  · rw [flag,indicator_of_mem he,Pi.one_apply]
    exact abs1.trans (le_add_of_nonneg_left (by unfold presentBit; split <;> norm_num))
  rw [flag,indicator_of_notMem he,add_zero]
  by_cases hm : loop (plane s w.1) x ∈ loops (plane s w.1) I b (large a)
  · simpa only [presentBit,ite_eq_left hm] using abs1
  unfold presentBit
  rw [ite_eq_right hm]
  split
  · rename_i m
    have n : ¬active s x w := fun h => tiny_absent hx m he (opened_iff.mp h.2).2
    simp [z,n]
  rename_i m
  have hl : Long (plane s w.1) x b := by
    intro i hi e
    have p : IsPeriodicPt (plane s w.1) (i+1) x := e
    have g := p.minimalPeriod_pos (by omega)
    have u := (p.minimalPeriod_le (by omega)).trans hi
    rcases le_or_gt a ((loop (plane s w.1) x).card:ℝ) with d|d
    · exact hm ((present hx).mpr ⟨g,u,d⟩)
    exact m ((present hx).mpr ⟨g,u,d⟩)
  simp [z,active_if_long hl he k]

theorem sum_error (hs : 0 < s) (ht : 1 ≤ t) (I : Finset Site) (a : ℝ) (b : ℕ) :
    ∀ᵐ w ∂joint s t, |(I.card:ℝ) - (∑ x ∈ I, z s x w) - raw s I b (tiny a) w.1| ≤
      raw s I b (large a) w.1 + ∑ x ∈ I, flag s a b x w := by
  filter_upwards [ae_all_iff.mpr (live_both hs ht)] with w h
  have hh := Finset.sum_le_sum (s := I) (fun x hx => point_error hx (h x) a b)
  have v := (Finset.abs_sum_le_sum_abs _ _).trans hh
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.sum_add_distrib]
    at v
  rw [raw,raw,total_eq,total_eq]
  exact v

end Cycles
end Marks
end Toth
