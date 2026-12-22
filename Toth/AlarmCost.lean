module

public import Toth.LocalShare

/-! A uniform price for the extreme-gap alternative on many disjoint patches. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

namespace Account

open Slots Slots.Cuts MeasureTheory Wiring Records Records.Given
open scoped ENNReal

namespace Renewal
namespace Layout

open Budgeting Billing

variable {k i j l m r : ℕ} {s : ℝ} {u v w a b : ℤ} {D A B : Finset Site}
  {x y z p q : Site} {C : Set Site} {ω ξ : Sample}

variable {L : Lattice k D} {σ τ : Site → Fin (k+1)}

open Real
variable {e : Edge} {a₀ a₁ : Fin (k+1)}

variable {h : ℕ} {t : ℝ} {F J : Finset Edge}
open Pace

variable {W H Y G Z : Group} {X : Set Sample} {d : ℕ} {a' : ℝ} {I : Type*} {f : Site → I}


variable {g : Garden.Gauge} {U V I₀ B₀ : Finset Site} {R N : ℕ}

open Garden


variable {S T : Finset Site} {n : ℕ}

theorem alarm_size (z : Base s g.m d) (a : Garden.Regular g) (h : k ≤ g.m) :
    (intensity k g:ℝ) + 1 + (g.m + (g.m:ℝ)) ≤ (g.m:ℝ)^3000 := by
  have b : (intensity k g:ℝ) ≤ (g.m:ℝ)^1602 := by
    have v : g.K ≤ g.m^1600 := by have := a.volume;omega
    exact_mod_cast (show intensity k g ≤ g.m^1602 from
      (Nat.mul_le_mul (Nat.mul_le_mul h a.order) v).trans (by
        rw [← sq,← pow_add]))
  exact (((show Level g.m 1602 (intensity k g) from ⟨z.two,by positivity,b⟩).add z.c1).add
    (z.M.add z.M)).up (by decide)

theorem alarm_tail (z : Base s g.m d) (a : Garden.Regular g) (h : k ≤ g.m)
    (l : (walls A).card + 1 ≤ g.m) :
    (law s).real {ω | ¬ Separated s A ω (extreme g.m)} ≤ exp (-(intensity k g:ℝ)) := by
  let n := g.m^3000
  have e := alarm_size z a h
  have e₀ : (walls A).card ≤ g.m := by omega
  have e₁ := Nat.cast_le (α := ℝ) |>.mpr e₀
  have t : (law s).real {ω | ¬ Shell.Bound s (walls A) n ω} ≤
      exp (-(intensity k g:ℝ)-1) := by
    refine (Shell.bound_loss ..).trans ((mul_le_mul_of_nonneg_right
      (le_trans (mul_le_mul_of_nonneg_left e₁ (Nat.cast_nonneg _)) ((z.P.mul z.M).exponential z
        (by decide))) (exp_pos _).le).trans ?_)
    rw [← exp_add,exp_le_exp]
    unfold n
    rw [Nat.cast_pow]
    linarith [(le_abs_self _).trans z.tilt]
  have b : (law s).real (Shell.failed s n (extreme g.m) A) ≤ exp (-(intensity k g:ℝ)-1) := by
    have y := z.step_pos
    refine (Shell.failed_bound (by unfold extreme Renewal.width; positivity) ..).trans ?_
    have v := (z.ref (i := 3000) (j := 1) le_rfl (by decide)).mesh
    have l' : (pieces s:ℝ) * (((walls A).card * (n:ℝ))^2 * (2*gridStep g.m)) ≤ 1 := by
      refine le_trans (b := pieces s * (((g.m:ℝ) * n)^2 * (2*gridStep g.m))) ?_ ?_
      · gcongr
      refine (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr zero_le_one)).trans v
    unfold extreme Renewal.width
    rw [← mul_assoc 2,← mul_assoc _ (2*gridStep _),← mul_assoc]
    refine (mul_le_of_le_one_left (exp_pos _).le l').trans (exp_le_exp.mpr ?_)
    rw [Nat.cast_pow]
    linarith [z.increasing (show 3000 ≤ 30000 by decide),z.one]
  have sub : {ω | ¬ Separated s A ω (extreme g.m)} ⊆
      {ω | ¬ Shell.Bound s (walls A) n ω} ∪ Shell.failed s n (extreme g.m) A := by
    intro ω y
    by_cases p : Shell.Bound s (walls A) n ω
    · exact .inr fun q => y (fun i h => (q i h).live (p i h))
    exact .inl p
  refine (measureReal_mono sub).trans ((measureReal_union_le ..).trans ((add_le_add t b).trans ?_))
  rw [← mul_two]
  exact (mul_le_mul_of_nonneg_left (show 2 ≤ exp 1 by linarith [add_one_le_exp 1])
    (exp_pos _).le).trans (by rw [← exp_add,sub_add_cancel])

def alarm (L : Lattice k D) (σ : Site → Fin (k+1)) (s : ℝ) (g : Gauge) (p : Site) :=
  {ω | (information L σ g s ω).bad p}

theorem alarm_local (a : p ∈ L.labels) :
    OnEdges (patch L σ p) (fun ω => ω ∈ alarm L σ s g p) := by
  intro ω ξ h
  apply propext
  exact not_congr ⟨fun y i j => gapped_fixed (y i j)
    (fun _ e => h _ _ (patch_self a (Finset.mem_filter.mp e).1)),
    fun y i j => gapped_fixed (y i j)
      (fun _ e => (h _ _ (patch_self a (Finset.mem_filter.mp e).1)).symm)⟩

theorem all_alarms (q : Normal s t k h g.m) (r : Garden.Regular g)
    (a : T ⊆ L.labels) (u : (↑T : Set Site).PairwiseDisjoint (patch L σ)) :
    (law s).real (⋂ p ∈ T, alarm L σ s g p) ≤ exp (-(T.card * (intensity k g:ℝ))) := by
  have z := q.base
  have e : k ≤ g.m := by have := z.diam; omega
  rw [Records.Given.simultaneous (E := alarm L σ s g) s u (fun _ _ =>
    (measurableSet_setOfPred.mpr (separated_meas ..)).compl) (fun _ w => alarm_local (a w))]
  refine (Finset.prod_le_prod₀ (g := fun _ => exp (-(intensity k g:ℝ)))
    (fun _ _ => measureReal_nonneg) (fun p w =>
      alarm_tail z r e (dims (σ := σ) z q.size (a w)).sides)).trans ?_
  rw [Finset.prod_const,← Real.exp_nat_mul,mul_neg]

theorem alerts_probability (q : Normal s t k h g.m) (r : Garden.Regular g)
    (a : S ⊆ L.labels) (n : ℕ) :
    law s (manyAlerts L σ s g S n) ≤ expFee ((S.card:ℝ) - discount k n) := by
  let Y := S.powerset.filter fun T : Finset Site =>
    (↑T : Set Site).PairwiseDisjoint (patch L σ) ∧ discount k n ≤ T.card * (intensity k g:ℝ)
  have sub : manyAlerts L σ s g S n ⊆ ⋃ T ∈ Y, ⋂ i ∈ T, alarm L σ s g i := by
    rintro ω ⟨T,u,j,b,i⟩
    exact mem_iUnion₂.mpr ⟨T,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr u,j,b⟩,
      mem_iInter₂.mpr fun _ y => (Finset.mem_filter.mp (i y)).2⟩
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono sub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le ..).trans (le_trans
      (b := ∑ _ ∈ Y, exp (-discount k n)) ?_ ?_)))
  · refine Finset.sum_le_sum fun T y => ?_
    obtain ⟨e,j,p⟩ := Finset.mem_filter.mp y
    exact (all_alarms q r ((Finset.mem_powerset.mp e).trans a) j).trans
      (exp_le_exp.mpr (neg_le_neg p))
  rw [Finset.sum_const,nsmul_eq_mul,sub_eq_add_neg,exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  refine (Nat.cast_le.mpr (show Y.card ≤ S.powerset.card from Finset.card_filter_le _ _)).trans ?_
  rw [Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_one (S.card:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _

theorem alerts_reset (m : replace (eraser L σ S) ω ξ ∈ manyAlerts L σ s g S n)
    (a : S ⊆ L.labels) : ξ ∈ manyAlerts L σ s g S n := by
  obtain ⟨T,u,v,l,b⟩ := m
  refine ⟨T,u,v,l,?_⟩
  intro p j
  have k := alarm_local (σ := σ) (s := s) (g := g) (a (u j))
    (replace (eraser L σ S) ω ξ) ξ (fun _ _ h => by simp [replace,patch_sub (u j) h])
  exact Finset.mem_filter.mpr ⟨u j,Eq.mp k (Finset.mem_filter.mp (b j)).2⟩

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
