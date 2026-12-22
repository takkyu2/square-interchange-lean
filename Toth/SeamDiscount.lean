module

public import Toth.RepairPatch

/-! Gain from the least loaded trial and from the exponentially tilted selection. -/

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


variable {S T U₁ : Finset Site} {ρ : Signal}

theorem disjoint_counts {α : Type*} {E : Finset α} {G : α → Finset Edge}
    (d : (↑E : Set α).PairwiseDisjoint G) (a : ∀ i ∈ E, G i ⊆ J) (s : ℝ) (ω : Sample) :
    ∑ i ∈ E, ticksOn s (G i) ω ≤ ticksOn s J ω := by
  let Y := fun i => keysOn s (G i)
  have k : (↑E : Set α).PairwiseDisjoint Y := by
    intro i u j v e
    exact Finset.disjoint_left.mpr fun _ p q => Finset.disjoint_left.mp (d u v e)
      (Finset.mem_product.mp p).2 (Finset.mem_product.mp q).2
  have b : E.biUnion Y ⊆ keysOn s J := by
    intro z l
    obtain ⟨i,m,n⟩ := Finset.mem_biUnion.mp l
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp n).1,a i m (Finset.mem_product.mp n).2⟩
  have c := Finset.sum_le_sum_of_subset (f := fun z : Key => (ω z.1 z.2).1) b
  rw [Finset.sum_biUnion k] at c
  exact c

theorem least_seam (a : p ∈ L.labels) (h : ℕ) (s : ℝ) (ω : Sample) :
    ∃ i, k * charge s h (seam L σ p i) ω ≤ ticksOn s (patch L σ p) ω := by
  obtain ⟨i,_,l⟩ := Finset.exists_min_image Finset.univ (fun j => ticksOn s (seam L σ p j) ω)
    Finset.univ_nonempty
  refine ⟨i,le_trans ?_ (disjoint_counts (E := Finset.univ) (G := seam L σ p)
    (fun _ _ _ _ e => seam_disjoint e) (fun _ _ => patch_seam a _) s ω)⟩
  refine le_trans ?_ (Finset.sum_le_sum (f := fun _ => ticksOn s (seam L σ p i) ω) l)
  rw [Finset.sum_const,smul_eq_mul,Finset.card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul (Nat.le_succ _) (min_le_left ..)

theorem price_upper (a : p ∈ L.labels) :
    choice L σ s k h p ω (σ p) ≤ exp ((ticksOn s (patch L σ p) ω:ℝ) -
      k * (charge s h (selected L σ p) ω:ℝ)) := by
  obtain ⟨i,y⟩ := least_seam (σ := σ) a h s ω
  have u : factor s k h (seam L σ p i) ω ≤ normalizer L σ s k h p ω :=
    Finset.single_le_sum (f := fun i => factor s k h (seam L σ p i) ω)
      (fun _ _ => (exp_pos _).le) (Finset.mem_univ i)
  refine (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) u).trans ?_
  unfold selected
  rw [← Real.exp_sub,exp_le_exp]
  have z : (k:ℝ) * charge s h (seam L σ p i) ω ≤ ticksOn s (patch L σ p) ω := by
    exact_mod_cast y
  linarith

theorem power_product {m l i j : ℕ} (t : 0 < m) (u : i+j ≤ l) :
    m^i * m^j ≤ m^l :=
  (pow_add m i j).symm.le.trans (Nat.pow_le_pow_right t u)

theorem surge (r : Garden.Regular g) (d : k ≤ g.m) (p : Site) (ρ : Signal) :
    k * rateAt g ρ p ≤ k * min (ρ.count p) g.h + 2 * ρ.count p +
      (if ρ.bad p then k*g.h*g.K else 0) := by
  have a := r.order
  have e := r.level
  have h : k*g.h ≤ g.m^2 := by rw [sq];exact Nat.mul_le_mul d a
  have b : g.K ≤ g.m^1600 := by have := r.volume;omega
  have u : k*g.h * (if g.m^59 < ρ.count p then g.m^20 else 0) ≤ ρ.count p := by
    split
    next y =>
      refine (Nat.mul_le_mul_right _ h).trans (le_trans ?_ y.le)
      rw [← pow_add]
      exact Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) e) (by decide)
    simp
  have v : k*g.h * (if g.m^2900 < ρ.count p then g.K else 0) ≤ ρ.count p := by
    split
    next y =>
      refine (Nat.mul_le_mul h b).trans (le_trans ?_ y.le)
      exact power_product (lt_of_lt_of_le (by decide) e) (by decide)
    simp
  rw [rateAt,extra,mul_add,← mul_assoc k,mul_add (k*g.h),mul_add (k*g.h)]
  by_cases t : ρ.bad p <;> simp only [t,ite_true,ite_false,mul_zero] <;> omega

def alerts (L : Lattice k D) (σ : Site → Fin (k+1)) (s : ℝ) (g : Gauge) (S : Finset Site)
    (ω : Sample) := S.filter (information L σ g s ω).bad

def intensity (k : ℕ) (g : Gauge) := k*g.h*g.K

def energy (L : Lattice k D) (σ : Site → Fin (k+1)) (s : ℝ) (g : Gauge) (S : Finset Site)
    (ω : Sample) := mass (rateAt g (information L σ g s ω)) S

theorem single_gain (z : Garden.Regular g) (u : k ≤ g.m) (a : p ∈ L.labels) :
    choice L σ s k g.h p ω (σ p) ≤ exp (3*(ticksOn s (patch L σ p) ω:ℝ) +
      (if (information L σ g s ω).bad p then (intensity k g:ℝ) else 0) -
      k * (rateAt g (information L σ g s ω) p:ℝ)) := by
  refine (price_upper a).trans (exp_le_exp.mpr ?_)
  have t := surge z u p (information L σ g s ω)
  have c : ticksOn s (selected L σ p) ω ≤ ticksOn s (patch L σ p) ω := by
    simpa using disjoint_counts (G := fun _ : Unit => selected L σ p) (E := {()})
      (by simp) (fun _ _ => patch_seam a _) s ω
  rw [show (information L σ g s ω).count p = ticksOn s (selected L σ p) ω from rfl] at t
  unfold intensity charge
  have y := Nat.cast_le (α := ℝ) |>.mpr t
  push_cast at y
  have c' := Nat.cast_le (α := ℝ) |>.mpr c
  push_cast
  linarith

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
