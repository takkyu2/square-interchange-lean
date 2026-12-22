module

public import Toth.OneClock

/-! Keep any bounded set of specified tick names using only polynomially many relabellings. -/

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
namespace KeyEdit

open Toth.Trace.Pace ProbabilityTheory

variable {s : ℝ} {A D : Finset Site} {C : Set Site} {ω ξ : Sample}
  {p v : Score} {x y : Point} {u : Key} {i m n h j : ℕ} {e : Edge}
  {a b : ℝ≥0∞} {t : Pace.Times} {π : Equiv.Perm ℕ}


abbrev Rename := Equiv.Perm ℕ

def optionsFor (n : ℕ) : ℕ → Finset Rename
  | 0 => {Equiv.refl ℕ}
  | m+1 => ((optionsFor n m) ×ˢ Finset.range n).image fun z =>
      z.1.trans (Equiv.swap m (z.1 z.2))

theorem few (n m : ℕ) : (optionsFor n m).card ≤ n^m := by
  induction m with
  | zero => simp [optionsFor]
  | succ m ih =>
    rw [optionsFor,pow_succ]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product,Finset.card_range]
    exact Nat.mul_le_mul_right _ ih

theorem inert (a : m ≤ n) (l : π ∈ optionsFor n m) (b : n ≤ i) : π i = i := by
  induction m generalizing π with
  | zero => simp only [optionsFor,Finset.mem_singleton] at l;rw [l];rfl
  | succ m ih =>
    rw [optionsFor] at l
    obtain ⟨⟨ρ,j⟩,t,rfl⟩ := Finset.mem_image.mp l
    obtain ⟨g,v⟩ := Finset.mem_product.mp t
    have h := ih (by omega) g
    have w : j < n := Finset.mem_range.mp v
    have u : i ≠ ρ j := by
      intro p
      exact (show i ≠ j by omega) (ρ.injective (h.trans p))
    exact (show Equiv.swap m (ρ j) (ρ i) = i by rw [h,Equiv.swap_apply_of_ne_of_ne (by omega) u])

theorem preimage_lt (a : m ≤ n) (l : π ∈ optionsFor n m) (b : i < m) : π.symm i < n := by
  by_contra! o
  have e := inert a l o
  rw [Equiv.apply_symm_apply] at e
  omega

theorem reserve (a : m ≤ n) (b : 0 < n) (F : Finset ℕ) (k : F ⊆ Finset.range n)
    (e : F.card ≤ m) : ∃ π ∈ optionsFor n m, ∀ i ∈ F, π i < m := by
  induction m generalizing F with
  | zero =>
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero e)]
    exact ⟨Equiv.refl _,by simp [optionsFor],by simp⟩
  | succ m ih =>
    by_cases h : F.Nonempty
    · obtain ⟨i,j⟩ := h
      obtain ⟨ρ,g,w⟩ := ih (by omega) (F.erase i) ((Finset.erase_subset ..).trans k)
        (by rw [Finset.card_erase_of_mem j];omega)
      refine ⟨ρ.trans (Equiv.swap m (ρ i)),Finset.mem_image.mpr
        ⟨(ρ,i),Finset.mem_product.mpr ⟨g,k j⟩,rfl⟩,?_⟩
      intro v p
      by_cases y : v = i
      · subst v;simp
      have q := w _ (Finset.mem_erase.mpr ⟨y,p⟩)
      rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne q.ne (ρ.injective.ne y)]
      omega
    obtain ⟨ρ,g,_⟩ := ih (by omega) ∅ (Finset.empty_subset _) (by simp)
    refine ⟨ρ.trans (Equiv.swap m (ρ 0)),Finset.mem_image.mpr
      ⟨(ρ,0),Finset.mem_product.mpr ⟨g,Finset.mem_range.mpr b⟩,rfl⟩,?_⟩
    exact fun i q => (h ⟨i,q⟩).elim

def tickets (h m n : ℕ) := if h ≤ n then optionsFor n m else ∅

def due (s : ℝ) (m : ℕ) :=
  ∫⁻ n : ℕ, ENNReal.ofReal (Real.exp (((m:ℝ)+1)*n)) ∂poissonMeasure (rate s)

theorem due_ne_top (s : ℝ) (m : ℕ) : due s m ≠ ∞ := by
  unfold due
  erw [← ofReal_integral_eq_lintegral_ofReal (poisson_exp (rate s) (m+1))
    (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_ne_top

def allowance (s : ℝ) (m : ℕ) := due s m / atom s m

theorem allowance_ne_top (s : ℝ) (hs : 0 < s) (m : ℕ) : allowance s m ≠ ∞ :=
  ENNReal.div_ne_top (due_ne_top s m) (Toth.Insertion.poisson_pos s hs m)

theorem due_sum (s : ℝ) (m : ℕ) :
    ∑' n : ℕ, ENNReal.ofReal (Real.exp (((m:ℝ)+1)*n)) * atom s n = due s m :=
  (lintegral_countable' _).symm

theorem few_tickets (n m h : ℕ) :
    ((tickets h m n).card:ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-(h:ℝ))) *
      ENNReal.ofReal (Real.exp (((m:ℝ)+1)*n)) := by
  by_cases t : h ≤ n
  · have w : (n:ℝ) ≤ Real.exp n := (le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)
    have g := pow_le_pow_left₀ (by positivity) w m
    rw [← Real.exp_nat_mul] at g
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,tickets,ite_eq_left t,
      ← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    have l : ((optionsFor n m).card:ℝ) ≤ (n:ℝ)^m := by exact_mod_cast few n m
    exact l.trans (g.trans (Real.exp_le_exp.mpr (by
      linarith [show (h:ℝ) ≤ n by exact_mod_cast t])))
  rw [tickets,ite_eq_right t,Finset.card_empty,Nat.cast_zero]
  exact bot_le

def price (s : ℝ) (h m : ℕ) := ENNReal.ofReal (Real.exp (-(h:ℝ))) * allowance s m

theorem budget (s : ℝ) (hs : 0 < s) (h m : ℕ) :
    (∑' n, (tickets h m n).card * atom s n) ≤ price s h m * atom s m := by
  have e : atom s m ≠ 0 := Toth.Insertion.poisson_pos s hs m
  have b : atom s m ≠ ∞ := measure_ne_top _ _
  rw [price,allowance,mul_assoc,ENNReal.div_mul_cancel e b,← due_sum,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (few_tickets ..) bot_le


def sizeAt (ω : Sample) (u : Key) := (ω u.1 u.2).1

def reduce (ω : Sample) (u : Key) (m : ℕ) (π : Rename) :=
  put ω u (m,(ω u.1 u.2).2 ∘ π.symm)

theorem shave (hs : 0 < s) (g : Measurable p) (f : Measurable v) (u : Key)
    (r : ∀ ω, p ω ≠ 0 → h ≤ sizeAt ω u ∧
      p ω ≤ ∑ π ∈ optionsFor (sizeAt ω u) m, v (reduce ω u m π)) :
    (∫⁻ ω, p ω ∂law s) ≤ price s h m * ∫⁻ ω, v ω ∂law s := by
  refine shrink g f u (tickets h m) m (budget s hs h m) ?_
  intro ω n t
  by_cases e : p (put ω u (n,t)) = 0
  · rw [e];exact bot_le
  obtain ⟨y,w⟩ := r _ e
  simp only [sizeAt,put_here] at y
  rw [tickets,ite_eq_left y]
  simpa only [sizeAt,reduce,put_here,put_twice] using w

end KeyEdit
end Renewal
end Account
end Room
end Trace
end Toth
