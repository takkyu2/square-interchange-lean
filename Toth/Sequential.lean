module

public import Toth.Seam

/-! Normalisation for finite choices that depend on earlier colours. -/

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


section FiniteLaw

variable {ι α : Type*} [Fintype ι] [Fintype α]
  {ρ : ι → ℕ} {f : ι → (ι → α) → α → ℝ}

structure Sequential (ρ : ι → ℕ) (f : ι → (ι → α) → α → ℝ) : Prop where
  mass : ∀ i σ, ∑ a, f i σ a = 1
  past : ∀ i σ τ, (∀ j, ρ j < ρ i → σ j = τ j) → f i σ = f i τ

def replaceOne (i : ι) (z : (ι → α) × α) := (update z.1 i z.2,z.1 i)

omit [Fintype ι] [Fintype α] in
theorem flip_one (i : ι) : Involutive (replaceOne (α := α) i) := by
  rintro ⟨σ,a⟩
  simp [replaceOne]

theorem average (i : ι) (v : (ι → α) → ℝ) :
    (∑ σ, v σ) * Fintype.card α = ∑ σ : ι → α, ∑ a, v (update σ i a) := by
  have e : ∑ z : (ι → α) × α, v z.1 =
      ∑ z : (ι → α) × α, v (update z.1 i z.2) := by
    symm
    exact Fintype.sum_equiv (flip_one i).toPerm _ _ fun _ => rfl
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  rw [Finset.sum_mul]
  simpa [mul_comm] using e

def productOn (f : ι → (ι → α) → α → ℝ) (S : Finset ι) (σ : ι → α) :=
  ∏ i ∈ S, f i σ (σ i)

theorem Sequential.remove (h : Sequential ρ f) (S : Finset ι) (i : ι)
    (a : i ∈ S) (t : ∀ j ∈ S, ρ j ≤ ρ i) :
    (∑ σ, productOn f S σ) * Fintype.card α = ∑ σ, productOn f (S.erase i) σ := by
  rw [average i]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have q (u : α) :
      productOn f S (update σ i u) = f i σ u * productOn f (S.erase i) σ := by
    have v (j) (g : j ∈ S) : f j (update σ i u) = f j σ := by
      apply h.past
      intro l r
      exact update_of_ne (fun e => (e ▸ r).not_ge (t j g)) _ _
    unfold productOn
    rw [← Finset.mul_prod_erase _ _ a,v i a,update_self]
    congr 1
    refine Finset.prod_congr rfl fun j w => ?_
    obtain ⟨b,g⟩ := Finset.mem_erase.mp w
    rw [v j g,update_of_ne b]
  simp_rw [q]
  rw [← Finset.sum_mul,h.mass,one_mul]

theorem Sequential.sum (h : Sequential ρ f) (S : Finset ι) :
    (∑ σ, productOn f S σ) * (Fintype.card α : ℝ)^S.card =
      (Fintype.card α:ℝ)^(Fintype.card ι) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : S.Nonempty
    · obtain ⟨i,a,t⟩ := Finset.exists_max_image S ρ e
      have u := ih _ (Finset.erase_ssubset a)
      rw [← h.remove S i a t,mul_assoc,← pow_succ',
        Finset.card_erase_add_one a] at u
      exact u
    rw [Finset.not_nonempty_iff_eq_empty.mp e]
    simp [productOn]

theorem Sequential.one [Nonempty α] (h : Sequential ρ f) :
    (∑ σ, ∏ i, f i σ (σ i)) = 1 := by
  have z := h.sum Finset.univ
  rw [Finset.card_univ] at z
  have u : 0 < (Fintype.card α:ℝ) := by exact_mod_cast Fintype.card_pos
  exact mul_right_cancel₀ (by positivity : (Fintype.card α:ℝ)^Fintype.card ι ≠ 0)
    (z.trans (one_mul _).symm)

end FiniteLaw
end Layout
end Renewal
end Account
end Room
end Trace
end Toth
