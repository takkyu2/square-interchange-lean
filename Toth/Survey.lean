module

public import Toth.Sequential

/-! Normalised conditional choice of seams from Poisson counts. -/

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


def ticksOn (s : ℝ) (F : Finset Edge) := sumRings (Finset.range (pieces s) ×ˢ F)

def charge (s : ℝ) (h : ℕ) (F : Finset Edge) (ω : Sample) := min (ticksOn s F ω) h

def factor (s t : ℝ) (h : ℕ) (F : Finset Edge) (ω : Sample) :=
  exp (-t*charge s h F ω)

def normalizer (L : Lattice k D) (σ : Site → Fin (k+1)) (s t : ℝ) (h : ℕ)
    (p : Site) (ω : Sample) :=
  ∑ a, factor s t h (seam L σ p a) ω

def choice (L : Lattice k D) (σ : Site → Fin (k+1)) (s t : ℝ) (h : ℕ)
    (p : Site) (ω : Sample) (a : Fin (k+1)) :=
  factor s t h (seam L σ p a) ω / normalizer L σ s t h p ω

theorem normal_pos (L : Lattice k D) (σ : Site → Fin (k+1)) (s t : ℝ) (h : ℕ)
    (p : Site) (ω : Sample) : 0 < normalizer L σ s t h p ω :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

theorem normal_le (L : Lattice k D) (σ : Site → Fin (k+1)) (s : ℝ) (ht : 0 ≤ t)
    (h : ℕ) (p : Site) (ω : Sample) : normalizer L σ s t h p ω ≤ k+1 := by
  refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans ?_
  · exact fun _ _ => exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ht) (by positivity))
  simp

theorem choice_pos : 0 < choice L σ s t h p ω a₀ := div_pos (exp_pos _) (normal_pos ..)

theorem choice_le : choice L σ s t h p ω a₀ ≤ 1 :=
  (div_le_one (normal_pos ..)).mpr
    (Finset.single_le_sum (f := fun a => factor s t h (seam L σ p a) ω)
      (fun _ _ => (exp_pos _).le) (Finset.mem_univ a₀))

abbrev Survey (L : Lattice k D) := ↥L.labels → Fin (k+1)

def extend (σ : Survey L) (x : Site) : Fin (k+1) :=
  if a : x ∈ L.labels then σ ⟨x,a⟩ else 0

@[simp] theorem given (σ : Survey L) (p : L.labels) : extend σ p.val = σ p :=
  dite_eq_left p.property

def lawOf (L : Lattice k D) (s t : ℝ) (h : ℕ) (ω : Sample) (p : L.labels)
    (σ : Survey L) := choice L (extend σ) s t h p.val ω

theorem sequential (L : Lattice k D) (s t : ℝ) (h : ℕ) (ω : Sample) :
    Sequential (fun p => colour p.val) (lawOf L s t h ω) := by
  constructor
  · intro p σ
    unfold lawOf choice
    rw [← Finset.sum_div]
    exact div_self (normal_pos ..).ne'
  intro p σ τ y
  have g : earlier L p.val (extend σ) (extend τ) := by
    intro q a b
    simpa using (show extend σ (⟨q,a⟩ : L.labels).val = extend τ (⟨q,a⟩ : L.labels).val by
      rw [given,given,y ⟨q,a⟩ b])
  funext j
  simp only [lawOf,choice,normalizer,g.fixed]

def share (L : Lattice k D) (σ : Site → Fin (k+1)) (s t : ℝ) (h : ℕ) (ω : Sample) :=
  ∏ p ∈ L.labels, choice L σ s t h p ω (σ p)

theorem share_pos : 0 < share L σ s t h ω :=
  Finset.prod_pos fun _ _ => choice_pos

theorem share_le : share L σ s t h ω ≤ 1 :=
  by
    unfold share
    exact (Finset.prod_le_prod₀ (g := fun _ => 1) (fun _ _ => choice_pos.le)
      (fun _ _ => choice_le)).trans (by simp)

theorem shares (L : Lattice k D) (s t : ℝ) (h : ℕ) (ω : Sample) :
    ∑ σ : Survey L, share L (extend σ) s t h ω = 1 := by
  refine Eq.trans ?_ (sequential L s t h ω).one
  refine Finset.sum_congr (by ext;simp) fun σ _ => ?_
  rw [share,← Finset.prod_attach]
  rw [Finset.attach_eq_univ]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [given];rfl

theorem charge_meas (s : ℝ) (h : ℕ) (F : Finset Edge) : Measurable (charge s h F) :=
  (Shell.sum_meas _).min measurable_const

theorem factor_meas (s t : ℝ) (h : ℕ) (F : Finset Edge) : Measurable (factor s t h F) :=
  (measurable_const.mul ((measurable_of_countable (fun x : ℕ => (x:ℝ))).comp (charge_meas s h F))).exp

theorem share_meas (L : Lattice k D) (σ : Site → Fin (k+1)) (s t : ℝ) (h : ℕ) :
    Measurable (share L σ s t h) :=
  Finset.measurable_fun_prod _ fun _ _ => (factor_meas ..).div
    (Finset.measurable_fun_sum _ fun _ _ => factor_meas ..)


def priceWeight (L : Lattice k D) (σ : Site → Fin (k+1)) (s t : ℝ) (h : ℕ) (ω : Sample) :=
  ENNReal.ofReal (share L σ s t h ω)

theorem priceWeight_meas (L : Lattice k D) (σ : Site → Fin (k+1)) (s t : ℝ) (h : ℕ) :
    Measurable (priceWeight L σ s t h) := (share_meas ..).ennreal_ofReal

theorem priceWeight_le : priceWeight L σ s t h ω ≤ 1 :=
  (ENNReal.ofReal_le_ofReal share_le).trans ENNReal.ofReal_one.le

theorem price_finite (L : Lattice k D) (σ : Site → Fin (k+1)) (s t : ℝ) (h : ℕ) :
    Weight s (priceWeight L σ s t h) := by
  refine ⟨priceWeight_meas ..,ne_top_of_le_ne_top ?_ (lintegral_mono (g := fun _ => 1)
    fun _ => priceWeight_le)⟩
  simp

theorem price_sum (L : Lattice k D) (s t : ℝ) (h : ℕ) (ω : Sample) :
    ∑ σ : Survey L, priceWeight L (extend σ) s t h ω = 1 := by
  unfold priceWeight
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => share_pos.le),shares,ENNReal.ofReal_one]

theorem sum_law (L : Lattice k D) (s t : ℝ) (h : ℕ) :
    Measure.sum (fun σ : Survey L => weighted s (priceWeight L (extend σ) s t h)) = law s := by
  apply Measure.ext
  intro E e
  rw [Measure.sum_apply _ e,tsum_fintype]
  simp_rw [weighted,withDensity_apply _ e]
  rw [← lintegral_finsetSum _ (fun _ _ => priceWeight_meas ..)]
  simp [price_sum]

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
