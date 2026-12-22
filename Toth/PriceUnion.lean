module

public import Toth.NamedPivot

/-! Sum of the capped charges. Disjointness of the pivot rooms avoids a domain size factor. -/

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


open KeyEdit

variable {T : Site → PairTest} {V₀ : Finset Site → Point → Bool}
  {E F₀ : Event} {μ : Measure Sample}

def mergeEvents (U : Site → Event) : Event := fun z => ⋃ p, U p z

theorem sum_events (U : Site → Event) (m : ∀ p, Known (U p))
    (d : ∀ z ω p q, ω ∈ U p z → ω ∈ U q z → p = q) (μ : Measure Sample) :
    (∑' p, weight μ (U p)) = weight μ (mergeEvents U) := by
  unfold KeyEdit.weight mergeEvents
  rw [tsum_comm]
  exact tsum_congr fun z => (measure_iUnion (fun i j a => Set.disjoint_left.mpr fun ω v u =>
    a (d _ ω _ _ v u)) (fun i => m i z)).symm

def Specified (c : Site → Site) (V : Finset Site → Point → Bool) (T : Site → PairTest) :=
  ∀ p H z P Q, T p H z P Q → p ∉ H ∧ Named c (V H) P Q p

def limited (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (N : ℕ) (T : Site → PairTest) (p : Site) :=
  trim (localKeys L σ g s p) N (recorded L σ g s C id (T p))

theorem known_limited (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (N : ℕ) (T : Site → PairTest) (p : Site) :
    Known (limited L σ g s C N T p) :=
  (known_recorded L σ g s C id (T p)).trimmed _ _

theorem Specified.charged (j : Specified (owner L σ) V₀ T) (hs : 0 < s) (b : 6 < N)
    (v : ∀ p, Invariant (T p))
    (a : ∀ z, E z ⊆ mergeEvents (fun p => recorded L σ g s C id (T p)) z) :
    weight (weighted s (priceWeight L σ s t h)) E ≤
      exteriorFactor s g k N * weight (weighted s (priceWeight L σ s t h))
        (mergeEvents (limited L σ g s C N T)) := by
  let μ := weighted s (priceWeight L σ s t h)
  let U := limited L σ g s C N T
  have d : ∀ z ω p q, ω ∈ U p z → ω ∈ U q z → p = q := by
    rintro z ω p q ⟨_,P,Q,r,u,l⟩ ⟨_,P',Q',r',u',l'⟩
    obtain rfl := r.unique r'
    obtain rfl := u.unique u'
    exact (j _ _ _ _ _ l).2.unique (j _ _ _ _ _ l').2
  rw [← sum_events U (known_limited L σ g s C N T) d,← ENNReal.tsum_mul_left]
  exact (weight_cover μ (fun p => recorded L σ g s C id (T p)) a).trans
    (tsum_le_tsum fun p => trim_recorded hs injective_id (v p) b p)

theorem Specified.good (j : Specified (owner L σ) V₀ T) (z : Point × Point)
    (a : ω ∈ mergeEvents (limited L σ g s C N T) z) :
    PivotOk L σ g s C id (fun H _ => V₀ H) N z.1 z.2 ω := by
  obtain ⟨p,t,P,Q,r,u,l⟩ := Set.mem_iUnion.mp a
  obtain ⟨v,m⟩ := j _ _ _ _ _ l
  intro x y b
  have e : owner L σ x.1 = p := m.picked r u b
  rw [e]
  exact ⟨v,t⟩

def ordinaryFactor (s : ℝ) (g : Gauge) (k N : ℕ) :=
  exteriorFactor s g k N * payment g.m k

theorem Specified.pay (j : Specified (owner L σ) V₀ T) (hs : 0 < s) (b : 6 < N)
    (n : Normal s t k h g.m) (w : FewCuts C (Scores L σ id)) (r : FitsGauge g s k N)
    (v : ∀ p, Invariant (T p))
    (a : ∀ z, E z ⊆ mergeEvents (fun p => recorded L σ g s C id (T p)) z)
    (d : Known F₀)
    (u : ∀ z ω, ω ∈ mergeEvents (limited L σ g s C N T) z →
      Adaptive L σ g s C id (fun H _ => V₀ H) z.1 z.2 (F₀ z) ω) :
    weight (weighted s (priceWeight L σ s t h)) E ≤ ordinaryFactor s g k N *
      weight (weighted s (priceWeight L σ s t h)) F₀ := by
  rw [ordinaryFactor,mul_assoc]
  refine (j.charged hs b v a).trans (mul_le_mul_of_nonneg_left ?_ bot_le)
  unfold KeyEdit.weight
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun z => adaptive_price injective_id n w r (fun _ => j.good z)
    (u z) (MeasurableSet.iUnion (fun p => known_limited L σ g s C N T p z)) (d z)

theorem weighted_law (L : Lattice k D) (s t : ℝ) (h : ℕ) (a : Known E) :
    weight (law s) E = ∑' σ : Survey L, weight (weighted s (priceWeight L (extend σ) s t h)) E :=
  (congrArg (fun μ => KeyEdit.weight μ E) (sum_law L s t h).symm).trans (weight_sum _ a)

theorem sum_comparison (L : Lattice k D) {K : ℝ≥0∞} (a : Known E) (d : Known F₀)
    (u : ∀ σ : Survey L, weight (weighted s (priceWeight L (extend σ) s t h)) E ≤
       K * weight (weighted s (priceWeight L (extend σ) s t h)) F₀) :
    weight (law s) E ≤ K * weight (law s) F₀ := by
  rw [weighted_law L s t h a,weighted_law L s t h d,← ENNReal.tsum_mul_left]
  exact tsum_le_tsum u

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
