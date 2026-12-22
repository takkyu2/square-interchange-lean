module

public import Toth.Revealed

/-! A probability comparison for a prescribed repair region with a sparse set of required interior links. -/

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


variable {S T : Finset Site} {P n : ℕ} {E : Finset Edge} {Y₀ : Set Sample}

open Staging

theorem need_meas (s : ℝ) (F E : Finset Edge) (P : ℕ) (J : Finset Edge) :
    MeasurableSet {ω | need s F E P ω = J} := by
  let u (ω : Sample) (e : ↥E) := tally s ω e
  have a : Measurable u := Measurable.of_eval fun e => Finset.measurable_fun_sum _
    fun i _ => (show Measurable fun ω : Sample => (ω i e.val).1 from KeyEdit.known_size (i,e.val))
  refine countable_event a ?_
  intro ω r ξ y
  refine Eq.trans ?_ r
  refine Finset.filter_congr fun e t => ?_
  have w : tally s ξ e = tally s ω e := congrFun y ⟨e,t⟩
  rw [w]

def setupFee (s : ℝ) (g : Gauge) (k N P i j n : ℕ) : ℝ :=
  (i * patchSize k + j:ℕ) * edgeRate s g.m N + fieldPrice k P i j n g.l

def regionFee (s : ℝ) (g : Gauge) (k N P i j n : ℕ) : ℝ :=
  j * log 2 + (setupFee s g k N P i j n + inputPrice s k i n)

structure RepairAt (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge)
    (s : ℝ) (S B : Finset Site) (n N : ℕ) (ω : Sample) : Prop where
  plan : ∃ z, repair g L.labels (information L σ g s ω) z S B
  amount : energy L σ s g S ω = n
  cap : cappedAt s L σ (Garden.region g L.labels S B) N ω

theorem pay_setup (q : Normal s k k g.h g.m) (r : Garden.Regular g)
    (b : N ≤ g.m) (l : P ≤ N) (h : 4*(28*k+1)*P ≤ g.b)
    (sub : E ⊆ core (precinct L σ (Garden.region g L.labels S B)))
    (d : RepairAt L σ g s S B n N ω) (j : need s (eraser L σ S) E P ω = J)
    (w : MeasurableSet Y₀)
    (o : ∀ ξ, Revealed L σ g s (Garden.region g L.labels S B) E P ω ξ → ξ ∈ Y₀) :
    remainder L σ s g S ω ≤ expFee (setupFee s g k N P S.card E.card n) *
      refresh s (eraser L σ S ∪ J) (restricted (selection L σ s g) Y₀) ω := by
  obtain ⟨z,t⟩ := d.plan
  have y := clear_space q r b (Finset.subset_union_left (s₂ := J)) t d.cap
  have v : Measurable (selection L σ s g) := priceWeight_meas ..
  have u (ξ) (a : crop L σ s (Garden.region g L.labels S B) S J P g.m ω ξ) :
      remainder L σ s g S ω ≤ expFee (fieldPrice k P S.card J.card n g.l) *
        restricted (selection L σ s g) Y₀ ξ := by
    rw [restricted,indicator_of_mem (o _ (a.output t r sub j h))]
    exact reprice (a.raise sub j) (a.low (Garden.Complete.toCandidate t).sub) t r d.amount.le
  refine (Space.apply q.base y b (fun _ i _ y => order_limit ((need_le j).trans sub) region_covers d.cap l i y)
    (v.indicator w) u).trans (mul_le_mul_of_nonneg_right (expFee_mono ?_) bot_le)
  have y' := Finset.card_le_card (need_le j)
  have f := (Finset.card_union_le (eraser L σ S) J).trans (Nat.add_le_add (eraser_size ..) y')
  have e := edgeRate_nn (le_trans (by decide) r.level) s N
  unfold setupFee fieldPrice
  gcongr

theorem region_price (q : Normal s k k g.h g.m) (r : Garden.Regular g)
    (b : N ≤ g.m) (l : P ≤ N) (h : 4*(28*k+1)*P ≤ g.b)
    (sub : E ⊆ core (precinct L σ (Garden.region g L.labels S B)))
    (e : MeasurableSet X) (w : MeasurableSet Y₀)
    (d : ∀ ω ∈ X, RepairAt L σ g s S B n N ω)
    (o : ∀ ω ∈ X, ∀ ξ, Revealed L σ g s (Garden.region g L.labels S B) E P ω ξ → ξ ∈ Y₀) :
    weighted s (selection L σ s g) X ≤ expFee (regionFee s g k N P S.card E.card n) *
      weighted s (selection L σ s g) Y₀ := by
  let μ := weighted s (selection L σ s g)
  let Z (J) := X ∩ {ω | need s (eraser L σ S) E P ω = J}
  have a : X ⊆ ⋃ J ∈ E.powerset, Z J := fun ω v =>
    mem_iUnion₂.mpr ⟨_,Finset.mem_powerset.mpr (Finset.filter_subset ..),v,rfl⟩
  let c := setupFee s g k N P S.card E.card n
  have y (J) : μ (Z J) ≤ expFee (c + inputPrice s k S.card n) * μ Y₀ := by
    by_cases f : (Z J).Nonempty
    · obtain ⟨ω,t⟩ := f
      obtain ⟨z,i⟩ := (d ω t.1).plan
      exact joint_payment q r (Garden.Complete.toCandidate i).sub
        (Finset.subset_union_left (s₂ := J)) (e.inter (need_meas ..)) w
        (fun _ a => (d _ a.1).amount.ge)
        (fun _ a => pay_setup q r b l h sub (d _ a.1) a.2 w (o _ a.1))
    rw [Set.not_nonempty_iff_eq_empty.mp f,measure_empty]
    exact bot_le
  refine (measure_mono a).trans ((measure_biUnion_finset_le ..).trans
    ((Finset.sum_le_sum (fun J _ => y J)).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat,
    regionFee,expFee_add (E.card * log 2),expFee_two,mul_assoc]

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
