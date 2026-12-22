module

public import Toth.CommonCourt

/-! The exchange estimate with a fixed exterior test. Only clocks near the chosen pivot may be changed. -/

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
variable {E F₀ S : Set Sample} {x₀ y₀ : Point} {V₀ : Finset Site → Finset Point → Point → Bool}

theorem slice_restrict (s : ℝ) (v : Score) (q : MeasurableSet S) :
    weighted s (restricted v S) = (weighted s v).restrict S := by
  ext E h
  rw [Measure.restrict_apply h,weighted_eq _ _ h,weighted_eq _ _ (h.inter q),Billing.total,Billing.total,
    restricted_inter]

def LocalPivot (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (f : Site → I) (V : Finset Site → Finset Point → Point → Bool)
    (N : ℕ) (a b : Point) (S : Set Sample) (ω : Sample) :=
  let c := partitionBy L σ f
  let H := hidden L σ g s ω
  let R := data s D C c ω
  ∀ x y, Picked (unit c) (V H (keys R)) (.inl a) (.inl b) (mapOf D C R) x y →
    owner L σ x.1 ∉ H ∧ LocalCap L σ g s N ω (owner L σ x.1) ∧
    Locked (footprint (vicinityOf L σ f g (owner L σ x.1))) S

theorem inside_scan (e : Injective f) (n : Normal s t k h g.m)
    (w : FewCuts C (Scores L σ f)) (r : FitsGauge g s k N)
    (me : MeasurableSet S) (j : ∀ ω ∈ E, LocalPivot L σ g s C f V₀ N x₀ y₀ S ω)
    (a : ∀ ω ∈ E, Adaptive L σ g s C f V₀ x₀ y₀ F₀ ω)
    (d : Reading s (Scores L σ f)) :
    weighted s (part L σ f s t h g.m d) (S ∩ E) ≤ payment g.m k *
      weighted s (part L σ f s t h g.m d) (S ∩ F₀) := by
  let c := partitionBy L σ f
  let read := scan s (Scores L σ f) (extreme g.m)
  let v := part L σ f s t h g.m d
  let μ := weighted s (restricted v S)
  have mass (T : Set Sample) : weighted s v (S ∩ T) = μ T := by
    rw [show μ = _ from slice_restrict s v me,Measure.restrict_apply' me,inter_comm]
  rw [mass,mass]
  have support : ∀ᵐ ω ∂μ, read ω = d := by
    rw [show μ = _ from slice_restrict s v me]
    exact ae_restrict_of_ae (slice_supported ..)
  by_cases i : ∃ ω, read ω = d
  · obtain ⟨ξ,i⟩ := i
    let Z := hidden L σ g s ξ
    let B := {ω | hidden L σ g s ω = Z → ω ∈ F₀}
    have eq : ∀ ω, read ω = d → hidden L σ g s ω = Z :=
      fun _ z => same_hidden e (z.trans i.symm)
    have out : μ B ≤ μ F₀ := by
      apply measure_mono_ae
      filter_upwards [support] with ω u v
      exact v (eq _ u)
    have sub : μ E ≤ μ (E ∩ {ω | read ω = d}) := by
      apply measure_mono_ae
      filter_upwards [support] with ω u v
      exact ⟨v,u⟩
    refine sub.trans (le_trans ?_ (mul_le_mul_of_nonneg_left out bot_le))
    refine pivot_bound (D := D) (c := c) (C := C) (a := x₀) (b := y₀) (V := V₀ Z) ?_ ?_
    · rintro ω ⟨v,l⟩ x y m hx hy z _
      have q := j _ v
      dsimp only [LocalPivot] at q
      rw [eq _ l] at q
      have m₀ := q _ _ m
      have b : x.1 ∈ D := Realized.use (s := s) (D := D) (C := C) (c := c) ⟨ω,rfl⟩ hx
      have u := (wins L σ b).label
      have r₀ : owner L σ x.1 ∉ hidden L σ g s ω := by rw [eq _ l];exact m₀.1
      have o := qualifies e u r₀ m₀.2.1 r (Finset.Subset.refl _)
      change Licensed _ _ (read ω) _ _ _ _ _ at o
      rw [show read ω = d from l] at o
      have price := rate_of_licensed e n w d (V := fun _ a => decide (a = x))
        (J := footprint (vicinityOf L σ f g (owner L σ x.1))) (fun _ a _ ha => by
          obtain rfl := of_decide_eq_true ha
          unfold zone unit
          rw [zone_of e (rfl : owner L σ a.1 = _)]
          exact o)
      rw [weighted_eq _ _ (log_meas ..),weighted_eq _ _ (log_meas ..),Billing.total,Billing.total,
        restricted_inter,restricted_inter,inter_comm _ S,inter_comm _ S]
      exact price.cost _ _ _ hx hy z (by simp) S me m₀.2.2
    intro ω v
    have p := a ω v.1
    dsimp only [Adaptive] at p
    rw [eq _ v.2] at p
    exact p
  have l : μ E ≤ μ ∅ := by
    apply measure_mono_ae
    filter_upwards [support] with ω a
    exact (i ⟨_,a⟩).elim
  exact l.trans ((measure_empty).le.trans bot_le)

theorem inside_cost (e : Injective f) (n : Normal s t k h g.m)
    (w : FewCuts C (Scores L σ f)) (r : FitsGauge g s k N)
    (me : MeasurableSet S) (j : ∀ ω ∈ E, LocalPivot L σ g s C f V₀ N x₀ y₀ S ω)
    (a : ∀ ω ∈ E, Adaptive L σ g s C f V₀ x₀ y₀ F₀ ω) :
    weighted s (priceWeight L σ s t h) (S ∩ E) ≤ payment g.m k *
      weighted s (priceWeight L σ s t h) (S ∩ F₀) := by
  rw [← slice_sum s (Scores L σ f) (extreme g.m),Measure.sum_apply_of_countable,Measure.sum_apply_of_countable,
    ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum (inside_scan e n w r me j a)

variable {A₀ : Set Site} {a₂ M : ℕ} {P Q : Route}

def Interior (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ) (A₀ : Set Site) :=
  ∀ p ∈ L.labels, p ∈ A₀ → footprint (vicinityOf L σ id g p) ⊆ core D ∧
    localKeys L σ g s p = ∅

def ScreenMove (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C A₀ : Set Site) (x₀ y₀ : Point) (F₀ : Set Sample) (ω : Sample) :=
  let c := owner L σ
  let b := visible c (screen A₀) (hidden L σ g s ω)
  ∃ P Q, Starts s ω D C c x₀ P ∧ Starts s ω D C c y₀ Q ∧ x₀ ≠ y₀ ∧
    Contact (unit c) (P.letters.filter b) (Q.letters.filter b) ∧
    ∀ P' Q', Exchange (unit c) b P Q P' Q' →
      ∀ ξ, Starts s ξ D C c x₀ P' → Starts s ξ D C c y₀ Q' →
        Joins D C c (fun _ => b) x₀ y₀ (data s D C c ω) (data s D C c ξ) →
        hidden L σ g s ξ = hidden L σ g s ω → ξ ∈ F₀

theorem ScreenMove.pivot (a : ScreenMove L σ g s C A₀ x₀ y₀ F₀ ω)
    (h : Interior L σ g s A₀) (r : Locked (core D) S) (N : ℕ) :
    LocalPivot L σ g s C id (fun H _ => visible (owner L σ) (screen A₀) H) N x₀ y₀ S ω := by
  obtain ⟨P,Q,i,j,_,t,_⟩ := a
  obtain ⟨p,b⟩ := named_iff.mpr t
  intro x y u
  have e : owner L σ x.1 = p := b.picked i j u
  obtain ⟨l,z,t,_,_,_,q,_,b,rfl⟩ := b
  have v : z ∈ P.letters := by simp [q]
  have w := (wins L σ (i.read _ v).mem).label
  have k : unit (owner L σ) z ∈ A₀ ∧ unit (owner L σ) z ∉ hidden L σ g s ω :=
    of_decide_eq_true b.1
  obtain ⟨m,d⟩ := h _ w k.1
  rw [e]
  refine ⟨k.2,fun p a => ?_,fun ω a ξ q => r ω a ξ fun i t w => q i t (mt (@m t) w)⟩
  unfold unit at a
  rw [d] at a
  contradiction

theorem ScreenMove.adapt (a : ScreenMove L σ g s C A₀ x₀ y₀ F₀ ω) :
    Adaptive L σ g s C id (fun H _ => visible (owner L σ) (screen A₀) H) x₀ y₀ F₀ ω := by
  obtain ⟨P,Q,i,j,n,t,b⟩ := a
  obtain ⟨P',Q',e⟩ := exchange_iff.mpr t
  exact deliver (V := fun _ => visible (owner L σ) (screen A₀) (hidden L σ g s ω)) i j n e (b _ _ e)

theorem screen_cost (v : Family s g a₂ k N M) (c : FewCuts C (Scores L σ id))
    (h : Interior L σ g s A₀) (me : MeasurableSet S) (r : Locked (core D) S)
    (u : ∀ ω ∈ E, ScreenMove L σ g s C A₀ x₀ y₀ F₀ ω) :
    let μ := weighted s (selection L σ s g)
    μ (S ∩ E) ≤ payment g.m k * μ (S ∩ F₀) :=
  inside_cost injective_id v.ready.base c v.ready.tuning me
    (fun _ d => (u _ d).pivot h r N) (fun _ d => (u _ d).adapt)

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
