module

public import Toth.RecordMass

/-! Recover the weighted comparison conditional on the exterior. -/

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

open Real Filter

variable {s : ℝ} {D A B : Finset Site} {ω ζ ξ η : Sample} {X : Finset Edge}
  {C : Set Site} {H W : Group} {p v : Score} {k : ℝ≥0∞} {d b : ℕ}

namespace Billing

open Shell Budgeting

variable {I : Type*} {c : Site → I} {x y u a b' : Point} {R T : Log}
  {m n : ℕ} {Y G Z : Group} {J : Finset Edge} {f : Labelling} {V : Finset Point → Point → Bool}
  {K : ℝ≥0∞} {U E F : Set Sample}


theorem refresh_fixed (s : ℝ) (v : Score) (h : ∀ i e, e ∉ J → ω i e = ξ i e) :
    refresh s J v ω = refresh s J v ξ := by
  have y (ζ : Sample) : replace J ω ζ = replace J ξ ζ := by
    funext i e
    by_cases a : e ∈ J
    · simp [replace,a]
    simp [replace,a,h i e a]
  unfold refresh
  simp_rw [y]

theorem Locked.swap (h : Locked J F) (ω ζ : Sample) : replace J ω ζ ∈ F ↔ ω ∈ F :=
  ⟨fun e => h _ e ω (by intro i t a;simp [replace,a]),
   fun e => h ω e _ (by intro i t a;simp [replace,a])⟩

theorem Locked.mass (h : Locked J F) (u : MeasurableSet F) (s : ℝ) (m : Measurable v) :
    total s (refresh s J v) F = total s v F := by
  have l : restricted (refresh s J v) F = refresh s J (restricted v F) := by
    funext ω
    by_cases g : ω ∈ F
    · simp [refresh,restricted,g,(h.swap ω _).mpr g]
    have i (ζ) : replace J ω ζ ∉ F := mt (h.swap ω ζ).mp g
    simp [refresh,restricted,g,i]
  rw [total,l]
  exact refresh_law (m.indicator u) s J

theorem comparison (e : Weight s v) (g : Measurable p)
    (z : ∀ F, MeasurableSet F → Locked J F → total s v F ≤ K * total s p F) :
    ∀ᵐ ω ∂law s, refresh s J v ω ≤ K * refresh s J p ω := by
  let F := {ω | K * refresh s J p ω < refresh s J v ω}
  have m := refresh_meas e.meas s J
  have n := refresh_meas g s J
  have u : MeasurableSet F := measurableSet_lt (measurable_const.mul n) m
  have h : Locked J F := by
    intro ω a ξ t
    unfold F at *
    simpa only [← refresh_fixed s v t,← refresh_fixed s p t,mem_ofPred_eq] using a
  have a : (fun ω => K * restricted (refresh s J p) F ω) ≤ᵐ[law s]
      restricted (refresh s J v) F := by
    filter_upwards with ω
    by_cases b : ω ∈ F
    · simpa only [restricted,indicator_of_mem b] using
        (show K * refresh s J p ω < refresh s J v ω from b).le
    simp [restricted,b]
  have l : (∫⁻ ω, K * restricted (refresh s J p) F ω ∂law s) ≠ ∞ :=
    ne_top_of_le_ne_top ((Weight.part (v := refresh s J v)
      ⟨m,by rw [refresh_law e.meas];exact e.finite⟩ u).finite) (lintegral_mono_ae a)
  have w : total s (refresh s J v) F ≤ K * total s (refresh s J p) F := by
    rw [h.mass u _ e.meas,h.mass u _ g]
    exact z F u h
  rw [total,total,← lintegral_const_mul K (show Measurable (restricted (refresh s J p) F)
    from n.indicator u)] at w
  filter_upwards [ae_eq_of_ae_le_of_lintegral_le a l (m.indicator u).aemeasurable w] with ω i
  by_contra! q
  have b : ω ∈ F := q
  simp only [restricted,indicator_of_mem b] at i
  exact q.ne i

def amount (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I) (J : Finset Edge)
    (v : Score) (ω : Sample) (R : Log) :=
  refresh s J (restricted v (withLog s D C c R)) ω

theorem restricted_inter (v : Score) (E F : Set Sample) :
    restricted (restricted v F) E = restricted v (E ∩ F) := by
  funext ω
  by_cases a : ω ∈ E <;> by_cases b : ω ∈ F <;> simp [restricted,a,b]

theorem SwapRate.conditional (h : SwapRate s D C c J V v K) :
    ∀ᵐ ω ∂law s, ∀ R x y, x ∈ keys R → y ∈ keys R → unit c x = unit c y → V (keys R) x = true →
    amount s D C c J v ω R ≤ K * amount s D C c J v ω (turn x y R) := by
  refine ae_all_iff.mpr fun R => ae_all_iff.mpr fun x => ae_all_iff.mpr fun y => ?_
  by_cases a : x ∈ keys R ∧ y ∈ keys R ∧ unit c x = unit c y ∧ V (keys R) x = true
  · have e := h.cost R x y a.1 a.2.1 a.2.2.1 a.2.2.2
    have l := h.weight.part (log_meas s D C c R)
    have m := h.weight.part (log_meas s D C c (turn x y R))
    have k (F) (u : MeasurableSet F) (o : Locked J F) :
        total s (restricted v (withLog s D C c R)) F ≤
        K * total s (restricted v (withLog s D C c (turn x y R))) F := by
      simpa only [total,restricted_inter] using e F u o
    filter_upwards [comparison l m.meas k] with ω r _ _ _ _
    exact r
  filter_upwards with ω k t b d
  exact (a ⟨k,t,b,d⟩).elim

theorem amount_realized (h : amount s D C c J v ω R ≠ 0) :
    Realized s D C c R := by
  by_contra e
  have o : withLog s D C c R = ∅ := Set.eq_empty_of_forall_notMem fun ξ q => e ⟨ξ,q⟩
  simp [amount,refresh,o,restricted] at h

end Billing
end Renewal
end Account
end Room
end Trace
end Toth
