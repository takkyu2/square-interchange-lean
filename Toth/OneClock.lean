module

public import Toth.Licensed

/-! Disintegrating one edge clock and relabelling the continuous times. -/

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


def put (ω : Sample) (u : Key) (c : Clock) : Sample :=
  update ω u.1 (update (ω u.1) u.2 c)

theorem put_fixed {w : Key} (x : w ≠ u) (c : Clock) :
    put ω u c w.1 w.2 = ω w.1 w.2 := by
  by_cases e : w.1 = u.1
  · have z : w.2 ≠ u.2 := fun j => x (Prod.ext e j)
    simp [put,e,z]
  simp [put,e]

@[simp] theorem put_here (ω : Sample) (u : Key) (c : Clock) : put ω u c u.1 u.2 = c := by
  simp [put]

@[simp] theorem put_twice (ω : Sample) (u : Key) (c d : Clock) :
    put (put ω u c) u d = put ω u d := by simp [put]

@[simp] theorem put_id (ω : Sample) (u : Key) : put ω u (ω u.1 u.2) = ω := by simp [put]

theorem resample (s : ℝ) (u : Key) :
    MeasurePreserving (fun z : Sample × Clock => put z.1 u z.2)
      ((law s).prod (clockLaw s)) (law s) := by
  let E := MeasurableEquiv.curry ℕ Edge Clock
  have l : MeasurePreserving E (Measure.infinitePi fun _ : Key => clockLaw s) (law s) :=
    ⟨E.measurable,Measure.infinitePi_map_curry (fun _ _ => clockLaw s)⟩
  have g := (l.symm E).prod (MeasurePreserving.id (clockLaw s))
  have h := l.comp ((Toth.Insertion.resample (clockLaw s) u).comp g)
  convert h using 1
  funext z i e
  change put z.1 u z.2 i e = update (fun p : Key => z.1 p.1 p.2) u z.2 (i,e)
  by_cases t : (i,e) = u
  · subst u;simp [put]
  rw [update_of_ne t]
  exact put_fixed t _

theorem put_meas (u : Key) : Measurable (fun z : Sample × Clock => put z.1 u z.2) :=
  (resample 1 u).measurable

theorem put_on (ω : Sample) (u : Key) : Measurable (put ω u) :=
  (put_meas u).comp (measurable_const.prodMk measurable_id)

theorem names (π : Equiv.Perm ℕ) :
    MeasurePreserving (fun t : Pace.Times => t ∘ π.symm) uniforms uniforms := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : ℕ => unitInterval) π
  have l : MeasurePreserving E uniforms uniforms :=
    ⟨E.measurable,Measure.infinitePi_map_piCongrLeft (fun _ : ℕ =>
      (volume : Measure unitInterval)) π⟩
  convert l using 1
  funext t n
  obtain ⟨i,rfl⟩ := π.surjective n
  rw [comp_apply,Equiv.symm_apply_apply]
  exact (Equiv.piCongrLeft_apply_apply (fun _ : ℕ => unitInterval) π t i).symm

def atom (s : ℝ) (n : ℕ) := poissonMeasure (rate s) {n}

def average (u : Key) (p : Score) (ω : Sample) (n : ℕ) :=
  ∫⁻ t, p (put ω u (n,t)) ∂uniforms

theorem access (g : Measurable p) (u : Key) (s : ℝ) :
    (∫⁻ ω, p ω ∂law s) = ∫⁻ ω, ∑' n, average u p ω n * atom s n ∂law s := by
  have f := resample s u
  rw [← f.lintegral_comp g]
  refine (lintegral_prod _ (g.comp f.measurable).aemeasurable).trans ?_
  apply lintegral_congr
  intro ω
  change (∫⁻ c, p (put ω u c) ∂clockLaw s) = _
  rw [clockLaw]
  refine (lintegral_prod _ (g.comp (put_on ω u)).aemeasurable).trans ?_
  rw [lintegral_countable']
  rfl

theorem average.meas (g : Measurable v) (u : Key) (n : ℕ) (ω : Sample) :
    Measurable (fun t => v (put ω u (n,t))) :=
  (g.comp (put_on ω u)).comp (measurable_const.prodMk measurable_id)

theorem average.scale (g : Measurable v) (a : ℝ≥0∞) (u : Key) (n : ℕ) (ω : Sample) :
    average u (fun ξ => a*v ξ) ω n = a*average u v ω n :=
  lintegral_const_mul _ (average.meas g u n ω)

theorem average.relabel (g : Measurable v) (u : Key) (n : ℕ) (ω : Sample)
    (π : Equiv.Perm ℕ) :
    (∫⁻ t, v (put ω u (n,t ∘ π.symm)) ∂uniforms) = average u v ω n :=
  (names π).lintegral_comp (average.meas g u n ω)

theorem conditioned (g : Measurable p) (f : Measurable v) (u : Key)
    (r : ∀ ω, (∑' n, average u p ω n * atom s n) ≤ a * ∑' n, average u v ω n * atom s n) :
    (∫⁻ ω, p ω ∂law s) ≤ a * ∫⁻ ω, v ω ∂law s := by
  rw [← lintegral_const_mul _ f,access g u,access (show Measurable (fun ω => a*v ω) from measurable_const.mul f) u]
  apply lintegral_mono
  intro ω
  simp only [average.scale f,mul_assoc,ENNReal.tsum_mul_left]
  exact r _

theorem average.bound (g : Measurable v) (P : Finset (Equiv.Perm ℕ))
    (y : ∀ t, p (put ω u (n,t)) ≤ ∑ π ∈ P, v (put ω u (m,t ∘ π.symm))) :
    average u p ω n ≤ P.card * average u v ω m := by
  refine (lintegral_mono y (μ := uniforms)).trans ?_
  rw [lintegral_finsetSum P fun π _ => (show Measurable (fun t => v (put ω u (m,t ∘ π.symm))) from
    (average.meas g u m ω).comp (names π).measurable)]
  simp_rw [average.relabel g]
  simp


theorem shrink (g : Measurable p) (f : Measurable v) (u : Key)
    (P : ℕ → Finset (Equiv.Perm ℕ)) (m : ℕ)
    (k : ∑' n, (P n).card * atom s n ≤ a * atom s m)
    (y : ∀ ω n t, p (put ω u (n,t)) ≤ ∑ π ∈ P n, v (put ω u (m,t ∘ π.symm))) :
    (∫⁻ ω, p ω ∂law s) ≤ a * ∫⁻ ω, v ω ∂law s := by
  refine conditioned g f u fun ω => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_tsum (fun j => average u v ω j * atom s j) m) bot_le)
  rw [mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k bot_le)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  rw [← mul_assoc,mul_comm (average u v ω m)]
  exact mul_le_mul_of_nonneg_right (average.bound f (P n) (y ω n)) bot_le

end KeyEdit
end Renewal
end Account
end Room
end Trace
end Toth
