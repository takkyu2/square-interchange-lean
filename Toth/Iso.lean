module

public import Toth.Dividers

/-! Transport first arrivals, including the two time-zero endpoints, under square lattice symmetries. -/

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

namespace Tube

open Planar Grid

namespace Divider

open Course Course.Bars

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {a b x y z : Site} {i j k h : ℕ} {f : ℕ → Site}


variable {σ : Site → Site} {τ : Point → Point}

theorem vertical_slot (t : Valid ω p) : timeZero p ↔ p.2.1 = 0 ∧ (mirror p).1 = p.1 := by
  rcases p with ⟨x,i,_|⟨⟨y,b⟩,j⟩⟩
  · simp [mirror,timeZero]
  have a := (t _ rfl).1
  change x = y ∨ x = tip (y,b) at a
  rcases a with rfl|rfl <;> cases b <;> simp [tip,step,timeZero,mirror]

theorem holds (t : Lifts s ω ζ σ τ) (u : Injective σ) (v : Valid ω p) :
    timeZero (τ p) ↔ timeZero p := by
  rw [vertical_slot (t.valid _ v),vertical_slot v,t.slab,t.loc,t.other,u.eq_iff]

theorem lift_base (t : Lifts s ω ζ σ τ) (u : Injective σ) (x : Site) :
    τ (base x) = base (σ x) := by
  have h := (holds t u (p := base x) (by simp [Valid,base])).mpr ⟨rfl,rfl⟩
  rw [eq_base h,t.loc]
  rfl

theorem lift_trip (t : Lifts s ω ζ σ τ) (u : Injective σ) (m : MapsTo σ U W)
    (h : Trip s ω U {x,y} p q) : Trip s ζ W {σ x,σ y} (τ p) (τ q) := by
  induction h with
  | last h => exact .last (t.step _ _ h)
  | head e w _ ih =>
    refine .head (t.step _ _ e) ⟨by rw [t.loc];exact m w.1,?_⟩ ih
    intro a
    rw [t.loc]
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,u.eq_iff] using
      w.2 ((holds t u e.valid).mp a)

def linked (s : ℝ) (U : Set Site) (x y : Site) :=
  {ω | Trip s ω U {x,y} (base x) (base y)}

theorem linked_meas (s : ℝ) (U : Set Site) (x y : Site) : MeasurableSet (linked s U x y) :=
  (measurable_trip ..).setOf

theorem moved (h : Motion s σ) (u : Injective σ) (m : MapsTo σ U W) (x y : Site) :
    (law s).real (linked s U x y) ≤ (law s).real (linked s W (σ x) (σ y)) := by
  obtain ⟨τ,r,_,f,e⟩ := h
  have a : r ⁻¹' linked s U x y ≤ᵐ[law s] linked s W (σ x) (σ y) := by
    filter_upwards [e] with ω t
    intro j
    change Trip s ω W _ _ _
    rw [← lift_base t u x,← lift_base t u y]
    exact lift_trip t u m j
  have l := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae a)
  rwa [f.measure_preimage (linked_meas ..).nullMeasurableSet] at l

def radius (n : ℕ) (x : Site) := {a | span x a ≤ 65536*n}

theorem turn_span (x y : Site) (d : Dir) (b : Bool) :
    span 0 (Frame.site d b (y + -x)) = span x y := by
  rcases d with ⟨_|_,_|_⟩ <;> cases b <;> simp [Frame.site,span,wall] <;> omega

theorem align (x y : Site) :
    ∃ d b, (span x y:ℤ) ≤ 2*(Frame.site d b (y + -x)).1 ∧
      |(Frame.site d b (y + -x)).2| ≤ (Frame.site d b (y + -x)).1 := by
  by_contra h
  have a := not_exists.mp (not_exists.mp h (true,true)) true
  have b := not_exists.mp (not_exists.mp h (true,true)) false
  have c := not_exists.mp (not_exists.mp h (true,false)) true
  have d := not_exists.mp (not_exists.mp h (false,false)) true
  simp [Frame.site,span,wall,abs_eq_max_neg] at a b c d
  omega

theorem spin (s : ℝ) (h : a ∈ square n) (d : Dir) (b : Bool) :
    (law s).real (linked s (radius n x) x y) ≤
    (law s).real (linked s (square (98304*n)) a (Frame.site d b (y + -x) + a)) := by
  let u (v : Site) := Frame.site d b (v + -x) + a
  have e : u x = a := by simp [u,Frame.site_zero]
  have k : Motion s u := (slide s a).comp ((rotate s d b).comp (slide s (-x)))
  have v : Injective u := by
    intro i j f
    simpa [u] using f
  have d' : MapsTo u (radius n x) (square (98304*n)) := by
    intro p hp
    have t := (turn_span x p d b).trans_le (show span x p ≤ _ from hp)
    unfold span at t
    change u p ∈ square (98304*n)
    rw [square_iff] at h ⊢
    simp only [u,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] at t ⊢
    omega
  have l := moved k v d' x y
  rwa [e] at l

end Divider
end Tube
end Account
end Room
end Trace
end Toth
