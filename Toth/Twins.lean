module

public import Toth.ArmPrice

/-! Simultaneous infinite orbits in two distant windows, with uniformity over all pairs of sites. -/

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

namespace Course

namespace Bars

namespace Post

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {D' : Finset Site} {A' B' : Set Site} {f : Site → Site} {i j k h : ℕ}

variable {a b r u : Bar} {Z : List Bar} {ξ η α β x y : Site} {pos : Bool}

open Filter Toth.Dyadic
variable {u₀ v₀ : ℕ}



variable {X Y z z' : Site} {u v : Point} {F G R₀ : Route}
  {V V' : Finset Point → I → Bool} {S : Set Sample} {J : Finset Edge} {K : ℝ≥0∞}
  {B M δ Z α ε : ℝ}

open Ear Seal


def live (s : ℝ) (X Y : Site) :=
  {ω | InfiniteAt (plane s ω) X ∧ InfiniteAt (plane s ω) Y}

theorem disjoint_shifts (J : Finset Edge) :
    ∀ᶠ n : ℕ in atTop, ∀ X Y, Windows n X Y → Disjoint (edgeMove X J) (edgeMove Y J) := by
  filter_upwards [eventually_gt_atTop (J.sup (fun e => e.1.2.natAbs))] with n k X Y w
  refine Finset.disjoint_left.mpr ?_
  intro e h t
  obtain ⟨a,l,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨b,r,m⟩ := Finset.mem_image.mp t
  have h₁ := (Finset.le_sup (f := fun e : Edge => e.1.2.natAbs) l).trans_lt k
  have h₂ := (Finset.le_sup (f := fun e : Edge => e.1.2.natAbs) r).trans_lt k
  have j : b.1.2 + Y.2 = a.1.2 + X.2 := congrArg (fun y : Edge => y.1.2) m
  simp [Windows,around,square_iff,floor,ceiling,originAt,north,south] at w
  omega

theorem live_lower (hs : 0 < s) (ht : 0 < theta s) :
    ∀ᶠ n : ℕ in atTop, ∀ X Y, Windows n X Y → theta s^2/2 ≤ (law s).real (live s X Y) := by
  let T := {ω | InfiniteAt (plane s ω) 0}
  have t : MeasurableSet T := (measurable_inf (measurable_plane s) 0).setOf
  obtain ⟨J,hJ⟩ := coupling_approx s t (show 0 < theta s^2/4 by positivity)
  filter_upwards [disjoint_shifts J] with n i X Y e
  have d := i X Y e
  let g := Function.uncurry (replace (edgeMove X J : Set Edge)ᶜ)
  have mg : MeasurePreserving g (pairLaw s) (law s) := measure_replace s _
  have mf : MeasurePreserving Prod.fst (pairLaw s) (law s) := measurePreserving_fst
  have mk : MeasurePreserving Prod.snd (pairLaw s) (law s) := measurePreserving_snd
  have a := hJ ((measure_shift s X).comp mf) ((measure_shift s X).comp mg) (by
    intro z i v hv
    have h : edgeShift X v ∈ edgeMove X J := Finset.mem_image_of_mem _ hv
    simp [g,uncurry,shift,pull,replace,h])
  have b := hJ ((measure_shift s Y).comp mk) ((measure_shift s Y).comp mg) (by
    intro z i v hv
    have h : edgeShift Y v ∉ edgeMove X J := fun h =>
      Finset.disjoint_left.mp d h (Finset.mem_image_of_mem _ hv)
    simp [g,uncurry,shift,pull,replace,h])
  let A := (shift X ⁻¹' T) ×ˢ (shift Y ⁻¹' T)
  let H := (shift X ⁻¹' T) ∩ (shift Y ⁻¹' T)
  have mH : MeasurableSet H :=
    (t.preimage (measure_shift s X).measurable).inter (t.preimage (measure_shift s Y).measurable)
  have f : (pairLaw s).real A ≤ (pairLaw s).real (g ⁻¹' H) +
      ((pairLaw s).real {z | shift X z.1 ∈ T ∧ shift X (g z) ∉ T} +
        (pairLaw s).real {z | shift Y z.2 ∈ T ∧ shift Y (g z) ∉ T}) := by
    refine (measureReal_mono (μ := pairLaw s) (s₂ := (g ⁻¹' H) ∪ ({z | shift X z.1 ∈ T ∧ shift X (g z) ∉ T} ∪
      {z | shift Y z.2 ∈ T ∧ shift Y (g z) ∉ T})) ?_).trans ((measureReal_union_le ..).trans
        (add_le_add le_rfl (measureReal_union_le ..)))
    rintro z ⟨l,r⟩
    by_cases v : shift X (g z) ∈ T
    · by_cases w : shift Y (g z) ∈ T
      · exact Or.inl ⟨v,w⟩
      exact Or.inr (Or.inr ⟨r,w⟩)
    exact Or.inr (Or.inl ⟨l,v⟩)
  have u : (law s).real H ≤ (law s).real (live s X Y) := by
    apply real_mono_ae
    filter_upwards [(measure_shift s X).quasiMeasurePreserving.ae (ae_regular s hs),
      (measure_shift s Y).quasiMeasurePreserving.ae (ae_regular s hs)] with ω k l
    rintro ⟨i,j⟩
    exact ⟨by simpa using (translated_infinite s k 0).mp i,
      by simpa using (translated_infinite s l 0).mp j⟩
  unfold A at f
  rw [measureReal_prod_prod,(measure_shift s X).measureReal_preimage t.nullMeasurableSet,
    (measure_shift s Y).measureReal_preimage t.nullMeasurableSet,mg.measureReal_preimage
    mH.nullMeasurableSet] at f
  dsimp only [comp_apply] at a b
  unfold theta
  unfold T at f a b
  unfold theta at a b
  linarith only [a,b,u,f]

end Post
end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
