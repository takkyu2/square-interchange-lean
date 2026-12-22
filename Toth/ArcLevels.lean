module

public import Toth.ArcTrips

/-! The level-set comparison for an arbitrary fixed marking, outside the banned event. -/

@[expose] public section
noncomputable section

open Classical Function Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace Toth
namespace Marks
namespace Bands
namespace Cover

open Cycles Trace Trace.Room Excursion Transit
open Trace.Room.Account Trace.Room.Account.Tube.Passage

variable {s : ℝ} {ω ξ : Sample} {D W I J : Finset Site} {A B U V : Set Site}
  {p q z : Point} {x y v a b u w : Site} {m i n j k r h d l N H : ℕ}
  {P Q R : List Point} {f g σ : Site → Site} {φ : Point → Point}
  {F G : Point → Point → Prop} {Y : ℕ → Set Sample} {η : Mask} {α β δ : ℝ}

variable {T : Finset Loop} {C : Loop} {b₀ b₁ stop : ℕ}

variable {c ε t t₀ : ℝ} {e : ℝ≥0∞} {E : Set Sample}

theorem proper_fixed (hs : 0 < s) (η : Mask) : ∀ᵐ ω ∂law s, Proper s (ω,η) := by
  filter_upwards [Reversal.inverse s hs,(construction s hs).2.2] with ω h k
  exact ⟨h,h.rightInverse_of_surjective k.1.2⟩

def fiberAt (η : Mask) (E : Set World) := {ω | (ω,η) ∈ E}

def armInput (s : ℝ) (m i : ℕ) (x y : Site) (W : Finset Site) (b : ℕ) (t : ℝ) :=
  upper (ArcRequest s m i x y) (percentage s (cell (m+i)) x) t \ banned s x W b

theorem arc_compare (kW : covered m i (slide v D)) (hx : x-v ∈ D) (hy : y-v ∈ D)
    (w : b₀ + (slide v D).card ≤ b₁) (ε t : ℝ) (η : Mask) :
    CompareAt s D v x y
      {ω ∈ fiberAt η (armInput s m i x y (slide v D) b₀ t) | Proper s (ω,η)}
      (fun j => {ξ | Proper s (ξ,η) →
        ξ ∈ fiberAt η (highValue i ε (arcResult s ε (m+i) b₁ x y) t j)}) := by
  rintro ω h ⟨⟨⟨r,z⟩,e⟩,p⟩
  have a := slide_mem.mpr hx
  have l := slide_mem.mpr hy
  have u : η ∈ dark (slide v D) := by by_contra j;exact e (.inl j)
  refine ⟨outside_both h hx hy (fun d => d.no_arc kW a l r.near.2.2.1 p u r),?_⟩
  obtain ⟨a,n,q⟩ := arc_set kW a l p e r
  refine q.guide (models_before h s hx hy) (p.1.injective.comp (Equiv.swap x y).injective)
    u w ?_
  intro ξ d v₀ j p'
  obtain ⟨d₀,m⟩ := v₀ j p'
  exact threshold_le z d₀ (m.monotone ε)

theorem arc_slice (hs : 0 < s) (kW : covered m i (slide v D)) (hx : x-v ∈ D) (hy : y-v ∈ D)
    (w : b₀ + (slide v D).card ≤ b₁) (ε t : ℝ) (η : Mask)
    (h : PathBound s D (x-v) (y-v) c n e) :
    law s (fiberAt η (armInput s m i x y (slide v D) b₀ t)) ≤
      iterFee n 3 (fun j => ENNReal.ofReal (multiplier c) * (e +
        law s (fiberAt η (highValue i ε (arcResult s ε (m+i) b₁ x y) t j)))) 1 := by
  have a := (arc_compare kW hx hy w ε t η).measure hs h
  refine (le_trans (measure_mono_ae ?_) a).trans (iterFee_mono _ _
    (fun j => mul_le_mul_of_nonneg_left (add_le_add le_rfl (measure_mono_ae ?_)) bot_le) _)
  · filter_upwards [proper_fixed hs η] with ω p
    exact fun h => ⟨h,p⟩
  filter_upwards [proper_fixed hs η] with ω p
  exact fun h => h p

end Cover
end Bands
end Marks
end Toth
