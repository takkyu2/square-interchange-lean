module

public import Toth.RankTrips

/-! Compare upper level sets for the marked rank, before integration. -/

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

variable {E : Set Sample} {c ε t : ℝ} {e : ℝ≥0∞}

def CompareAt (s : ℝ) (D : Finset Site) (v x y : Site) (E : Set Sample)
    (Y : ℕ → Set Sample) :=
  ∀ ω, (∀ i, Regular (ω i)) → shift (-v) ω ∈ E →
    Both s ω D (x-v) (y-v) ∧
    Guided s D (x-v) (y-v) univ (Equiv.swap (stamp v x) (stamp v y))
      (fun d => {ξ | (∀ i, Regular (ξ i)) → shift (-v) ξ ∈ Y d}) 1 ω

theorem CompareAt.measure (hs : 0 < s) (m : CompareAt s D v x y E Y)
    (t : PathBound s D (x-v) (y-v) c n e) :
    law s E ≤ iterFee n 3 (fun j => ENNReal.ofReal (multiplier c) * (e + law s (Y j))) 1 := by
  let X := {ω | (∀ i, Regular (ω i)) ∧ shift (-v) ω ∈ E}
  let Z := fun d => {ξ | (∀ i, Regular (ξ i)) → shift (-v) ξ ∈ Y d}
  have f : Eligible s D (x-v) (y-v) univ X Z := fun _ h => m _ h.1 h.2
  have l : law s E ≤ law s X := by
    refine le_trans (measure_mono_ae ?_) ((measure_shift s v).measure_preimage_le X)
    filter_upwards [(measure_shift s v).quasiMeasurePreserving.ae (ae_regular s hs)] with ω h
    exact fun t => ⟨h,by rwa [Direction.shift_cancel]⟩
  refine (l.trans (t _ _ f)).trans (iterFee_mono _ _ (fun j =>
    mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) bot_le) _)
  refine le_trans (measure_mono_ae ?_) ((measure_shift s (-v)).measure_preimage_le (Y j))
  filter_upwards [ae_regular s hs] with ω h
  exact fun q => q h

def upper {Ω : Type*} (R : Ω → Prop) (X : Ω → ℝ) (t : ℝ) := {ω | R ω ∧ t ≤ X ω}

def highValue {Ω : Type*} (i : ℕ) (ε : ℝ) (Z : Ω → ℝ) (t : ℝ) (d : ℕ) :=
  {ω | t ≤ penalty i * (d * (ε^2 + Z ω))}

theorem threshold_le (ht : t ≤ α) (hd : 0 < d) (k : α / penalty i / d ≤ β) :
    t ≤ penalty i * (d * β) := by
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (penalty_pos i)] at k
  exact ht.trans (k.trans (le_of_eq (by ring)))

theorem rank_compare (kW : covered m i (slide v D)) (hx : x-v ∈ D) (hy : y-v ∈ D)
    (hk : 1 ≤ k) (hj : k < 64) (w : b₀ + (slide v D).card ≤ b₁)
    (b : b₁ ≤ stop) (ε t : ℝ) :
    CompareAt s D v x y (upper (RankRequest s m i b₀ k x y)
      (rankShare s (m+i) b₀ k) t)
      (highValue i ε (rankResult s ε (m+i) b₁ stop k x y) t) := by
  rintro ω h ⟨r,z⟩
  have a := slide_mem.mpr hx
  have l := slide_mem.mpr hy
  refine ⟨outside_both h hx hy (fun e => e.no_rank kW a l r.near.2.2.1 r),?_⟩
  obtain ⟨T,u⟩ := rank_set kW a l hk r
  refine u.guide (models_before h s hx hy) w hj ?_
  intro ξ d v₀ j
  obtain ⟨d₀,m⟩ := v₀ j
  exact threshold_le z d₀ (m.monotone b ε)

end Cover
end Bands
end Marks
end Toth
