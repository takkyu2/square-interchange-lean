module

public import Toth.PairIntegrals

/-! Parameters independent of the scale, the endpoints, the time cutoffs and the marking rate. -/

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

open Planar Tube.Course.Bars


theorem uniform_pairs (hs : 0 < s) (ht : 0 < theta s) (hr : Resistance (scale s))
    (c : ℝ) (p : 0 < c) (u : c ≤ 1) :
    ∃ (C : ℝ) (L H : ℕ), 0 < C ∧ 1 ≤ L ∧ ∀ᶠ r in atTop, Plentiful s c r →
      RankPair s C (r-1) (L+1) H (reserve s r) ∧ ArcPair s C (r-1) (L+1) H (reserve s r) := by
  obtain ⟨n,t⟩ := uniform_paths hs (Dyadic.growing s hs ht) p u
  refine ⟨quotePair c n 41 1,40,1,quote_pos (multiplier_one p u) ..,by decide,?_⟩
  have h₁ : 65537 ≤ (2:ℕ)^41 := by norm_num
  have h₂ : 192*(2*32769+1)^2 ≤ (2:ℕ)^41 := by norm_num
  filter_upwards [t,eventually_ge_atTop 1,(reserve_sum hr).tendsto_atTop_zero.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ)<1))] with r g h l
  intro e
  obtain ⟨m,rfl⟩ : ∃ m, r = m+1 := ⟨r-1,by omega⟩
  exact ⟨rank_pair hs p u (g e) h₁ h₂,arc_pair hs p u (g e) l h₁ h₂⟩

end Cover
end Bands
end Marks
end Toth
