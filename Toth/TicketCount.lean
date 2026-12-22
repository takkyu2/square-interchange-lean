module

public import Toth.EndTimes

/-! Sum over all marked pairs after removing an outer-measure exception. No independence between the exception and the paths is required. -/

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

namespace Sprint

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {U W C H : Set Site}
    {c : Site → I} {p q z u : Point} {x y a b : Site} {l m n j k i r h : ℕ}
    {P Q F G : Route} {d : Dir} {v : Choice}


open Filter
variable {X : Sample → ℝ} {E : Ticket → Set Sample} {S : Set Sample} {δ K L B : ℝ}

theorem discard (h : Concentrated (law s) X) (d : MeasurableSet S)
    (a : 0 ≤ δ) (b : (law s).real S ≤ δ^2) :
    (∫ ω, X ω ∂law s) ≤ (∫ ω, Sᶜ.indicator X ω ∂law s) +
      ((∫ ω, X ω ∂law s)+8)*δ := by
  let Y := S.indicator (fun _ => (1:ℝ))
  have t : MemLp Y 2 (law s) := (memLp_const 1).indicator d.nullMeasurableSet
  have g : (∫ ω, Y ω ^ 2 ∂law s) ≤ δ^2 := by
    have u : (fun ω => Y ω ^ 2) = S.indicator (1 : Sample → ℝ) := by
      funext ω
      by_cases p : ω ∈ S <;> simp [Y,p]
    rw [u,integral_indicator_one d]
    exact b
  have w := cs_le h.lp t (by linarith [h.mean_nonneg] :
    0 ≤ (∫ ω, X ω ∂law s)+8) a (by linarith only [h.second]) g
  have j : X = (fun ω => Sᶜ.indicator X ω + X ω * Y ω) := by
    funext ω
    by_cases p : ω ∈ S <;> simp [Y,p]
  calc
    _ = (∫ ω, Sᶜ.indicator X ω ∂law s) + (∫ ω, X ω * Y ω ∂law s) := by
      rw [← integral_add (h.finite.indicator d.compl) (show Integrable (fun ω => X ω * Y ω) (law s) from h.lp.integrable_mul t)]
      exact congrArg (fun f => ∫ ω, f ω ∂law s) j
    _ ≤ _ := add_le_add le_rfl ((le_abs_self _).trans w)

theorem weigh (h : Concentrated (law s) X) (d : 0 ≤ δ) (b : (law s).real S ≤ δ^2)
    (a : 0 < K) (v : 0 ≤ B)
    (w : ∀ ω ∉ S, ∃ F : Finset Ticket, K * X ω ≤ F.card ∧ ∀ t ∈ F, ω ∈ E t)
    (f : ∑' t, law s (E t) ≤ ENNReal.ofReal B) :
    K * ((∫ ω, X ω ∂law s) - ((∫ ω, X ω ∂law s)+8)*δ) ≤ B := by
  let W := toMeasurable (law s) S
  let T := fun t => toMeasurable (law s) (E t)
  have m : MeasurableSet W := measurableSet_toMeasurable ..
  have p : (law s).real W ≤ δ^2 := by rwa [Measure.real,show law s W = _ from measure_toMeasurable _]
  have l := discard h m d p
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr l) a.le)
  apply (ENNReal.ofReal_le_ofReal_iff v).mp
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal
    ((h.finite.indicator m.compl).const_mul _) (ae_of_all _ (fun ω =>
      mul_nonneg a.le (Set.indicator_nonneg (fun x _ => h.nonneg x) _)))]
  have u : ∫⁻ ω, Many.choices T ω ∂law s = ∑' t, law s (E t) := by
    rw [← Many.sum_eq _ (fun i => measurableSet_toMeasurable _ (E i))]
    exact tsum_congr fun _ => measure_toMeasurable _
  refine le_trans ?_ (u.le.trans f)
  apply lintegral_mono
  intro ω
  by_cases z : ω ∈ W
  · simp [z]
  simp only [indicator_of_mem (show ω ∈ Wᶜ from z)]
  obtain ⟨F,y,e⟩ := w ω (fun q => z (subset_toMeasurable _ _ q))
  refine (ENNReal.ofReal_le_ofReal y).trans ?_
  rw [ENNReal.ofReal_natCast]
  exact Many.lower ⟨F,le_rfl,fun t ht => subset_toMeasurable _ _ (e t ht)⟩

theorem paid (sub : D ⊆ square (h*n)) (hn : 0 < n) (a : 0 ≤ L)
    (w : ∀ t, law s (E t) ≤ ENNReal.ofReal L * law s (bill s D n l j t)) :
    ∑' t, law s (E t) ≤ ENNReal.ofReal
      (L * ((j+1:ℕ)^2 * ((Grid.factor h * (n * fastFlux s n l)) *
        (Grid.factor h * (n * fastFlux s n l) + 16)))) := by
  refine (tsum_le_tsum w).trans ?_
  rw [ENNReal.tsum_mul_left,ENNReal.ofReal_mul a]
  exact mul_le_mul_of_nonneg_left (bill_total s sub hn l j) bot_le

theorem ordinary {J : Finset Edge} {V : Finset Point → Point → Bool} {K : ℝ≥0∞}
    {Y : Set Sample}
    (e : OpenPrice s D {x,y} c J V S K) (m : y ∈ D)
    (a : ∀ q, (zone D c q).card ≤ k)
    (w : ∀ ω ∈ Y, ω ∈ S ∧ ¬timeZero p ∧
      ∃ P Q, Starts s ω D {x,y} c (base x) P ∧ Starts s ω D {x,y} c p Q ∧
        P.terminal = base y ∧ Q.terminal.1 ∉ D ∧
        (∀ z ∈ P.letters, ∀ u ∈ zone D c z, Deep D n u) ∧
        (P.letters.length+Q.letters.length)*k+1 ≤ j ∧ Q.letters.length*k+1 ≤ l ∧
        Contact (unit c) (P.letters.filter (visibility s D {x,y} c V ω))
          (Q.letters.filter (visibility s D {x,y} c V ω))) :
    law s Y ≤ K * law s (bill s D n l j (p,x,y)) := by
  let A := {ω | (∀ i, Injective (Slots.time (ω i))) → ω ∈ bill s D n l j (p,x,y)}
  have t : law s A ≤ law s (bill s D n l j (p,x,y)) := by
    apply measure_mono_ae
    filter_upwards [Reversal.no_ties s] with ω u f
    exact f u
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t bot_le)
  apply e.bound (a := base x) (b := p)
  intro ω h
  obtain ⟨r,v,P,Q,t₁,t₂,f,g,j₀,z₁,z₂,k'⟩ := w ω h
  obtain ⟨F,G,b⟩ := exchange_iff.mpr k'
  refine ⟨r,deliver t₁ t₂ (different x v) b ?_⟩
  exact fun ξ h₁ h₂ _ u => exchange_bill u a b f g m v h₁ h₂ j₀ z₁ z₂

end Sprint
end Tube
end Account
end Room
end Trace
end Toth
