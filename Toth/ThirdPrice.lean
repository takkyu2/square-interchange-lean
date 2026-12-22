module

public import Toth.ThirdRoute

/-! An extra path can be required in the ordinary exchange while summing only over the two selected entrances. -/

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


open Ear KeyEdit Planar
variable {R₂ R₃ : Event} {T₀ T₁ : PairTest} {z₀ : Point × Point} {P Q : Route}
  {a₀ N M n : ℕ} {S : Finset Site} {A₀ : Set Site} {sw : Bool}
  {lab : Site → Site} {x₀ y₀ : Point}


variable {P' Q' : Route} {V₁ : Finset Site → Site → Bool}
  {l₁ l₂ : List Point} {ζ η : Sample} {t₁ t₂ : Point} {r₁ r₂ : Point → Point ⊕ Point}
  {Y₁ : Set Sample} {R₀ R₁ : Event} {T₂ : PairTest}

variable {B₁ : Route} {p₀ : Point} {u₀ : Key} {Z₀ : Finset Key}


variable {T : ThirdTest} {V₀ : Finset Site → Point → Bool}

def chosenThird (lab : Site → Site) (V : Finset Site → Point → Bool) (T : ThirdTest)
    (x : Site) : ThirdTest := fun H z P Q p R => T H z P Q p R ∧ Named lab (V H) P Q x

theorem chosen_stable (a : Tracked T) (v : StableMask V₀) (lab : Site → Site) (x : Site) :
    Tracked (chosenThird lab V₀ T x) := by
  rintro H z P Q p R ⟨j,d⟩
  obtain ⟨u,h⟩ := a _ _ _ _ _ _ j
  exact ⟨u,fun w κ => ⟨h _ _,d.rename w κ (v _ _ _)⟩⟩

def thirdContact (lab : Site → Site) (V : Finset Site → Point → Bool) (T : ThirdTest) : ThirdTest :=
  fun H z P Q p R => T H z P Q p R ∧
    Contact (unit lab) (P.letters.filter (V H)) (Q.letters.filter (V H))

def checkedThird (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (N : ℕ) (V : Finset Site → Point → Bool) (T : ThirdTest) (x : Site) :=
  trim (localKeys L σ g s x) N (triple L σ g s C (chosenThird (owner L σ) V T x))

theorem checked_known (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (N : ℕ) (V : Finset Site → Point → Bool) (T : ThirdTest) (x : Site) :
    Known (checkedThird L σ g s C N V T x) :=
  (triple_known _ _ _ _ _ _).trimmed _ _

theorem triple_charge (hs : 0 < s) (b : 6 < N) (v : StableMask V₀) (a : Tracked T) :
    weight (weighted s (priceWeight L σ s t h)) (triple L σ g s C (thirdContact (owner L σ) V₀ T)) ≤
      exteriorFactor s g k N * weight (weighted s (priceWeight L σ s t h))
        (mergeEvents (checkedThird L σ g s C N V₀ T)) := by
  let μ := weighted s (priceWeight L σ s t h)
  let U := checkedThird L σ g s C N V₀ T
  have d : ∀ z ω p q, ω ∈ U p z → ω ∈ U q z → p = q := by
    rintro z ω p q ⟨_,P,Q,_,_,r,u,_,_,l⟩ ⟨_,P',Q',_,_,r',u',_,_,l'⟩
    obtain rfl := r.unique r'
    obtain rfl := u.unique u'
    exact l.unique l'
  rw [← sum_events U (checked_known L σ g s C N V₀ T) d,← ENNReal.tsum_mul_left]
  refine (weight_cover μ (fun p => triple L σ g s C (chosenThird (owner L σ) V₀ T p)) ?_).trans
    (tsum_le_tsum fun p => ?_)
  · rintro z ω ⟨P,Q,p,R,i,j,k,y,c⟩
    obtain ⟨x,n⟩ := named_iff.mpr c
    exact Set.mem_iUnion.mpr ⟨x,P,Q,p,R,i,j,k,y,n⟩
  refine (Retained.bound (Z := localKeys L σ g s p) hs (priceWeight_meas ..) (triple_known _ _ _ _ _ _)
    (retain_triple (fun _ h => local_door h) (chosen_stable a v _ _)) b).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right bot_le)
    (local_size ..)) bot_le

def ThirdSettles (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (V : Finset Site → Point → Bool) (T : ThirdTest) (F : Event) :=
  let c := owner L σ
  ∀ z ω P Q p R, Starts s ω D C c z.1 P → Starts s ω D C c z.2 Q →
    Starts s ω D C c p R → T (hidden L σ g s ω) z P Q p R → z.1 ≠ z.2 ∧
    ∀ P' Q', Exchange (unit c) (V (hidden L σ g s ω)) P Q P' Q' →
      ∀ ξ, Starts s ξ D C c z.1 P' → Starts s ξ D C c z.2 Q' →
        Joins D C c (fun _ => V (hidden L σ g s ω)) z.1 z.2 (data s D C c ω) (data s D C c ξ) →
        hidden L σ g s ξ = hidden L σ g s ω → ξ ∈ F z

theorem third_price (hs : 0 < s) (b : 6 < N) (n : Normal s t k h g.m)
    (w : FewCuts C (Scores L σ id)) (r : FitsGauge g s k N)
    (e : eligible (owner L σ) V₀) (v : StableMask V₀) (a : Tracked T)
    (d : Known R₀) (u : ThirdSettles L σ g s C V₀ T R₀) :
    weight (weighted s (priceWeight L σ s t h)) (triple L σ g s C (thirdContact (owner L σ) V₀ T)) ≤
      ordinaryFactor s g k N * weight (weighted s (priceWeight L σ s t h)) R₀ := by
  rw [ordinaryFactor,mul_assoc]
  refine (triple_charge hs b v a).trans (mul_le_mul_of_nonneg_left ?_ bot_le)
  unfold KeyEdit.weight
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun z => adaptive_price (x₀ := z.1) (y₀ := z.2) (V₀ := fun H _ => V₀ H) injective_id n w r ?_
    ?_ (MeasurableSet.iUnion (fun p => checked_known L σ g s C N V₀ T p z)) (d z)
  · intro ω h
    obtain ⟨p,t,P,Q,_,_,i,j,_,_,l⟩ := Set.mem_iUnion.mp h
    intro x y k
    have m : owner L σ x.1 = p := l.picked i j k
    rw [m]
    refine ⟨?_,t⟩
    obtain ⟨_,x,_,_,_,_,_,_,o,rfl⟩ := l
    exact e _ x o.1
  intro ω h
  obtain ⟨_,_,P,Q,p,R,i,j,k,t,l⟩ := Set.mem_iUnion.mp h
  obtain ⟨P',Q',x⟩ := l.turn
  obtain ⟨ne,m⟩ := u z ω P Q p R i j k t
  refine deliver (V := fun _ => V₀ (hidden L σ g s ω)) i j ne x ?_
  exact m _ _ x

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
