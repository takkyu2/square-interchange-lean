module

public import Toth.PriceUnion

/-! Ordinary pair exchange under the law of adaptive rooms. No deterministic mask hypothesis. -/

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

variable {T : PairTest} {V₀ : Finset Site → Point → Bool}
  {E F₀ : Event} {μ : Measure Sample} {c : Site → Site} {P Q : Route}

def eligible (c : Site → Site) (V : Finset Site → Point → Bool) :=
  ∀ H x, V H x = true → c x.1 ∉ H

def StableMask (V : Finset Site → Point → Bool) :=
  ∀ H u κ x, V H (KeyEdit.move u κ x) = V H x

def selectedPair (c : Site → Site) (V : Finset Site → Point → Bool) (T : PairTest)
    (p : Site) : PairTest := fun H z P Q => T H z P Q ∧ Named c (V H) P Q p

theorem selected_spec (v : eligible c V₀) (T : PairTest) :
    Specified c V₀ (selectedPair c V₀ T) := by
  rintro p H z P Q ⟨_,d⟩
  refine ⟨?_,d⟩
  obtain ⟨_,x,_,_,_,_,_,_,u,rfl⟩ := d
  exact v _ x u.1

theorem selected_invariant (a : Invariant T) (v : StableMask V₀) (c : Site → Site) (p : Site) :
    Invariant (selectedPair c V₀ T p) := by
  rintro H z P Q ⟨j,d⟩ u κ
  exact ⟨a _ _ _ _ j u κ,d.rename u κ (v _ _ _)⟩

def touches (c : Site → Site) (V : Finset Site → Point → Bool) (T : PairTest) : PairTest :=
  fun H z P Q => T H z P Q ∧ Contact (unit c) (P.letters.filter (V H)) (Q.letters.filter (V H))

def misses (c : Site → Site) (V : Finset Site → Point → Bool) (T : PairTest) : PairTest :=
  fun H z P Q => T H z P Q ∧ ¬Contact (unit c) (P.letters.filter (V H)) (Q.letters.filter (V H))

def Settles (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (V : Finset Site → Point → Bool) (T : PairTest) (F : Event) :=
  let c := owner L σ
  ∀ z ω P Q, Starts s ω D C c z.1 P → Starts s ω D C c z.2 Q →
    T (hidden L σ g s ω) z P Q → z.1 ≠ z.2 ∧
    ∀ P' Q', Exchange (unit c) (V (hidden L σ g s ω)) P Q P' Q' →
      ∀ ξ, Starts s ξ D C c z.1 P' → Starts s ξ D C c z.2 Q' →
        Joins D C c (fun _ => V (hidden L σ g s ω)) z.1 z.2 (data s D C c ω) (data s D C c ξ) →
        hidden L σ g s ξ = hidden L σ g s ω → ξ ∈ F z

theorem ordinary (hs : 0 < s) (b : 6 < N) (n : Normal s t k h g.m)
    (w : FewCuts C (Scores L σ id)) (r : FitsGauge g s k N)
    (e : eligible (owner L σ) V₀) (v : StableMask V₀) (a : Invariant T)
    (d : Known F₀) (u : Settles L σ g s C V₀ T F₀) :
    weight (weighted s (priceWeight L σ s t h))
        (recorded L σ g s C id (touches (owner L σ) V₀ T)) ≤
      ordinaryFactor s g k N * weight (weighted s (priceWeight L σ s t h)) F₀ := by
  refine (selected_spec e T).pay hs b n w r (selected_invariant a v _) ?_ d ?_
  · rintro z ω ⟨P,Q,i,j,l,y⟩
    obtain ⟨p,t⟩ := named_iff.mpr y
    exact Set.mem_iUnion.mpr ⟨p,P,Q,i,j,l,t⟩
  intro z ω y
  obtain ⟨_,_,P,Q,i,j,k,p⟩ := Set.mem_iUnion.mp y
  obtain ⟨P',Q',x⟩ := p.turn
  obtain ⟨ne,m⟩ := u z ω P Q i j k
  refine deliver (V := fun _ => V₀ (hidden L σ g s ω)) i j ne x ?_
  exact m _ _ x

theorem split_price (hs : 0 < s) (b : 6 < N) (n : Normal s t k h g.m)
    (w : FewCuts C (Scores L σ id)) (r : FitsGauge g s k N)
    (e : eligible (owner L σ) V₀) (v : StableMask V₀) (a : Invariant T)
    (d : Known F₀) (u : Settles L σ g s C V₀ T F₀) :
    weight (weighted s (priceWeight L σ s t h)) (recorded L σ g s C id T) ≤
      ordinaryFactor s g k N * weight (weighted s (priceWeight L σ s t h)) F₀ +
      weight (weighted s (priceWeight L σ s t h))
        (recorded L σ g s C id (misses (owner L σ) V₀ T)) := by
  refine le_trans ?_ (add_le_add_left (ordinary hs b n w r e v a d u) _)
  refine le_trans (weight_le _ ?_) (weight_add ..)
  rintro z ω ⟨P,Q,i,j,l⟩
  by_cases y : Contact (unit (owner L σ)) (P.letters.filter (V₀ (hidden L σ g s ω)))
      (Q.letters.filter (V₀ (hidden L σ g s ω)))
  · exact .inl ⟨P,Q,i,j,l,y⟩
  exact .inr ⟨P,Q,i,j,l,y⟩

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
