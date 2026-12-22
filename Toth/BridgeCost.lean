module

public import Toth.HiddenContact

/-! The same endpoint exchange works at ordinary and at hidden contacts. No error event or unweighted conditional hypothesis remains. -/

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


variable {R T R' T' F₀ : Log} {a b c a₃ b₃ : Point}
  {n : ℕ} {t₀ : List Site} {l₀ : List (Point × Point)}
  {K : ℝ≥0∞} {ρ : Log → ℝ≥0∞} {mask : Finset Point → Point → Bool}
  {lab : Site → Site}

variable {u₁ : PanelRead L σ s} {X₁ Y₁ Z₁ : Set Sample}


variable {P₀ : ℕ} {E : Finset Edge} {ζ η : Sample}

variable {α : Type} [Fintype α] {x₀ y₀ : α → Point} {S : Finset Site} {N₀ : Nodes α U}


open Ear KeyEdit Planar

variable {P Q P' Q' : Route} {v₀ : Site → Bool} {sw : Bool}
  {l₁ l₂ l₃ l₄ l₅ l₆ : List Point} {jobs : List (Job Point)}
  {keep : Point → Bool} {O : Type} {ok : Point → Prop} {idx : Point → O}
  {V₀ : Finset (Point ⊕ Point)} {r₀ r₁ : Point → Point ⊕ Point}

variable {H₀ : Point → Prop} {r₂ : Point → Point ⊕ Point}

variable {S : Finset Site} {V₁ : Finset Site → Site → Bool} {V₂ : Finset Site → Point → Bool}
  {y₁ y₂ : Point}

variable {V₃ : Finset Site → Site → Bool} {n₀ : ℕ}

variable {σ₁ σ₂ : Signal} {u₀ : Key} {κ : Rename} {W₀ : Finset Key}
  {R₀ R₁ : Event} {T₀ : PairTest} {z₀ : Point × Point} {μ : Measure Sample}

variable {M : ℕ}

variable {tests : Tests} {c₁ : Shape}

def Finds (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (T : PairTest) :=
  let lab := owner L σ
  ∀ (z : Point × Point) (ω : Sample) (P Q : Route), Starts s ω D C lab z.1 P →
    Starts s ω D C lab z.2 Q → T (hidden L σ g s ω) z P Q →
    blocked lab reveal (hidden L σ g s ω) P Q →
    ∃ x, HiddenContact lab reveal (hidden L σ g s ω) P Q x

def Exchanges (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (T : PairTest) (Y : Event) :=
  let lab := owner L σ
  ∀ (z : Point × Point) (ω : Sample) (P Q : Route), Starts s ω D C lab z.1 P →
    Starts s ω D C lab z.2 Q → T (hidden L σ g s ω) z P Q → z.1 ≠ z.2 ∧
    ∀ (ξ : Sample) (P' Q' : Route), Starts s ξ D C lab z.1 P' → Starts s ξ D C lab z.2 Q' →
      P'.terminal = Q.terminal → Q'.terminal = P.terminal → ξ ∈ Y z

theorem Exchanges.normal (w : Exchanges L σ g s C T₀ R₁) :
    Settles L σ g s C (visible (owner L σ) reveal) T₀ R₁ := by
  intro z ω P Q i j u
  obtain ⟨m,f⟩ := w _ _ _ _ i j u
  exact ⟨m,fun _ _ e ξ p q _ _ => f ξ _ _ p q e.exits.1 e.exits.2⟩

theorem Ends.starts (i : Starts s ω D C lab a P) (j : Starts s ω D C lab b Q)
    (e : OuterEq D s ω ξ)
    (r : Ends (mapOf D C (data s D C lab ξ)) P Q true) :
    ∃ P' Q', Starts s ξ D C lab a P' ∧ Starts s ξ D C lab b Q' ∧
      P'.terminal = Q.terminal ∧ Q'.terminal = P.terminal := by
  rw [read_map] at r
  obtain ⟨⟨_,h,u,v⟩,_,k,w,x⟩ := r
  have m := count_gates e C
  exact ⟨_,_,⟨mem_gates.mp (m.ge (mem_gates.mpr i.1)),h,u.trans i.2.2⟩,
    ⟨mem_gates.mp (m.ge (mem_gates.mpr j.1)),k,w.trans j.2.2⟩,v,x⟩

theorem Exchanges.offer (w : Exchanges L σ g s C T₀ R₁) (n : ℕ) (S B : Finset Site) :
    Offers Bool L σ g s C J S B n reveal T₀ R₁ := by
  intro z ω P Q V i j _ _ t _
  obtain ⟨m,f⟩ := w _ _ _ _ i j t
  refine ⟨m,light_reveal ..,true,Supplies.two i j m ?_⟩
  intro η _ u ξ y
  obtain ⟨_,_,a,b,c,d⟩ := Ends.starts i j (u.compose (reported_outer y.1)) y.2.2.1
  exact f ξ _ _ a b c d

theorem hidden_cost (q : ReadyRates s g k N M) (r : Drops s g k N M) (m : 4 ≤ M)
    (c₀ : FewCuts C (Scores L σ id)) (a : Invariant T₀) (b : Known R₁)
    (h : Finds L σ g s C T₀) (w : Exchanges L σ g s C T₀ R₁) :
    weight (weighted s (selection L σ s g)) (recorded L σ g s C id
      (misses (owner L σ) (visible (owner L σ) reveal) T₀)) ≤
    expFee (-(g.b:ℝ)) * weight (weighted s (selection L σ s g)) R₁ := by
  have t := price_exception (tests := fun _ _ _ => T₀) (J := footprint (Scores L σ id))
    (R₀ := recorded L σ g s C id (misses (owner L σ) (visible (owner L σ) reveal) T₀))
    (fun n _ => w.offer n) q c₀ (by simpa using m : Fintype.card Bool * 2 ≤ M)
    admit_reveal (fun _ _ _ => a) b MeasurableSet.univ (locked_all _) r (by
      rintro z ω ⟨P,Q,i,j,t,u⟩
      obtain ⟨x,d⟩ := h z ω P Q i j t u
      exact HiddenContact.submit q.tuning.toRegular i j d u
        (fun _ _ _ => ⟨t,fun _ _ => InReach.whole ..⟩))
  have un (R : Event) : restrictTo univ R = R := funext fun _ => univ_inter _
  rwa [un,un] at t

def switchFee (s : ℝ) (g : Gauge) (k N : ℕ) := ordinaryFactor s g k N + expFee (-(g.b:ℝ))

theorem switch_cost (q : ReadyRates s g k N M) (r : Drops s g k N M) (m : 4 ≤ M)
    (c₀ : FewCuts C (Scores L σ id)) (a : Invariant T₀) (b : Known R₁)
    (h : Finds L σ g s C T₀) (w : Exchanges L σ g s C T₀ R₁) :
    weight (weighted s (selection L σ s g)) (recorded L σ g s C id T₀) ≤
      switchFee s g k N * weight (weighted s (selection L σ s g)) R₁ := by
  rw [switchFee,add_mul]
  exact (split_price q.time q.lower q.base c₀ q.tuning (fun _ _ h => admit_reveal _ _ h)
    (fun _ _ _ _ => rfl) a b w.normal).trans
      (add_le_add le_rfl (hidden_cost q r m c₀ a b h w))

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
