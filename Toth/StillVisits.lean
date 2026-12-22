module

public import Toth.GuardedSwitch

/-! A second path reaches the repaired set after all exterior jobs, even when its original route is no longer followed inside. -/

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

theorem links_hit (lab : Site → Site) (U : Finset Site)
    (v : Links r₁ l₁ (.inr t₁)) (w : Links r₂ l₂ (.inr t₂))
    (e : source l₁ (.inr t₁) = source l₂ (.inr t₂))
    (f : ∀ z ∈ l₁, unit lab z ∉ U → r₂ z = r₁ z)
    (a : ∃ z ∈ l₁, unit lab z ∈ U) :
    ∃ z ∈ l₂, unit lab z ∈ U := by
  induction l₁ generalizing l₂ with
  | nil => simp at a
  | cons x l ih =>
    cases l₂ with
    | nil => contradiction
    | cons y l' =>
      obtain rfl : x = y := Sum.inl.inj e
      by_cases h : unit lab x ∈ U
      · exact ⟨x,by simp,h⟩
      obtain ⟨z,b,i⟩ := a
      have j : z ∈ l := (List.mem_cons.mp b).resolve_left (fun eq => h (eq ▸ i))
      have t := v.1.symm.trans ((f _ (by simp) h).symm.trans w.1)
      obtain ⟨p,q,u⟩ := ih v.2 w.2 t (fun a b => f a (List.mem_cons_of_mem _ b)) ⟨z,j,i⟩
      exact ⟨p,List.mem_cons_of_mem _ q,u⟩

theorem Acts.hits (a : Acts L σ g s C P Q sw η ξ)
    (i : Starts s ω D C (owner L σ) x₀ P) (j : Starts s ω D C (owner L σ) y₀ Q)
    (j' : Starts s ξ D C (owner L σ) y₀ Q') (ne : x₀ ≠ y₀)
    (e : Untouched (owner L σ) U (recordsAt L σ s C ω) (recordsAt L σ s C η))
    (t : ∃ z ∈ Q.letters, unit (owner L σ) z ∈ U) :
    ∃ z ∈ Q'.letters, unit (owner L σ) z ∈ U := by
  refine links_hit _ _ j.2.1 j'.2.1 (j.2.2.trans j'.2.2.symm) ?_ t
  intro z b h
  have y := a.2.2.2 z (List.disjoint_left.mp (j.2.1.disjoint i.2.1 (i.ne j ne).symm) b)
  have m := y.trans (e.map h D C)
  simpa only [recordsAt,read_map] using m

theorem Supplies.visited (i : Starts s ω D C (owner L σ) x₀ P)
    (j : Starts s ω D C (owner L σ) y₀ Q) (ne : x₀ ≠ y₀)
    (o : ∀ ξ Q', Starts s ξ D C (owner L σ) y₀ Q' →
      (∃ z ∈ Q'.letters, unit (owner L σ) z ∈ U) → ξ ∈ Y₁) :
    Supplies Bool L σ g s C U P Q sw Y₁ ω := by
  intro l r x m t y p q
  refine ⟨_,_,fun _ => unit (owner L σ) x,Target.requested whole_precinct i j ne p q sw,
    fun _ => affected_le p.atHead,fun η a => ⟨a,?_⟩⟩
  intro ξ b _ _
  obtain ⟨_,Q',_,j',_,_⟩ := Ends.matching i j (a.outer.compose (reported_outer b.1)) b.2.2.1
  exact o _ _ j' (b.hits i j j' ne a.exterior ⟨_,q.head_mem,affected_le q.atHead⟩)

def raised (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C A : Set Site) (m : ℕ) (T : PairTest) : Event :=
  let lab := owner L σ
  fun z => {ω ∈ withinCap L σ g s m | ∃ P Q, Starts s ω D C lab z.1 P ∧
    Starts s ω D C lab z.2 Q ∧ T (hidden L σ g s ω) z P Q ∧
    blocked lab (screen A) (hidden L σ g s ω) P Q ∧
    ∃ x, HiddenContact lab (screen A) (hidden L σ g s ω) P Q x ∧ Buffered L A m x}

def PaysRepair (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C A : Set Site) (T : PairTest) (R : Event) :=
  ∀ n S B, Offers Bool L σ g s C (footprint (Scores L σ id)) S B n
    (screen A) (wellLit L g A T n S B) R

theorem raised_cost (v : Family s g a₀ k N M) (l : 4 ≤ M)
    (c₀ : FewCuts C (Scores L σ id)) (a : Invariant T₀) (b : Known R₂)
    (w : PaysRepair L σ g s C A₀ T₀ R₂) (m : ℕ) :
    weight (weighted s (selection L σ s g)) (raised L σ g s C A₀ m T₀) ≤
    expFee (-(g.b:ℝ)) * weight (weighted s (selection L σ s g)) R₂ := by
  have t := price_exception (tests := wellLit L g A₀ T₀) (J := footprint (Scores L σ id))
    (R₀ := raised L σ g s C A₀ m T₀)
    (fun n _ => w n) v.ready c₀ (by simpa using l : Fintype.card Bool * 2 ≤ M)
    (screen_admits A₀) (by
      rintro _ _ _ _ _ _ _ ⟨t,g⟩ _ _
      exact ⟨a _ _ _ _ t _ _,g⟩)
    b MeasurableSet.univ (locked_all _) v.drops (by
      rintro z ω ⟨u,P,Q,i,j,t,e,x,d,p⟩
      exact HiddenContact.submit v.regular i j d e
        (fun _ _ f => ⟨⟨t,p.opens v u f⟩,fun _ _ => InReach.whole ..⟩))
  have un (R : Event) : restrictTo univ R = R := funext fun _ => univ_inter _
  rwa [un,un] at t

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
