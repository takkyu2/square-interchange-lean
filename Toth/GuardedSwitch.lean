module

public import Toth.SurveyGrant

/-! A switch selected away from protected portions of a route. Failed switches pay for their original endpoints. -/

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


def screen (A : Set Site) (H : Finset Site) (x : Site) :=
  decide (x ∈ A ∧ x ∉ H)

theorem screen_admits (A : Set Site) : Admits (screen A) :=
  fun _ _ p => (of_decide_eq_true p).2

theorem lit_screen (h : (U : Set Site) ⊆ A₀) (V : Finset Site) : Lights (screen A₀) V U :=
  ⟨fun x a => by simp [screen,h a,a],fun x a => by simp [screen,a]⟩

def Buffered (L : Lattice k D) (A : Set Site) (m : ℕ) (x : Site) :=
  ∀ y ∈ L.labels, span (L.anchor x) (L.anchor y) ≤ reachCap k m → y ∈ A

theorem Buffered.opens (d : Buffered L A₀ m x) (v : Family s g a₀ k N M)
    (u : ω ∈ withinCap L σ g s m)
    (h : repair g L.labels (information L σ g s ω) x S B) :
    Lights (screen A₀) (hidden L σ g s ω) (repairBody L g S B) := by
  apply lit_screen
  intro y b
  have a : x ∈ repairBody L g S B := (Complete.toCandidate h).connected.here
  exact d _ (region_le b) (width_cap v ⟨⟨_,h⟩,rfl⟩ (withinCap.limit u v.regular h).le
    (precinct_room a (seated (region_le a))) (precinct_room b (seated (region_le b))))

theorem Ends.matching (i : Starts s ω D C lab x₀ P) (j : Starts s ω D C lab y₀ Q)
    (e : OuterEq D s ω ξ)
    (r : Ends (mapOf D C (data s D C lab ξ)) P Q sw) :
    ∃ P' Q', Starts s ξ D C lab x₀ P' ∧ Starts s ξ D C lab y₀ Q' ∧
      P'.terminal = (if sw then Q.terminal else P.terminal) ∧
      Q'.terminal = (if sw then P.terminal else Q.terminal) := by
  rw [read_map] at r
  obtain ⟨⟨_,h,u,v⟩,_,k,w,x⟩ := r
  have l := count_gates e C
  exact ⟨_,_,⟨mem_gates.mp (l.ge (mem_gates.mpr i.1)),h,u.trans i.2.2⟩,
    ⟨mem_gates.mp (l.ge (mem_gates.mpr j.1)),k,w.trans j.2.2⟩,v,x⟩

def ReturnTest (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (T : PairTest) (sw : Bool) (Y : Event) :=
  let lab := owner L σ
  ∀ (z : Point × Point) (ω : Sample) (P Q : Route), Starts s ω D C lab z.1 P →
    Starts s ω D C lab z.2 Q → T (hidden L σ g s ω) z P Q → z.1 ≠ z.2 ∧
    ∀ (ξ : Sample) (P' Q' : Route), Starts s ξ D C lab z.1 P' → Starts s ξ D C lab z.2 Q' →
      P'.terminal = (if sw then Q.terminal else P.terminal) →
      Q'.terminal = (if sw then P.terminal else Q.terminal) → ξ ∈ Y z

def wellLit (L : Lattice k D) (g : Gauge) (A : Set Site) (T : PairTest) : Tests :=
  fun _ S B H z P Q => T H z P Q ∧ Lights (screen A) H (repairBody L g S B)

theorem ReturnTest.offers (w : ReturnTest L σ g s C T₀ sw R₂)
    (A : Set Site) (n : ℕ) (S B : Finset Site) :
    Offers Bool L σ g s C J S B n (screen A) (wellLit L g A T₀ n S B) R₂ := by
  rintro z ω P Q V i j _ _ ⟨t,l⟩ _
  obtain ⟨e,f⟩ := w _ _ _ _ i j t
  refine ⟨e,l,sw,Supplies.two i j e ?_⟩
  intro η _ u ξ y
  obtain ⟨_,_,a,b,c,d⟩ := Ends.matching i j (u.compose (reported_outer y.1)) y.2.2.1
  exact f ξ _ _ a b c d

def FindsInside (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C A : Set Site) (m : ℕ) (T : PairTest) :=
  let lab := owner L σ
  ∀ (z : Point × Point) (ω : Sample) (P Q : Route), Starts s ω D C lab z.1 P →
    Starts s ω D C lab z.2 Q → T (hidden L σ g s ω) z P Q →
    blocked lab (screen A) (hidden L σ g s ω) P Q →
    ∃ x, HiddenContact lab (screen A) (hidden L σ g s ω) P Q x ∧ Buffered L A m x

theorem guarded_miss (v : Family s g a₀ k N M) (l : 4 ≤ M)
    (c₀ : FewCuts C (Scores L σ id)) (a : Invariant T₀) (b : Known R₂)
    (h : FindsInside L σ g s C A₀ m T₀) (w : ReturnTest L σ g s C T₀ sw R₂) :
    weight (weighted s (selection L σ s g)) (restrictTo (withinCap L σ g s m)
      (recorded L σ g s C id (misses (owner L σ) (visible (owner L σ) (screen A₀)) T₀))) ≤
    expFee (-(g.b:ℝ)) * weight (weighted s (selection L σ s g)) R₂ := by
  have t := price_exception (tests := wellLit L g A₀ T₀) (J := footprint (Scores L σ id))
    (R₀ := restrictTo (withinCap L σ g s m)
      (recorded L σ g s C id (misses (owner L σ) (visible (owner L σ) (screen A₀)) T₀)))
    (fun n _ => w.offers A₀ n) v.ready c₀ (by simpa using l : Fintype.card Bool * 2 ≤ M)
    (screen_admits A₀) (by
      rintro _ _ _ _ _ _ _ ⟨t,g⟩ _ _
      exact ⟨a _ _ _ _ t _ _,g⟩)
    b MeasurableSet.univ (locked_all _) v.drops (by
      rintro z ω ⟨u,P,Q,i,j,t,e⟩
      obtain ⟨x,d,p⟩ := h z ω P Q i j t e
      exact HiddenContact.submit v.regular i j d e
        (fun _ _ f => ⟨⟨t,p.opens v u f⟩,fun _ _ => InReach.whole ..⟩))
  have un (R : Event) : restrictTo univ R = R := funext fun _ => univ_inter _
  rwa [un,un] at t

theorem guarded_cost (v : Family s g a₀ k N M) (l : 4 ≤ M)
    (c₀ : FewCuts C (Scores L σ id)) (a : Invariant T₀) (b : Known R₂) (d : Known R₃)
    (h : FindsInside L σ g s C A₀ m T₀) (w : ReturnTest L σ g s C T₀ sw R₂)
    (u : Settles L σ g s C (visible (owner L σ) (screen A₀)) T₀ R₃) :
    weight (weighted s (selection L σ s g)) (restrictTo (withinCap L σ g s m)
      (recorded L σ g s C id T₀)) ≤
    expFee (-(g.b:ℝ)) * weight (weighted s (selection L σ s g)) R₂ +
    expFee ((a₀:ℝ)^52) * weight (weighted s (selection L σ s g)) R₃ := by
  let lab := owner L σ
  let V := visible lab (screen A₀)
  have q := v.ready
  have t := ordinary q.time q.lower q.base c₀ q.tuning
    (fun _ _ p => screen_admits A₀ _ _ p) (fun _ _ _ _ => rfl) a d u
  refine le_trans ?_ (add_le_add (guarded_miss v l c₀ a b h w)
    (t.trans (mul_le_mul_of_nonneg_right v.ordinary_le bot_le)))
  refine le_trans (weight_le _ ?_) (weight_add ..)
  rintro z ω ⟨k,P,Q,i,j,e⟩
  by_cases y : Contact (unit lab) (P.letters.filter (V (hidden L σ g s ω)))
      (Q.letters.filter (V (hidden L σ g s ω)))
  · exact .inr ⟨P,Q,i,j,e,y⟩
  exact .inl ⟨k,P,Q,i,j,e,y⟩

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
