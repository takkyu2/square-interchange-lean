module

public import Toth.PickJobs

/-! The inverse needs local numbers only for the last visit at each marked room. -/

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

theorem marked_record (k : Spine (unit lab) v₀ H₀ l₁ l₂ l₃ jobs)
    (h : Invisible (unit lab) v₀ H₀) (a : ∀ x, SiteOf jobs x → ok x)
    (b : Positions (unit lab) ok idx)
    (c : ∀ x ∈ l₁, H₀ x → Out H₀ (r₀ x) → r₀ x ∈ V₀)
    (r : Roll jobs r₀ r₁) (l : ∀ j ∈ jobs, Loop j r₁)
    (o : ∀ x, ¬H₀ x → r₂ x = r₁ x) :
    ∃ code : V₀ → Option O, Docket (unit lab) H₀ l₃ r₂ ok idx code jobs := by
  refine k.encode (fun _ w => a _ ⟨_,w,.inr rfl⟩) b ?_
  intro j w
  obtain ⟨x,d,t,z⟩ := k.found w h (l _ w) o
  have off := r.2 x (fun y => k.touch h y t)
  have u := c x ((k.jobs w).2.2 _ (.tail _ (List.mem_append_left _ d))) t
  rw [← off] at u
  exact ⟨⟨_,u z.out⟩,z⟩

theorem marked_length (k : Spine (unit lab) v₀ H₀ l₁ l₂ l₃ jobs)
    (h : Invisible (unit lab) v₀ H₀)
    (c : ∀ x ∈ l₁, H₀ x → Out H₀ (r₀ x) → r₀ x ∈ V₀)
    (r : Roll jobs r₀ r₁) (l : ∀ j ∈ jobs, Loop j r₁) :
    jobs.length ≤ V₀.card := by
  obtain ⟨_,t⟩ := marked_record (idx := id) (ok := fun _ => True) k h (fun _ _ => trivial)
    (fun _ _ _ _ _ e => e) c r l (r₂ := r₁) (fun _ _ => rfl)
  exact k.count t

theorem Uses.bound (k : Uses lab v₀ A P Q U)
    (i : Follows r₀ P) (h : Invisible (unit lab) v₀ (Target.affected A lab))
    (o : ∀ x ∈ P.letters, Target.affected A lab x → Out (Target.affected A lab) (r₀ x) → r₀ x ∈ V₀) :
    U.card ≤ V₀.card := by
  obtain ⟨j,x,r,q,m,J,l,b,s,_,_,rfl⟩ := k
  have t := Links.nodup i
  unfold Follows at i
  rw [l] at t i
  obtain ⟨_,_,a,_,w⟩ := s.run (List.nodup_append.mp t).1 (links_split.mp i).1
  exact (parent_size ..).trans (marked_length s h (fun _ z =>
    o _ (by rw [l];exact List.mem_append_left _ z)) a w)

def Pieces (lab : Site → Site) (H : Point → Prop) (f : Point → Point ⊕ Point)
    (P Q : Route) (sw : Bool) :=
  ∃ p q u x y r t, Trim H P p x r ∧ Trim H Q q y t ∧ u.Sublist p ∧
    source u (.inl x) = inlet P ∧ Links f u (.inl x) ∧ Links f q (.inl y) ∧
    Links f r (.inr P.terminal) ∧ Links f t (.inr Q.terminal) ∧
    pair (unit lab) H f x y (Ear.tip P r) (Ear.tip Q t) sw

def Restoration (lab : Site → Site) (H₀ : Point → Prop) (P Q : Route)
    (jobs : List (Job Point)) (x b : Point) (v₀ : Site → Bool) (V₀ : Finset (Point ⊕ Point))
    (r₀ r₁ : Point → Point ⊕ Point) (r t : List Point) :=
  ∀ keep r₂ sw, (∀ z, unit lab z = unit lab x → keep z = true) →
    (∀ z, ¬H₀ z → keep z = lit (unit lab) v₀ z) → (∀ z, ¬H₀ z → r₂ z = r₁ z) →
    pair (unit lab) H₀ r₂ x b (Ear.tip P r) (Ear.tip Q t) sw →
    Ends r₂ P Q sw ∧ Pieces lab H₀ r₂ P Q sw ∧ ∀ (O : Type) (ok : Point → Prop) (idx : Point → O),
      Positions (unit lab) ok idx → (∀ p, SiteOf jobs p → ok p) →
      ∃ code : V₀ → Option O, Coded (unit lab) keep H₀ (inlet P) (inlet Q) ok idx code r₀ r₂

theorem Uses.restore (k : Uses lab v₀ A P Q U)
    (i : Follows r₀ P) (j : Follows r₀ Q) (n : P.terminal ≠ Q.terminal)
    (h : Invisible (unit lab) v₀ (Target.affected A lab))
    (meet : ¬ Free (Target.affected A lab) Q.letters)
    (o : ∀ x ∈ P.letters, Target.affected A lab x → Out (Target.affected A lab) (r₀ x) → r₀ x ∈ V₀) :
    let H₀ := Target.affected A lab
    ∃ p q x y r t u m J g, Trim H₀ P p x r ∧ Trim H₀ Q q y t ∧
      Spine (unit lab) v₀ H₀ p u m J ∧ parents lab J = U ∧ J.length ≤ V₀.card ∧
      SeriesOf (unit lab) J r₀ g ∧ Restoration lab H₀ P Q J x y v₀ V₀ r₀ g r t := by
  obtain ⟨p,x,w,u,m,J,l,b,sp,c,e,rfl⟩ := k
  have a := Links.nodup i
  have f := i
  unfold Follows at f
  rw [l] at a f
  obtain ⟨g,seq,roll,go,d⟩ := sp.run (List.nodup_append.mp a).1 (links_split.mp f).1
  have z (x) (t : x ∈ p) := o x (by rw [l];exact List.mem_append_left _ t)
  obtain ⟨r,gp,sub⟩ := Ear.trim l b (sp.away h)
  obtain ⟨q,y,t,gq,clean⟩ := trim_first meet
  refine ⟨_,_,_,_,_,_,_,_,_,_,gp,gq,sp,rfl,marked_length sp h z roll d,seq,?_⟩
  intro keep f₁ swap see dim fixed ec
  have quiet := sp.free h
  obtain ⟨a₁,a₂,b₁,b₂⟩ := sp.prepare gp gq roll fixed clean i j n go quiet
  obtain ⟨ret,t'⟩ := splice sp gp gq sub a₁ a₂ b₁ b₂ see swap ec
  refine ⟨ret,⟨p,q,u,x,y,r,t,gp,gq,sp.sub,(sp.start _).trans gp.inlet.symm,
    a₁,a₂,b₁,b₂,ec⟩,?_⟩
  intro O ok idx u₀ v
  obtain ⟨code,key⟩ := marked_record sp h v u₀ z roll d fixed
  have tail := Clear.sub c (show w.Sublist (x::w) from .cons _ (.refl _))
  obtain ⟨X,Y,l₁,l₂,q₁,q₂,v',new,st,stay,touch⟩ := t'
  have e₁ : Stays (Target.affected A lab) w Q.letters (x::v') := by
    intro z a
    rcases List.mem_cons.mp a with rfl|m
    · exact .inl b
    exact st _ m
  have cl := Target.closed A lab
  have ex := sp.expose (fun z k => dim z (quiet _ k)) (sp.clear cl h tail e e₁)
    (sp.clear cl h tail e stay) (see _ rfl) touch l₁ l₂ q₁ q₂ new rfl
  exact ⟨_,_,_,ex,b,sp.undo h roll fixed key⟩

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
