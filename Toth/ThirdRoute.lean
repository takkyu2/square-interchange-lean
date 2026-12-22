module

public import Toth.StillVisits

/-! Four marked path ends suffice to keep three routes when two of the ends are at time zero. -/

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


def marksAt (u : Key) (z : Point × Point) (P Q : Route) (p : Point) (R : Route) :=
  pairEnds u z.1 P ∪ (pairEnds u z.2 Q ∪ pairEnds u p R)

def FourEnds (z : Point × Point) (P Q : Route) (p : Point) (R : Route) :=
  ∀ u, (marksAt u z P Q p R).card ≤ 4

theorem one_start (u : Key) (P : Route) (t : timeZero p₀) : (pairEnds u p₀ P).card ≤ 1 := by
  simpa [pairEnds,guardAt,t.2] using guard_le u P.terminal

theorem one_end (u : Key) (p : Point) (t : timeZero P.terminal) : (pairEnds u p P).card ≤ 1 := by
  simpa [pairEnds,guardAt,t.2] using guard_le u p

theorem fixed_ends (e : timeZero z₀.1) (f : timeZero B₁.terminal) (P Q : Route) (p : Point) :
    FourEnds z₀ P Q p B₁ :=
  fun u => (Finset.card_union_le ..).trans (Nat.add_le_add (one_start u P e)
    ((Finset.card_union_le ..).trans (Nat.add_le_add (ends_le ..) (one_end _ _ f))))

theorem fixed_beginnings (e : timeZero z₀.1) (f : timeZero p₀) (P Q R : Route) :
    FourEnds z₀ P Q p₀ R :=
  fun u => (Finset.card_union_le ..).trans (Nat.add_le_add (one_start u P e)
    ((Finset.card_union_le ..).trans (Nat.add_le_add (ends_le ..) (one_start u R f))))

theorem three_paths (h : Separate W) (j : ∀ A ∈ W, A ⊆ D) (e : door D u₀.2)
    (g : Distinct ω) (b : 6 ≤ sizeAt ω u₀) (δ : ℝ)
    (p : Starts s ω D C lab z₀.1 P) (q : Starts s ω D C lab z₀.2 Q)
    (r : Starts s ω D C lab p₀ B₁) (a : FourEnds z₀ P Q p₀ B₁) :
    ∃ κ ∈ optionsFor (sizeAt ω u₀) 6, SameTests s W δ ω (reduce ω u₀ 6 κ) ∧
      Starts s (reduce ω u₀ 6 κ) D C lab (KeyEdit.move u₀ κ z₀.1) (rewire u₀ κ P) ∧
      Starts s (reduce ω u₀ 6 κ) D C lab (KeyEdit.move u₀ κ z₀.2) (rewire u₀ κ Q) ∧
      Starts s (reduce ω u₀ 6 κ) D C lab (KeyEdit.move u₀ κ p₀) (rewire u₀ κ B₁) := by
  obtain ⟨S,d,f,v⟩ := all_tests s δ ω h j e
  obtain ⟨κ,i,k⟩ := reserve b (by omega) (S ∪ marksAt u₀ z₀ P Q p₀ B₁)
    (Finset.union_subset d (Finset.union_subset (ends_sub p _)
      (Finset.union_subset (ends_sub q _) (ends_sub r _))))
    ((Finset.card_union_le ..).trans (Nat.add_le_add f (a _)))
  have t : Deletion ω u₀ 6 κ := ⟨b,i⟩
  simp only [marksAt,Finset.forall_mem_union] at k
  exact ⟨κ,i,v t k.1,starts_of_ends t g e p k.2.1,starts_of_ends t g e q k.2.2.1,
    starts_of_ends t g e r k.2.2.2⟩

abbrev ThirdTest := Finset Site → Point × Point → Route → Route → Point → Route → Prop

def Tracked (T : ThirdTest) :=
  ∀ H z P Q p R, T H z P Q p R → FourEnds z P Q p R ∧
    ∀ u κ, T H (transform u κ z) (rewire u κ P) (rewire u κ Q) (KeyEdit.move u κ p) (rewire u κ R)

def triple (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (T : ThirdTest) : Event :=
  let lab := owner L σ
  fun z => {ω | ∃ P Q p R, Starts s ω D C lab z.1 P ∧ Starts s ω D C lab z.2 Q ∧
    Starts s ω D C lab p R ∧ T (hidden L σ g s ω) z P Q p R}

variable {T : ThirdTest}

theorem triple_known (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (T : ThirdTest) : Known (triple L σ g s C T) := by
  intro z
  refine countable_event ((known_hidden L σ g s).prodMk (data_meas s D C (owner L σ))) ?_
  rintro ω ⟨P,Q,p,R,a,b,c,l⟩ ξ y
  obtain ⟨u,v⟩ := Prod.mk.inj y
  exact ⟨P,Q,p,R,read_starts a v,read_starts b v,read_starts c v,by rw [u];exact l⟩

theorem retain_triple (w : ∀ u ∈ Z₀, door D u.2) (a : Tracked T) :
    Retained Z₀ (priceWeight L σ s t h) (triple L σ g s C T) := by
  rintro u l ω d b z ⟨P,Q,p,R,r,q,o,v⟩
  obtain ⟨y,e⟩ := a _ _ _ _ _ _ v
  obtain ⟨κ,i,j,m,n,f⟩ := three_paths (separate L σ injective_id) (fun _ t => in_domain t)
    (w _ l) d b (extreme g.m) r q o y
  exact ⟨_,i,(outside_price (w _ l)).ge,_,_,_,_,m,n,f,by
    rw [outside_hidden (w _ l) injective_id j];exact e _ _⟩

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
