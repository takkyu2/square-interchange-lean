module

public import Toth.PlanSignal

/-! Identify the parent set using only the two routes. Truncate the clocks in the resulting union of neighborhoods. -/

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

def outsideView (lab : Site → Site) (A : Finset Site) (v : Finset Site → Site → Bool)
    (H : Finset Site) := Target.mask A lab (v H)

def Marked (lab : Site → Site) (A : Finset Site) (v : Finset Site → Site → Bool)
    (H : Finset Site) (P Q : Route) (V : Finset Site) :=
  Uses lab (outsideView lab A v H) A P Q V ∧
    pickedRooms lab (outsideView lab A v H) A P Q = V ∧
    ¬ Free (Target.affected A lab) Q.letters

theorem Marked.renumber (a : Marked lab A V₃ S P Q V) (u : Key) (κ : Rename) :
    Marked lab A V₃ S (rewire u κ P) (rewire u κ Q) V := by
  refine ⟨a.1.move u κ,(pickedRooms_move ..).trans a.2.1,?_⟩
  intro v
  exact a.2.2 (fun x t => v (KeyEdit.move u κ x) (List.mem_map_of_mem (f := KeyEdit.move u κ) t))

def markedTest (lab : Site → Site) (A : Finset Site) (v : Finset Site → Site → Bool)
    (T : PairTest) (V : Finset Site) : PairTest :=
  fun H z P Q => T H z P Q ∧ Marked lab A v H P Q V

theorem marked_invariant (t : Invariant T₀) (lab : Site → Site) (A : Finset Site)
    (v : Finset Site → Site → Bool) (V : Finset Site) : Invariant (markedTest lab A v T₀ V) := by
  rintro _ _ _ _ ⟨a,b⟩ u κ
  exact ⟨t _ _ _ _ a _ _,b.renumber _ _⟩

def allNearby (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ) (U : Finset Site) :=
  U.biUnion (localKeys L σ g s)

def InReach (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (U : Finset Site) (J : Finset Edge) :=
  (∀ p ∈ U, footprint (vicinityOf L σ id g p) ⊆ J) ∧
    ∀ u ∈ allNearby L σ g s U, u.2 ∈ J

theorem InReach.whole (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (U : Finset Site) : InReach L σ g s U (footprint (Scores L σ id)) := by
  refine ⟨fun _ _ => footprint_mono neighbour_le,?_⟩
  intro u b
  obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp b
  obtain ⟨p,a,t⟩ := Finset.mem_biUnion.mp h
  exact Finset.mem_biUnion.mpr ⟨_,(label_used injective_id).mpr ⟨_,(disk_iff.mp a).1,rfl⟩,
    (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_product.mp t).2).1).1⟩

theorem InReach.safe (a : InReach L σ g s U J) (l : V ⊆ U)
    (b : KeyEdit.short (allNearby L σ g s U) N ω) : SafeArea L σ g s N J V ω :=
  fun _ v => ⟨fun _ e => b _ (Finset.mem_biUnion.mpr ⟨_,l v,e⟩),a.1 _ (l v)⟩

theorem nearby_size (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (U : Finset Site) : (allNearby L σ g s U).card ≤ totalKeys g s k * U.card := by
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun p _ => local_size L σ g s p)).trans
    (by rw [Finset.sum_const,smul_eq_mul,mul_comm]))

def place (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ) (C : Set Site)
    (S B : Finset Site) (n : ℕ) (T : PairTest) : Event :=
  fun z => {ω | FixedPlan L σ g s S B n ω} ∩ recorded L σ g s C id T z

theorem place_meas : Known (place L σ g s C S B n T₀) :=
  fun _ => plan_meas.inter (known_recorded ..)

theorem locked_place (t : Invariant T₀) (x : Locked J Z₁) (r : InReach L σ g s U J) :
    Retained (allNearby L σ g s U) (selection L σ s g)
      (fun z => Z₁ ∩ place L σ g s C S B n T₀ z) := by
  rintro u l ω d b z ⟨a,f,P,Q,i,j,m⟩
  obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp l
  have y := local_door h
  obtain ⟨κ,k,e,v,w⟩ := two_paths (separate L σ injective_id) (fun _ t => in_domain t)
    y d b (extreme g.m) i j
  have p : reduce ω u 6 κ ∈ Z₁ := by
    refine x ω a _ (fun i e z => (put_fixed (w := (i,e)) ?_ _).symm)
    exact fun g => z (by rw [show e = u.2 from congrArg Prod.snd g];exact r.2 _ l)
  exact ⟨_,k,(outside_price y).ge,p,plan_retained f y e,_,_,v,w,by
    rw [outside_hidden y injective_id e];exact t _ _ _ _ m _ _⟩

def spaceCost (g : Gauge) (n : ℕ) := allowance g n * (4*g.w+17)^2 + exitLimit g n

theorem marked_size (r : Garden.Regular g)
    (h : ω ∈ place L σ g s C S B n (markedTest (owner L σ)
      (precinct L σ (Garden.region g L.labels S B)) V₃ T₀ V) z₀) :
    (Garden.region g L.labels S B ∪ V).card ≤ spaceCost g n := by
  obtain ⟨⟨⟨_,p⟩,a⟩,P,Q,i,_,_,u,_⟩ := h
  refine (Finset.card_union_le ..).trans (Nat.add_le_add
    ((region_card r ..).trans (Nat.mul_le_mul_right _ (p.extent_le r a.le))) ?_)
  exact (u.bound i.2.1 (Target.hidden _ _ (V₃ (hidden L σ g s ω)))
    (fun _ j => inner_member whole_precinct (i.read _ j))).trans (exits_le r p a.le C)

theorem marked_one (h : ω ∈ place L σ g s C S B n (markedTest (owner L σ) A V₃ T₀ U) z₀)
    (j : ω ∈ place L σ g s C S B n (markedTest (owner L σ) A V₃ T₀ V) z₀) :
    U = V := by
  obtain ⟨_,P,Q,i,l,_,_,b,_⟩ := h
  obtain ⟨_,P',Q',i',l',_,_,b',_⟩ := j
  obtain rfl := i.unique i'
  obtain rfl := l.unique l'
  exact b.symm.trans b'

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
