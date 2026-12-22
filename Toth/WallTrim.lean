module

public import Toth.PivotPrice

/-! Exterior deletions preserve the survey, the blind set and two prescribed strands. -/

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

variable {κ : Rename} {d₀ : Key} {P Q : Route} {c : Site → I} {a₂ : Point}

theorem seam_fixed (a : door D d₀.2) (p : Site) (i : Fin (k+1)) :
    ticksOn s (seam L σ p i) (reduce ω d₀ m κ) = ticksOn s (seam L σ p i) ω := by
  refine Finset.sum_congr rfl fun z h => congrArg Prod.fst (put_fixed ?_ _)
  rintro rfl
  exact Finset.disjoint_left.mp (apart D) (walls_iff.mpr a)
    (seam_mem.mp (Finset.mem_product.mp h).2).1

theorem outside_price (a : door D d₀.2) :
    priceWeight L σ s t h (reduce ω d₀ m κ) = priceWeight L σ s t h ω := by
  simp only [priceWeight,share,choice,normalizer,factor,charge,seam_fixed a]

theorem in_domain (j : A ∈ Scores L σ f) : A ⊆ D := by
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp j
  exact Finset.filter_subset ..

theorem outside_hidden (a : door D d₀.2) (e : Injective f)
    (j : SameTests s (Scores L σ f) (extreme g.m) ω (reduce ω d₀ m κ)) :
    hidden L σ g s (reduce ω d₀ m κ) = hidden L σ g s ω :=
  hidden_eq fun _ u => ⟨seam_fixed a _ _,not_congr (j _ ((label_used e).mpr ⟨_,u,rfl⟩))⟩

theorem read_starts (a : Starts s ω D C c a₂ P)
    (z : data s D C c ξ = data s D C c ω) : Starts s ξ D C c a₂ P :=
  ⟨key_port a.1 (congrArg keys z),by
    have e : routes s ξ D C c = routes s ω D C c := by rw [← read_map,← read_map,z]
    rw [e];exact a.2.1,a.2.2⟩

theorem countable_event {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {f : Sample → α} {E : Set Sample} (a : Measurable f)
    (r : ∀ ω ∈ E, ∀ ξ, f ξ = f ω → ξ ∈ E) : MeasurableSet E := by
  have e : E = f ⁻¹' (f '' E) :=
    Set.Subset.antisymm (Set.subset_preimage_image ..)
      (fun ξ ⟨ω,l,j⟩ => r ω l ξ j.symm)
  exact e.symm ▸ (Set.to_countable _).measurableSet.preimage a

abbrev PairTest := Finset Site → Point × Point → Route → Route → Prop

def recorded (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (f : Site → I) (B : PairTest) : Event :=
  fun z => {ω | ∃ P Q, Starts s ω D C (partitionBy L σ f) z.1 P ∧
    Starts s ω D C (partitionBy L σ f) z.2 Q ∧ B (hidden L σ g s ω) z P Q}

def Invariant (B : PairTest) := ∀ H z P Q, B H z P Q → ∀ u κ,
    B H (transform u κ z) (rewire u κ P) (rewire u κ Q)

variable {T : PairTest} {Y₀ : Finset Key}

theorem known_recorded (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (f : Site → I) (T : PairTest) : Known (recorded L σ g s C f T) := by
  intro z
  refine countable_event ((known_hidden L σ g s).prodMk
    (data_meas s D C (partitionBy L σ f))) ?_
  rintro ω ⟨P,Q,a,b,l⟩ ξ y
  obtain ⟨u,v⟩ := Prod.mk.inj y
  exact ⟨P,Q,read_starts a v,read_starts b v,by rw [u];exact l⟩

theorem retained_recorded (e : Injective f) (w : ∀ u ∈ Y₀, door D u.2) (a : Invariant T) :
    Retained Y₀ (priceWeight L σ s t h) (recorded L σ g s C f T) := by
  rintro u l ω d b z ⟨P,Q,r,q,v⟩
  obtain ⟨κ,i,j,m,n⟩ := two_paths (separate L σ e) (fun _ t => in_domain t)
    (w _ l) d b (extreme g.m) r q
  exact ⟨_,i,(outside_price (w _ l)).ge,_,_,m,n,by
    rw [outside_hidden (w _ l) e j];exact a _ _ _ _ v _ _⟩

theorem local_door (d : d₀ ∈ localKeys L σ g s p) : door D d₀.2 := by
  obtain ⟨_,_,u⟩ := Finset.mem_biUnion.mp d
  exact walls_iff.mp (Finset.mem_inter.mp (Finset.mem_product.mp u).2).2

def exteriorFactor (s : ℝ) (g : Gauge) (k N : ℕ) :=
  (1 + KeyEdit.price s N 6)^totalKeys g s k

theorem trim_recorded (hs : 0 < s) (e : Injective f) (a : Invariant T) (b : 6 < N) (p : Site) :
    weight (weighted s (priceWeight L σ s t h)) (recorded L σ g s C f T) ≤
      exteriorFactor s g k N * weight (weighted s (priceWeight L σ s t h))
        (trim (localKeys L σ g s p) N (recorded L σ g s C f T)) := by
  refine (Retained.bound (Z := localKeys L σ g s p) hs (priceWeight_meas ..) (known_recorded L σ g s C f T)
    (retained_recorded e (fun _ h => local_door h) a) b).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right bot_le)
    (local_size ..)) bot_le

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
