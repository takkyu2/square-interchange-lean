module

public import Toth.StillVisits
public import Toth.SurveyBudget
public import Toth.Proximity

/-! Read the possible free entrance from the output log. A prescribed destination identifies at most one entrance. -/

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

open Renewal Renewal.Layout Renewal.KeyEdit Real Filter

namespace Balance

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site}
  {k n a N M m i h : ℕ} {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}
  {μ : I → Measure Sample} {X Y Z : I → Set Sample} {P Q R : I → Event}
  {B : Sample → ℝ} {b c r δ ε κ t : ℝ}

open Ear Seal
variable {A C W : Set Site} {x y : Site} {S : Set Sample} {lab : Site → Site}
  {T T' : PairTest} {R₀ R₁ : Event} {p q : Point} {sw : Bool}
  {F G : Route} {z : Point × Point} {H : Finset Site}

def entryPair (sw : Bool) (p q : Point) := if sw then (q,p) else (p,q)

def register (sw : Bool) (p : Point) (s : ℝ) (D : Finset Site) (C : Set Site)
    (lab : Site → Site) (W : Set Site) (S : Set Sample) : Event :=
  fun z => S ∩ {ω | ∃ q ∈ notices D C lab W (data s D C lab ω), z = entryPair sw p q}

theorem register_cap (sw : Bool) (p : Point) (s : ℝ) (C : Set Site)
    (h : Inset D lab W n) (d : MeasurableSet S) :
    Capped (register sw p s D C lab W S) S (traffic s D n) := by
  refine ⟨fun z => d.inter ?_,fun _ _ j => j.1,fun ω => ?_⟩
  · exact (Set.to_countable {R | ∃ q ∈ notices D C lab W R,
      z = entryPair sw p q}).measurableSet.preimage (data_meas s D C lab)
  refine ⟨(notices D C lab W (data s D C lab ω)).image (entryPair sw p),
    (Nat.cast_le.mpr (Finset.card_image_le)).trans (h.bound s ω C),?_⟩
  rintro z ⟨_,q,a,rfl⟩
  exact Finset.mem_image.mpr ⟨_,a,rfl⟩

def byTarget (s : ℝ) (D : Finset Site) (C : Set Site) (p q : Point) : Event :=
  fun z => {ω | z.2 = p ∧ ω ∈ outcome s D C id (Divider.aims D q z.1)}

theorem target_cap (s : ℝ) (D : Finset Site) (C : Set Site) (p q : Point) :
    Capped (byTarget s D C p q) univ (fun _ => 1) := by
  refine ⟨fun z => ?_,fun _ => subset_univ _,fun ω => ?_⟩
  · by_cases h : z.2 = p
    · simpa [byTarget,h] using (show MeasurableSet (outcome s D C id (Divider.aims D q z.1))
        from outcome_meas)
    simp [byTarget,h]
  by_cases e : ∃ z, ω ∈ byTarget s D C p q z
  · obtain ⟨z,t,u⟩ := e
    refine ⟨{z},by simp,?_⟩
    rintro w ⟨b,d⟩
    obtain ⟨j,l⟩ := Divider.arrival_target d
    obtain ⟨f,g⟩ := Divider.arrival_target u
    exact Finset.mem_singleton.mpr (Prod.ext (dest_inj _ _ _ _ j f (l.trans g.symm)) (b.trans t.symm))
  exact ⟨∅,by simp,fun z a => (e ⟨z,a⟩).elim⟩

def origin (x : Site) : PairTest := fun _ z _ _ => z.1 = base x ∧ ¬timeZero z.2

def arriving (x y : Site) : PairTest :=
  fun _ z P _ => z.2 = base x ∧ ¬timeZero z.1 ∧ P.terminal = base y

theorem origin_inv (x : Site) : Invariant (origin x) := by
  rintro H z P Q ⟨e,d⟩ u κ
  simp only [origin,transform,Prod.map_fst,Prod.map_snd,e,KeyEdit.zero]
  exact ⟨rfl,d⟩

theorem arriving_inv (x y : Site) : Invariant (arriving x y) := by
  rintro H z P Q ⟨e,d,t⟩ u κ
  simp only [arriving,transform,rewire,Prod.map_fst,Prod.map_snd,e,t,KeyEdit.zero]
  exact ⟨rfl,d,rfl⟩

theorem origin_distinct (e : z.1 = base x) (d : ¬timeZero z.2) : z.1 ≠ z.2 := by
  intro h
  rw [← h,e] at d
  exact d ⟨rfl,rfl⟩

theorem arriving_distinct (e : z.2 = base x) (d : ¬timeZero z.1) : z.1 ≠ z.2 := by
  intro h
  rw [h,e] at d
  exact d ⟨rfl,rfl⟩

theorem arriving_pays (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge)
    (s : ℝ) (C A : Set Site) (x y : Site) :
    PaysRepair L σ g s C A (arriving x y) (byTarget s D C (base x) (base y)) := by
  have r : ReturnTest L σ g s C (arriving x y) false (byTarget s D C (base x) (base y)) := by
    rintro z ω P Q i j ⟨e,d,t⟩
    refine ⟨arriving_distinct e d,?_⟩
    intro ξ P' Q' i' j' v _
    obtain ⟨R,w⟩ := i'.1.start id
    exact ⟨e,Divider.aim_arrival w (w.end_eq.trans (i'.end_eq.symm.trans (v.trans t)))⟩
  exact r.offers A

def Allowed (L : Lattice k D) (A W : Set Site) :=
  ∀ p ∈ L.labels, p ∈ A → L.anchor p ∈ W

theorem anchored (j : p ∈ F.letters) (u : unit (owner L σ) p ∈ L.labels)
    (h : L.anchor (unit (owner L σ) p) ∈ W) :
    Hits D (owner L σ) W F.letters :=
  ⟨_,⟨_,List.mem_map.mpr ⟨p,j,rfl⟩,seated u⟩,h⟩

theorem origin_pays (σ : Site → Fin (k+1)) (g : Garden.Gauge)
    (s : ℝ) (C : Set Site) (x : Site) (h : Allowed L A W) :
    PaysRepair L σ g s C A (origin x) (register false (base x) s D C (owner L σ) W univ) := by
  rintro n S B z ω P Q V i j _ _ ⟨⟨e,d⟩,l⟩ _
  have t := origin_distinct e d
  refine ⟨t,l,false,Supplies.visited i j t ?_⟩
  rintro ξ Q' j' ⟨p,m,f⟩
  exact ⟨mem_univ _,z.2,notices_mem.mpr ⟨d,Q',j',anchored m (region_le f)
    (h _ (region_le f) (of_decide_eq_true (l.1 _ f)).1)⟩,Prod.ext e rfl⟩

end Balance
end Tube
end Account
end Room
end Trace
end Toth
