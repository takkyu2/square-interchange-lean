module

public import Toth.Reflux

/-! Separation by actual paths, with no choice of a simple representative or a side function. -/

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

namespace Divider

open Course Course.Bars

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {a b x y z : Site} {i j k h : ℕ} {f : ℕ → Site}

def divides (U : Set Site) (x y : Site) (v : List Site) :=
  ¬ Walk (U \ {z | z ∈ v}) x y

def panel (U : Set Site) (D : Finset Site) (x y : Site) (_ : Edge) (z : Logbook) :=
  ∃ a i v, z = (a,i)::v ∧ a ∉ D ∧ divides U x y (v.reverse.map Prod.fst)

def fences (s : ℝ) (U : Set Site) (D : Finset Site) (x y : Site) (ω : Sample) :=
  (accepted s (incident D) D ∅ (panel U D x y) ω).image (entry D)

def dividers (s : ℝ) (U : Set Site) (D : Finset Site) (x y : Site) :=
  number s (incident D) D ∅ (panel U D x y)

def supply (s : ℝ) (U : Set Site) (D : Finset Site) (x y : Site) :=
  ∫ ω, dividers s U D x y ω ∂law s

theorem size (s : ℝ) (U : Set Site) (D : Finset Site) (x y : Site) (ω : Sample) :
    ((fences s U D x y ω).card:ℝ) = dividers s U D x y ω := by
  rw [fences,Finset.card_image_of_injective _ (entry_inj _)]
  rfl

theorem concentrated (s : ℝ) (U : Set Site) (D : Finset Site) (x y : Site) :
    Concentrated (law s) (dividers s U D x y) := bounded_sources ..

theorem fence :
    p ∈ fences s U D x y ω ↔ Room.port s ω D ∅ p ∧
      ∃ l, Journey s ω D ∅ p (dest s ω D ∅ p) l ∧ divides U x y (l.map Prod.fst) := by
  rw [fences,Finset.mem_image]
  constructor
  · rintro ⟨⟨i,t⟩,e,rfl⟩
    obtain ⟨u,hd,hl,z,h,y,j,v,w,n,l⟩ := Finset.mem_filter.mp e
    obtain ⟨m,g,d⟩ := recorded h
    have q := List.cons.inj (d.symm.trans w)
    obtain rfl : z.1.1 = y := congrArg Prod.fst q.1
    have k : Room.port s ω D ∅ (entry D (i,t)) :=
      .inr ⟨i,t,(mem_pins.mp u).1,hl,hd,rfl⟩
    have n' : ¬free D ∅ z.1 := fun e => n e.1
    have r := k.end_iff.mpr ⟨g.travel ⟨hd.2,by simp⟩ n',n'⟩
    have e' : v.reverse.map Prod.fst = m.map Prod.fst := by
      rw [← q.2,List.reverse_reverse,List.map_map];rfl
    exact ⟨k,m,by rw [r];exact g,e' ▸ l⟩
  rintro ⟨h,l,f,w⟩
  rcases h with h|⟨i,u,m,e,d,rfl⟩
  · exact h.2.1.elim
  have t : u.1 ∈ incident D := incident_mem.mpr ⟨_,d.2,by unfold dst adjacent;split <;> simp⟩
  have k : (i,u) ∈ pins s (incident D) ω := mem_pins.mpr ⟨m,t,e⟩
  let q := dest s ω D ∅ (entry D (i,u))
  have h : Room.port s ω D ∅ (entry D (i,u)) := .inr ⟨i,u,m,e,d,rfl⟩
  refine ⟨(i,u),Finset.mem_filter.mpr ⟨k,d,e,⟨q,letter q::(l.map letter).reverse⟩,
    history_iff.mpr ⟨l,f,rfl⟩,q.1,_,_,rfl,done h,?_⟩,rfl⟩
  rw [List.reverse_reverse,List.map_map]
  exact w

theorem walk_of_journey (t : Journey s ω D C p q l) (e : q.1 ∈ U)
    (h : ∀ z ∈ l, z.1 ∈ U) : Walk U p.1 q.1 := by
  induction t with
  | nil => exact .stay e
  | @cons p r q l _ k _ ih =>
    have v := ih e (fun z m => h z (.tail _ m))
    exact ((Walk.more (.stay (h _ (.head _))) ((Reverse.pair k).1 ▸ mirror_step k.valid)
      v.left).join v)

def plaza (n : ℕ) := square (262144*n-1)
def room (n : ℕ) : Set Site := square (131072*n)
def coreBand (n : ℕ) := {z : Site | 0 < z.1 ∧ z.1 < n}
def south (n : ℕ) := {z ∈ coreBand n | z.2 = -(262144*(n:ℤ))}
def north (n : ℕ) := {z ∈ coreBand n | z.2 = 262144*(n:ℤ)}

def verticals (s : ℝ) (n : ℕ) := census s (plaza n) (south n) (north n) [coreBand n]

theorem blocks (h : 0 < n) (l : p ∈ verticals s n ω) (x₀ : x.1 ≤ 0) (y₀ : (n:ℤ) ≤ y.1) :
    Room.port s ω (plaza n) ∅ p ∧ ∃ l, Journey s ω (plaza n) ∅ p (dest s ω (plaza n) ∅ p) l ∧
      divides (room n) x y (l.map Prod.fst) := by
  obtain ⟨⟨t,a,b⟩,l,u,v⟩ := passage.mp l
  rw [Course.Fits] at v
  let V := insert (mirror p).1 (insert (dest s ω (plaza n) ∅ p).1 {z | z ∈ l.map Prod.fst})
  have w : Walk V (mirror p).1 (dest s ω (plaza n) ∅ p).1 := by
    have e : Walk V p.1 (dest s ω (plaza n) ∅ p).1 :=
      walk_of_journey u (by simp [V]) (fun z k => by
        exact .inr (.inr (List.mem_map.mpr ⟨_,k,rfl⟩)))
    exact ((Walk.more (.stay (show (mirror p).1 ∈ V by simp [V])) (edge_in t) e.left).join e)
  refine ⟨t,l,u,?_⟩
  intro z
  obtain ⟨r,q,k⟩ := Planar.cross w z (by
    intro r hr
    have m : r ∈ coreBand n := by
      rcases hr with rfl | rfl | i
      · exact a.1
      · exact b.1
      exact v _ i (Set.mem_singleton _)
    exact ⟨x₀.trans_lt m.1,m.2.le.trans y₀⟩) (by
      intro z m
      rw [a.2,b.2]
      have u := square_iff.mp m.1
      omega)
  rcases q with rfl|rfl|j
  · have i := square_iff.mp k.1
    have := a.2
    omega
  · have i := square_iff.mp k.1
    have := b.2
    omega
  exact k.2 j


theorem rise (s : ℝ) (h : 0 < n) : Fan.vertical s n (262144*n) ≤
    Tally.avg (law s) (verticals s n) := by
  let v : Site := (0,-(262144*(n:ℤ)))
  apply shift_in (slide s v)
  · intro x hx
    rw [Fan.hall_iff] at hx
    simp [plaza,square_iff,v] at *
    omega
  · intro x hx
    simp [Fan.south,south,v,plaza,coreBand,square_iff] at *
    omega
  · intro x hx
    simp [Fan.north,north,v,plaza,coreBand,square_iff] at *
    omega
  intro x hx
  rw [Fan.hall_iff] at hx
  simp [coreBand,v]
  exact hx.1

theorem chain (g : 0 < k) (t : ∀ i < k, Walk U (f i) (f (i+1))) : Walk U (f 0) (f k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact t 0 (by omega)
    | succ k => exact (ih (by omega) (fun i h => t i (by omega))).join (t _ (by omega))

theorem union (h : 0 < n) (g : 0 < k) (x₀ : (f 0).1 ≤ 0) (y₀ : (n:ℤ) ≤ (f k).1) :
    verticals s n ω ⊆ (Finset.range k).biUnion
      (fun i => fences s (room n) (plaza n) (f i) (f (i+1)) ω) := by
  intro p l
  obtain ⟨a,v,t,r⟩ := blocks h l x₀ y₀
  apply Finset.mem_biUnion.mpr
  by_contra! b
  exact r (chain (f := f) g (fun i e => by_contra fun w =>
    b i (Finset.mem_range.mpr e) (fence.mpr ⟨a,_,t,w⟩)))

theorem add_supply (s : ℝ) (h : 0 < n) (g : 0 < k)
    (x₀ : (f 0).1 ≤ 0) (y₀ : (n:ℤ) ≤ (f k).1) :
    Fan.vertical s n (262144*n) ≤
      ∑ i ∈ Finset.range k, supply s (room n) (plaza n) (f i) (f (i+1)) := by
  simp only [supply]
  rw [← integral_finsetSum _ fun i _ => (concentrated ..).finite]
  refine (rise s h).trans (integral_mono (observed ..).focus.finite
    (integrable_finsetSum _ fun i _ => (concentrated ..).finite) ?_)
  intro ω
  simp_rw [← size]
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((Finset.card_le_card (union h g x₀ y₀)).trans Finset.card_biUnion_le)

end Divider
end Tube
end Account
end Room
end Trace
end Toth
