module

public import Toth.ShiftedLoop

/-! A common returner for both internal windows. Its second circuit stays clear of the first window. -/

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

namespace Course

namespace Bars

namespace Post

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {D' : Finset Site} {A' B' : Set Site} {f : Site → Site} {i j k h : ℕ}

variable {a b r u : Bar} {Z : List Bar} {ξ η α β x y : Site} {pos : Bool}

open Filter Toth.Dyadic
variable {u₀ v₀ : ℕ}



variable {v w t : List Site} {R : ℕ} {B₀ : Bar} {P₀ Q₀ : List Bar}
variable {z z' : Site}


def south : Site := (-1500,-12000)
def north : Site := (1500,12000)
def floor (n : ℕ) := originAt n south
def ceiling (n : ℕ) := originAt n north

def lower := (loop 200 500).map (shifted south)
def upper := (loop 200 500).map (shifted north)

def first := rod 3500 true
def final := rod 2000 true
def reachBoth := upper ++ [rod 3000 true,rail 0 true] ++ lower ++ [first]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem itinerary : Good first reachBoth := by
  simp only [reachBoth,lower,upper,loop,first,List.cons_append,List.nil_append,List.map_cons,
    List.map_nil,Good,Order,Small,Spaced,elbow,shifted,transverse,south,north,rail,rod]
  norm_num

theorem below : ∀ b ∈ reachBoth, away south 64 b := by
  simp only [reachBoth,lower,upper,loop,first,List.cons_append,List.nil_append,List.map_cons,
    List.map_nil,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    away,shifted,transverse,south,north,rail,rod]
  norm_num

theorem above : ∀ b ∈ reachBoth, away north 64 b := by
  simp only [reachBoth,lower,upper,loop,first,List.cons_append,List.nil_append,List.map_cons,
    List.map_nil,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    away,shifted,transverse,south,north,rail,rod]
  norm_num

theorem far : ∀ b ∈ upper, away south 600 b := by
  simp only [upper,loop,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq,away,shifted,transverse,south,north,rail,rod]
  norm_num

def Direct (n : ℕ) (v : List Site) :=
  (∀ x ∈ v, x ∉ around (floor n) (64*n) ∧ x ∉ around (ceiling n) (64*n)) ∧
  surrounds (floor n) {x | x ∈ v} (64*n) (400*n) ∧
  ∃ a b, v = a++b ∧ (∀ x ∈ b, x ∉ around (floor n) (600*n)) ∧
    surrounds (ceiling n) {x | x ∈ b} (64*n) (400*n)

theorem paired (h : Contiguous v) (k : j ≤ 64) (t : Fits point (footprint n j reachBoth) v) :
    Direct n v := by
  refine ⟨fun x e => ⟨clear k (a := final) (Z := reachBoth.tail) below t _ e,
    clear k (a := final) (Z := reachBoth.tail) above t _ e⟩,?_,?_⟩
  · obtain ⟨a,x,b,w,p,r⟩ := parts (P₀ := upper ++ [rod 3000 true,rail 0 true])
      (Q₀ := lower ++ [first]) (by simp) (by simp) (show Fits point (footprint n j
        ((upper ++ [rod 3000 true,rail 0 true]) ++ (lower ++ [first]))) v by
        rwa [← List.append_assoc])
    have v₁ : Contiguous (a++[x]) := Contiguous.part (w := b) (by rwa [← w])
    obtain ⟨d,y,e,l,_,o⟩ := parts (P₀ := lower) (Q₀ := [first]) (by decide) (by decide) p
    have v₂ : Contiguous (y::e) := Contiguous.tail (v := d) (by rwa [← l])
    apply (shifted_loop (z := south) v₂ k o).mono
    intro z i
    have i₁ : z ∈ a++[x] := by rw [l];simp [show z ∈ y::e from i]
    change z ∈ v
    rw [w]
    simp at i₁ ⊢;tauto
  obtain ⟨a,x,b,w,p,r⟩ := parts (P₀ := upper)
    (Q₀ := [rod 3000 true,rail 0 true] ++ lower ++ [first]) (by decide) (by simp)
      (by simpa only [reachBoth,List.append_assoc] using t)
  exact ⟨a,x::b,w,clear (a := final) (Z := upper.tail) k far r,
    shifted_loop (z := north) (Contiguous.tail (v := a) (by rwa [← w])) k r⟩


def runners (s : ℝ) (n : ℕ) :=
  census s (arena n) (input n first) (output n final) (footprint n reachBoth.tail.length reachBoth)

def Plenty (s : ℝ) (u v : ℕ) :=
  ∃ α : ℝ, 0 < α ∧ ∀ᶠ i : ℕ in atTop, good s u v i →
    α * scale s i ≤ Tally.avg (law s) (runners s (2^i))

theorem watch (h : p ∈ runners s n ω) :
    Room.port s ω (arena n) ∅ p ∧ ∃ l, Journey s ω (arena n) ∅ p (dest s ω (arena n) ∅ p) l ∧
      Direct n (l.map Prod.fst) := by
  obtain ⟨⟨a,_⟩,l,i,f⟩ := passage.mp h
  exact ⟨a,l,i,paired (traces i) (by decide : reachBoth.tail.length ≤ 64) f⟩

def Premium (s : ℝ) (b : ℕ) :=
  Fan.Premiums s b (64*2^b*4096) ∧ Fan.Premiums s b (64*2^b*262144) ∧
    Priced s first reachBoth ∧ Divider.RatesAt s

theorem Premium.both (p : Premium s i) (t : Prices s u₀ i) (k : i+6 ≤ v₀) (g : Growing s) :
    Plenty s u₀ v₀ ∧ Divider.ShortVisits s u₀ v₀ := by
  have e (b : Bar) : Fan.Long s u₀ v₀ (reach b) := by
    unfold reach
    split
    · exact Fan.fixed_length g t.1 k t.2.1 (by decide) t.2.2.1
    exact Fan.fixed_length g t.1 k t.2.1 (by decide) p.1
  have m : ManyBars s u₀ v₀ first final reachBoth.tail :=
    accumulate g e itinerary p.2.2.1 (by decide)
  exact ⟨m,p.2.2.2.short g (Fan.fixed_length g t.1 k t.2.1 (by decide) p.2.1)⟩

end Post
end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
