module

public import Toth.InsideRepair

/-! Arrange the outermost loop first so a later intervention at the middle loop cannot destroy its prefix. -/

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

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {D' : Finset Site} {A' B' : Set Site} {f : Site → Site} {i j k h : ℕ}

variable {a b r u : Bar} {Z : List Bar} {ξ η α β x y : Site} {pos : Bool}

open Filter Toth.Dyadic
variable {u₀ v₀ : ℕ}

variable {v w t : List Site} {R : ℕ} {B₀ : Bar} {P₀ Q₀ : List Bar}


namespace Circuit

def approach := loop 3200 6000
def lastLoop := loop 2000 12000
def itinerary := lastLoop ++ centerLoop ++ approach

def Pattern (n : ℕ) (v : List Site) :=
  Rim {z | z ∈ v} (64*n) (600*n) ∧
    (∃ p q, v = p ++ q ∧ (∀ z ∈ p, z ∉ square (2500*n)) ∧ Rim {z | z ∈ p} (64*n) (4096*n)) ∧
    (∃ p q, v = p ++ q ∧ (∀ z ∈ q, z ∉ square (700*n)) ∧ Rim {z | z ∈ q} (64*n) (2250*n))

def filterRoute (D : Finset Site) (n : ℕ) (_ : Edge) (z : Logbook) :=
  ∃ y j L, z = (y,j)::L ∧ y ∉ D ∧ Pattern n (L.reverse.map Prod.fst)

def count (s : ℝ) (D : Finset Site) (C : Set Site) (n : ℕ) :=
  Dial.number s (incident D) D C (filterRoute D n)

def choices (s : ℝ) (D : Finset Site) (C : Set Site) (n : ℕ) (ω : Sample) :=
  (accepted s (incident D) D C (filterRoute D n) ω).image (entry D)

theorem listed (s : ℝ) (D : Finset Site) (C : Set Site) (n : ℕ) (ω : Sample) :
    ((choices s D C n ω).card:ℝ) = count s D C n ω := by
  rw [choices,Finset.card_image_of_injective _ (entry_inj _)]
  rfl

theorem concentrated (s : ℝ) (D : Finset Site) (C : Set Site) (n : ℕ) :
    Concentrated (law s) (count s D C n) := bounded_sources ..

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem checked : Good beginBar itinerary := by
  simp only [itinerary,approach,centerLoop,lastLoop,loop,beginBar,List.cons_append,
    List.nil_append,Good,Order,Small,Spaced,rail,rod]
  norm_num

theorem avoids_inner : Clear 64 itinerary := by
  have x : Clear 64 lastLoop := loop_clear (by decide) (by decide)
  have y : Clear 64 centerLoop := loop_clear (by decide) (by decide)
  have z : Clear 64 approach := loop_clear (by decide) (by decide)
  intro b h
  rcases List.mem_append.mp h with l|l
  · rcases List.mem_append.mp l with i|i
    · exact x _ i
    exact y _ i
  exact z _ l


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem apart : itinerary.Pairwise Spaced := by
  apply spaced_of_check
  decide

theorem windows (h : Contiguous v) (f : Fits point (footprint n j itinerary) v) (t : j ≤ 64) :
    Pattern n v := by
  have x : lastLoop ≠ [] := by decide
  have y : centerLoop ≠ [] := by decide
  have z : approach ≠ [] := by decide
  obtain ⟨p,i,q,k,a,b⟩ := parts (P₀ := lastLoop++centerLoop) (Q₀ := approach) (by simp [x]) z f
  have f' := f
  rw [itinerary,List.append_assoc] at f'
  obtain ⟨r,u,w,l,c,d⟩ := parts x (by simp [y]) f'
  refine ⟨?_,?_,?_⟩
  · have v₀ : Contiguous (r++[u]) := Contiguous.part (w := w) (by rwa [← l])
    obtain ⟨a,o,b,m,_,k⟩ := parts y z c
    have v₁ := (show Contiguous (a++o::b) from m ▸ v₀).tail
    apply surround (d := 300) (t := 9000) (j := j) _ t (by decide) (by decide) (by decide)
    refine ⟨_,v₁,k,fun z t => ?_⟩
    change z ∈ v
    have q' : z ∈ r++[u] := by rw [m];simp [t]
    rw [l];simp at q' ⊢;tauto
  · refine ⟨p++[i],q,by simp [k],?_,?_⟩
    · exact clear_lane t (show Clear 2500 approach from loop_clear (by decide) (by decide)) a
    exact surround (d := 3200) (t := 6000) ⟨_,Contiguous.part (w := q) (by rwa [← k]),a,
      fun _ l => l⟩ t (by decide) (by decide) (by decide)
  refine ⟨r,u::w,l,?_,?_⟩
  · exact clear_lane t (show Clear 700 lastLoop from loop_clear (by decide) (by decide)) d
  exact surround (d := 2000) (t := 12000) ⟨_,Contiguous.tail (v := r) (by rwa [← l]),d,
    fun _ m => m⟩ t (by decide) (by decide) (by decide)

theorem accepts_coil (f : C ⊆ square (64*n)) (t : j ≤ 64)
    (w : g ∈ accepted s (incident D) D ∅ (test D A B (footprint n j itinerary)) ω) :
    g ∈ accepted s (incident D) D C (filterRoute D n) ω := by
  obtain ⟨k,a,b,z,h,_,y,d,L,e,z₁,_,i⟩ := Finset.mem_filter.mp w
  obtain ⟨l,m,r⟩ := recorded h
  obtain ⟨o,u⟩ := List.cons.inj (r.symm.trans e)
  have z₂ : L.reverse.map Prod.fst = l.map Prod.fst := by
    rw [← u,List.reverse_reverse,List.map_map];rfl
  rw [z₂] at i
  have g' : Journey s ω D C (entry D g) z.1 l := by
    apply permit m
    intro x v k
    exact clear_lane t (b := endBar) (Z := itinerary.tail) avoids_inner i _
      (List.mem_map.mpr ⟨_,v,rfl⟩) (f k)
  exact Finset.mem_filter.mpr ⟨k,a,b,z,history_iff.mpr ⟨_,g',r⟩,y,d,L,e,z₁,
    z₂.symm ▸ windows (traces m) i t⟩

def support (s : ℝ) (n : ℕ) (C : Set Site) :=
  ∫ ω, count s (arena n) C n ω ∂law s

theorem support_le (s : ℝ) (f : C ⊆ square (64*n)) :
    traffic s n beginBar endBar itinerary.tail ≤ support s n C := by
  refine integral_mono (observed ..).focus.finite (concentrated ..).finite ?_
  intro ω
  apply Nat.cast_le.mpr
  change (census s (arena n) (input n beginBar) (output n endBar)
    (footprint n itinerary.tail.length itinerary) ω).card ≤ _
  rw [census,Finset.card_image_of_injective _ (entry_inj _)]
  exact Finset.card_le_card fun _ m => accepts_coil f (j := itinerary.tail.length) (by decide) m

def ReturnsMany (s : ℝ) (u v : ℕ) :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop, good s u v i →
    ∀ C : Set Site, C ⊆ square (64*2^i) → a * scale s i ≤ support s (2^i) C

theorem returns (g : Growing s) (t : Fan.Long s u₀ v₀ extent) (p : Priced s beginBar itinerary) :
    ReturnsMany s u₀ v₀ := by
  have v : ManyBars s u₀ v₀ beginBar endBar itinerary.tail :=
    accumulate g t checked p (by decide)
  obtain ⟨m,h,e⟩ := v
  refine ⟨m,h,?_⟩
  filter_upwards [e] with i y
  exact fun z _ f => (y z).trans (support_le s f)


theorem many (hs : 0 < s) (g : Growing s) :
    ∃ b, ReturnsMany s 6 (b+6) := by
  obtain ⟨b,t⟩ := Fan.has_width 6
  refine ⟨b,returns g (Fan.fixed_length g le_rfl le_rfl t (by decide) (Fan.premiums s hs _ _)) ?_⟩
  exact all_priced hs checked apart (by decide)

end Circuit
end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
