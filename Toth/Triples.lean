module

public import Toth.Coiled

/-! The same ordered crossings provide all central stopping sets at once. -/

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

theorem permit (t : Journey s ω D ∅ p q l) (z : ∀ x ∈ l, x.1 ∉ C) :
    Journey s ω D C p q l := by
  induction t with
  | nil => exact .nil
  | cons f a _ ih =>
    exact .cons ⟨f.1,fun _ => z _ (List.mem_cons_self ..)⟩ a (ih fun _ h => z _ (by simp [h]))

theorem accepts_coil (f : C ⊆ square (64*n)) (t : j ≤ 64)
    (w : g ∈ accepted s (incident D) D ∅ (test D A B (footprint n j sketch)) ω) :
    g ∈ accepted s (incident D) D C (winds D (64*n) (600*n) (4096*n) (700*n)) ω := by
  obtain ⟨k,a,b,z,h,_,y,d,L,e,z₁,_,i⟩ := Finset.mem_filter.mp w
  obtain ⟨l,m,r⟩ := recorded h
  obtain ⟨o,u⟩ := List.cons.inj (r.symm.trans e)
  have z₂ : L.reverse.map Prod.fst = l.map Prod.fst := by
    rw [← u,List.reverse_reverse,List.map_map];rfl
  rw [z₂] at i
  have g' : Journey s ω D C (entry D g) z.1 l := by
    apply permit m
    intro x v k
    exact clear_lane t (b := endBar) (Z := sketch.tail) avoids_inner i _
      (List.mem_map.mpr ⟨_,v,rfl⟩) (f k)
  exact Finset.mem_filter.mpr ⟨k,a,b,z,history_iff.mpr ⟨_,g',r⟩,y,d,L,e,z₁,
    z₂.symm ▸ windows (traces m) i t⟩

def support (s : ℝ) (n : ℕ) (C : Set Site) :=
  ∫ ω, abundance s (arena n) C (64*n) (600*n) (4096*n) (700*n) ω ∂law s

theorem support_le (s : ℝ) (f : C ⊆ square (64*n)) :
    traffic s n beginBar endBar sketch.tail ≤ support s n C := by
  refine integral_mono (observed ..).focus.finite (abundance_concentrated ..).finite ?_
  intro ω
  apply Nat.cast_le.mpr
  change (census s (arena n) (input n beginBar) (output n endBar)
    (footprint n sketch.tail.length sketch) ω).card ≤ _
  rw [census,Finset.card_image_of_injective _ (entry_inj _)]
  exact Finset.card_le_card fun _ m => accepts_coil f (j := sketch.tail.length) (by decide) m

def ReturnsMany (s : ℝ) (u v : ℕ) :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop, good s u v i →
    ∀ C : Set Site, C ⊆ square (64*2^i) → a * scale s i ≤ support s (2^i) C

theorem returns (g : Growing s) (t : Fan.Long s u₀ v₀ extent) (p : Priced s beginBar sketch) :
    ReturnsMany s u₀ v₀ := by
  have v : ManyBars s u₀ v₀ beginBar endBar sketch.tail :=
    accumulate g t checked p (by decide)
  obtain ⟨m,h,e⟩ := v
  refine ⟨m,h,?_⟩
  filter_upwards [e] with i y
  exact fun z _ f => (y z).trans (support_le s f)

def Prices (s : ℝ) (u b : ℕ) :=
  6 ≤ u ∧ Fan.Wide u b ∧ Fan.Premiums s b (64*2^b*extent) ∧ Priced s beginBar sketch

theorem Prices.many {b : ℕ} (h : Prices s u₀ b) (l : b+6 ≤ v₀) (g : Growing s) :
    ReturnsMany s u₀ v₀ :=
  returns g (Fan.fixed_length g h.1 l h.2.1 (by decide) h.2.2.1) h.2.2.2

end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
