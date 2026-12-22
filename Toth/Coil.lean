module

public import Toth.Journal
public import Toth.Depth

/-! A single direction-independent passage test sufficient for the three-step relay. -/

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

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D A : Finset Site} {C : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d : ℕ} {K : ℝ≥0∞}

open Planar

variable {n m b r : ℕ} {l L : List Site} {w : List Point} {g : Pin}

def Coil (r m b d : ℕ) (L : List Site) :=
  Rim {z | z ∈ L} r m ∧
    (∃ u v, L = u ++ v ∧ (∀ z ∈ u, z ∉ square d) ∧ Rim {z | z ∈ u} r b) ∧
    (∃ u v, L = u ++ v ∧ (∀ z ∈ v, z ∉ square d) ∧ Rim {z | z ∈ v} r b)

def Narrow (D : Finset Site) (c : Site → I) (m d : ℕ) :=
  ∀ x y, x ∈ D → y ∈ D → c x = c y → y ∈ square m → x ∈ square d

theorem reached (e : ∀ z, z ∈ l.map c ↔ z ∈ w.map (unit c)) (t : ∀ z ∈ l, z ∈ D) :
    {z | z ∈ l} ⊆ touched (unit c) (region D c) w := by
  intro z hz
  exact ⟨c z,(e _).mp (List.mem_map.mpr ⟨z,hz,rfl⟩),Finset.mem_filter.mpr ⟨t z hz,rfl⟩⟩

theorem Narrow.away (k : Narrow D c m d)
    (e : ∀ z, z ∈ l.map c ↔ z ∈ w.map (unit c)) (t : ∀ z ∈ l, z ∈ D)
    (a : ∀ z ∈ l, z ∉ square d) : ¬Near (unit c) (region D c) m w := by
  rintro ⟨y,⟨u,hu,w⟩,d⟩
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ((e u).mpr hu)
  have x := Finset.mem_filter.mp (show y ∈ area D c (c z) from w)
  exact a _ hz (k z y (t _ hz) x.1 x.2.symm d)

theorem Coil.rings (h : Coil r m b d L) (k : Narrow D c m d)
    (e : Runs (L.map c) (w.map (unit c))) (t : ∀ z ∈ L, z ∈ D) :
    Rings (unit c) (region D c) r m b w := by
  refine ⟨h.1.mono (reached e.same t),?_,?_⟩
  · obtain ⟨u,v,f,z,j⟩ := h.2.1
    subst L
    obtain ⟨a,b,l,g⟩ := e.prefix_eq (u.map c) (v.map c) (by simp)
    obtain ⟨l₁,l₂,f,rfl,rfl⟩ := List.map_eq_append_iff.mp l
    have y (x) (hx : x ∈ u) := t _ (List.mem_append_left v hx)
    exact ⟨l₁,l₂,f,k.away g y z,j.mono (reached g y)⟩
  obtain ⟨u,v,f,z,j⟩ := h.2.2
  subst L
  obtain ⟨a,b,l,g⟩ := e.suffix_eq (u.map c) (v.map c) (by simp)
  obtain ⟨l₁,l₂,f,rfl,rfl⟩ := List.map_eq_append_iff.mp l
  have y (x) (hx : x ∈ v) := t _ (List.mem_append_right u hx)
  exact ⟨l₁,l₂,f,k.away g y z,j.mono (reached g y)⟩

def winds (D : Finset Site) (r m b d : ℕ) (_ : Edge) (z : Logbook) :=
  ∃ y j L, z = (y,j)::L ∧ y ∉ D ∧ Coil r m b d (L.reverse.map Prod.fst)

def abundance (s : ℝ) (D : Finset Site) (C : Set Site) (r m b d : ℕ) :=
  Dial.number s (incident D) D C (winds D r m b d)

theorem abundance_concentrated (s : ℝ) (D : Finset Site) (C : Set Site) (r m b d : ℕ) :
    Concentrated (law s) (abundance s D C r m b d) := bounded_sources ..

theorem Narrow.turns (k : Narrow D c m d)
    (h : g ∈ accepted s (incident D) D C (winds D r m b d) ω) :
    Returner s ω D C c r m b (entry D g) := by
  obtain ⟨e,j,i,z,ht,y,v,L,he,hy,coil⟩ := Finset.mem_filter.mp h
  obtain ⟨l,w,f⟩ := recorded ht
  have a := List.cons.inj (f.symm.trans he)
  obtain rfl : z.1.1 = y := congrArg Prod.fst a.1
  have m : free D C (entry D g) := ⟨j.2,by simp [timeZero,entry]⟩
  have u : ¬free D C z.1 := fun t => hy t.1
  have p : Room.port s ω D C (entry D g) :=
    .inr ⟨g.1,g.2,(mem_pins.mp e).1,i,j,rfl⟩
  obtain ⟨G,g',o,t⟩ := w.route m u p c
  have f : L.reverse.map Prod.fst = l.map Prod.fst := by
    rw [← a.2,List.reverse_reverse,List.map_map];rfl
  rw [f] at coil
  refine ⟨by simp [timeZero,entry],G,g',by rw [o];exact hy,coil.rings k ?_ ?_⟩
  · rw [List.map_map];exact t
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact (w.mem hx).1

def entrants (s : ℝ) (D : Finset Site) (C : Set Site) (r m b d : ℕ) (ω : Sample) :=
  (accepted s (incident D) D C (winds D r m b d) ω).image (entry D)

theorem entrants_card (s : ℝ) (D : Finset Site) (C : Set Site) (r m b d : ℕ) (ω : Sample) :
    ((entrants s D C r m b d ω).card:ℝ) = abundance s D C r m b d ω := by
  rw [entrants,Finset.card_image_of_injective _ (entry_inj _)]
  rfl

end Account
end Room
end Trace
end Toth
