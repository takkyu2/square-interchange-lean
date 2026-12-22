module

public import Toth.Detect
public import Toth.Flight

/-! An inverse candidate must have an original trajectory counted by the two-reader far-passage statistic. -/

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

variable {U : Set Site} {u : Point} {l : List Point} {r n b : ℕ} {g : Pin}

theorem follow (k : Trip s ω U C p q) (h : q.1 ∈ U) :
    ∃ i, Track s ω U p q i := by
  induction k with
  | last a => exact ⟨_,Track.snoc .nil a h⟩
  | head a e _ ih =>
    obtain ⟨i,t⟩ := ih h
    exact ⟨_,(Track.snoc Track.nil a e.1).concat t⟩

theorem visit (k : Stitch s ω D C c p q l) (h : u ∈ p::l) :
    ∃ i, Track s ω D p u i := by
  induction k with
  | last =>
    obtain rfl := List.mem_singleton.mp h
    exact ⟨_,.nil⟩
  | head a b _ ih =>
    rcases List.mem_cons.mp h with rfl|v
    · exact ⟨_,.nil⟩
    obtain ⟨_,w⟩ := ih v
    obtain ⟨_,t⟩ := follow (a.1.change (zone_subset ..)) b.1
    exact ⟨_,t.concat w⟩

def Depth (D : Finset Site) (c : Site → I) (b d n : ℕ) : Prop :=
  (∀ x y, x ∈ D → y ∈ D → c x = c y → y ∈ square b → x ∈ square d) ∧
    square (d+2*n) ⊆ D

theorem Depth.distance (k : Depth D c b d n)
    (h : door D g.2.1) {z : Site} (e : z ∈ square d) :
    ∃ t, coord t (entry D g).1 + 2*(n:ℤ) ≤ coord t z := by
  have a : src D g.2.1 ∉ square (d+2*n) := fun w => h.1 (k.2 w)
  have w : span (src D g.2.1) (dst D g.2.1) ≤ 1 := by
    unfold src dst
    split <;> simp [span,tip] <;> cases g.2.1.2 <;> decide
  by_contra! t
  have a₁ := t (false,false)
  have a₂ := t (false,true)
  have a₃ := t (true,false)
  have a₄ := t (true,true)
  simp [coord,axis,entry] at a₁ a₂ a₃ a₄
  rw [square_iff] at a e
  unfold span at w
  omega

theorem Depth.far (k : Depth D c b d n) (h : door D g.2.1)
    {P : Route} (w : Starts s ω D C c (entry D g) P)
    (e : Near (unit c) (region D c) b P.letters) :
    Grid.Far s ω D univ n (entry D g) := by
  obtain ⟨z,⟨a,ha,m⟩,e⟩ := e
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  have zv := Finset.mem_filter.mp (show z ∈ area D c (unit c v) from m)
  have vz : v.1 ∈ square d := k.1 _ z (w.read _ hv).mem zv.1 zv.2.symm e
  obtain ⟨l,hl,f⟩ := w.shape
  rw [hl] at hv
  obtain ⟨i,t⟩ := visit f hv
  exact ⟨_,_,Set.mem_univ _,t,k.distance h vz⟩

theorem Depth.bound (k : Depth D c b d n) (s : ℝ) (ω : Sample) (C : Set Site) :
    ((detect D C c b (data s D C c ω)).card:ℝ) ≤ farCount s D (incident D) n univ ω := by
  unfold farCount Dial.number
  rw [← Finset.card_image_of_injective _ (entry_inj D)]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp
  obtain ⟨t,v,g,e⟩ := detect_mem.mp hp
  rcases g.1 with l|⟨i,u,hi,h,d,rfl⟩
  · exact (t l.2.2).elim
  have a : u.1 ∈ incident D := incident_mem.mpr ⟨_,d.2,by unfold dst adjacent;split <;> simp⟩
  exact Finset.mem_image.mpr ⟨(i,u),Finset.mem_filter.mpr
    ⟨mem_pins.mpr ⟨hi,a,h⟩,(traveled_iff (g := (i,u)) (ω := ω) d h).mpr (k.far d g e)⟩,rfl⟩

end Account
end Room
end Trace
end Toth
