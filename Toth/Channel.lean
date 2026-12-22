module

public import Toth.Coil
public import Toth.PairBounds

/-! The number of complete trips between two windows is itself a two-read statistic. -/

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

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

def Channel (s : ℝ) (D : Finset Site) (A B : Set Site) (ω : Sample) (p : Point) :=
  Room.port s ω D ∅ p ∧ (mirror p).1 ∈ A ∧ (dest s ω D ∅ p).1 ∈ B

def stream (s : ℝ) (D : Finset Site) (A B : Set Site) (ω : Sample) :=
  (gates s ω D ∅).filter fun p => (mirror p).1 ∈ A ∧ (dest s ω D ∅ p).1 ∈ B

def count (s : ℝ) (D : Finset Site) (A B : Set Site) (ω : Sample) :=
  ((stream s D A B ω).card : ℝ)

def mean (s : ℝ) (D : Finset Site) (A B : Set Site) :=
  ∫ ω, count s D A B ω ∂law s

theorem member : p ∈ stream s D A B ω ↔ Channel s D A B ω p := by
  rw [stream,Finset.mem_filter,mem_gates,Channel]

theorem through (h : Channel s D A B ω p) (c : Site → I) :
    ∃ P, Starts s ω D ∅ c p P ∧ (mirror p).1 ∈ A ∧ P.terminal.1 ∈ B := by
  obtain ⟨_,e⟩ := h.1.start c
  exact ⟨_,e,h.2.1,e.end_eq.symm ▸ h.2.2⟩

theorem arrive (h : Starts s ω D ∅ c p P) (a : (mirror p).1 ∈ A) (e : P.terminal.1 ∈ B) :
    Channel s D A B ω p := ⟨h.1,a,h.end_eq ▸ e⟩

theorem journey {U : Set Site} (t : Trip s ω U C p q) (f : free U C p) :
    ∃ l, Journey s ω U C p q l := by
  induction t with
  | last e => exact ⟨_,.cons f e .nil⟩
  | head e b _ ih =>
    obtain ⟨_,a⟩ := ih b
    exact ⟨_,.cons f e a⟩

theorem done (i : Room.port s ω D ∅ p) : (dest s ω D ∅ p).1 ∉ D :=
  fun t => i.stop ⟨t,by simp⟩

def complete (D : Finset Site) (A B : Set Site) (e : Edge) (z : Logbook) :=
  src D e ∈ A ∧ ∃ v l, z = v::l ∧ v.1 ∉ D ∧ v.1 ∈ B

theorem complete_iff {g : Pin} (k : g ∈ pins s (incident D) ω) :
    accepts (real ω) s D ∅ g (complete D A B) ↔
      Channel s D A B ω (entry D g) ∧ door D g.2.1 := by
  have v := mem_pins.mp k
  have a₁ : (mirror (entry D g)).1 = src D g.2.1 := by
    rcases g with ⟨i,t⟩
    rw [wall_mirror]
  constructor
  · rintro ⟨a,b,z,h,e,t,u,j,l,w⟩
    obtain ⟨m,y,m'⟩ := recorded h
    obtain rfl := (List.cons.inj (m'.symm.trans j)).1
    have p : Room.port s ω D ∅ (entry D g) := .inr ⟨g.1,g.2,v.1,b,a,rfl⟩
    have n : ¬ free D ∅ z.1 := fun q => l q.1
    have d := p.end_iff.mpr ⟨y.travel ⟨p.inside,by simp⟩ n,n⟩
    exact ⟨⟨p,a₁.symm ▸ e,d.symm ▸ w⟩,a⟩
  rintro ⟨⟨p,e,z⟩,a⟩
  obtain ⟨l,t⟩ := journey p.destination.2 ⟨p.inside,by simp⟩
  exact ⟨a,v.2.2,⟨dest s ω D ∅ (entry D g), letter (dest s ω D ∅ (entry D g)) :: (l.map letter).reverse⟩,
    history_iff.mpr ⟨l,t,rfl⟩,a₁ ▸ e,_,_,rfl,done p,z⟩

theorem image (s : ℝ) (D : Finset Site) (A B : Set Site) (ω : Sample) :
    (accepted s (incident D) D ∅ (complete D A B) ω).image (entry D) =
      stream s D A B ω := by
  ext p
  rw [member,Finset.mem_image]
  constructor
  · rintro ⟨g,h,rfl⟩
    obtain ⟨u,e⟩ := Finset.mem_filter.mp h
    exact ((complete_iff u).mp e).1
  rintro ⟨h,a,b⟩
  rcases h with l|⟨i,u,m,e,d,rfl⟩
  · exact (l.2.1.elim)
  have t : u.1 ∈ incident D := incident_mem.mpr ⟨_,d.2,by unfold dst adjacent;split <;> simp⟩
  have k : (i,u) ∈ pins s (incident D) ω := mem_pins.mpr ⟨m,t,e⟩
  exact ⟨_,Finset.mem_filter.mpr ⟨k,(complete_iff k).mpr
    ⟨⟨.inr ⟨i,u,m,e,d,rfl⟩,a,b⟩,d⟩⟩,rfl⟩

theorem focus (s : ℝ) (D : Finset Site) (A B : Set Site) :
    Concentrated (law s) (count s D A B) := by
  have j : count s D A B = number s (incident D) D ∅ (complete D A B) := by
    funext ω
    rw [count,← image,Finset.card_image_of_injective _ (entry_inj D)]
    rfl
  rw [j]
  exact bounded_sources ..


theorem measurable_channel (s : ℝ) (D : Finset Site) (A B : Set Site) (p : Point) :
    Measurable fun ω => Channel s D A B ω p := by
  have k (ω : Sample) : (dest s ω D ∅ p).1 ∈ B ↔
      ∃ q : Point, dest s ω D ∅ p = q ∧ q.1 ∈ B :=
    ⟨fun e => ⟨_,rfl,e⟩,by rintro ⟨_,rfl,a⟩;exact a⟩
  simp_rw [Channel,k]
  exact (measurable_port ..).and (measurable_const.and
    (Measurable.exists fun _ => (measurable_dest_eq ..).and measurable_const))


end Tube
end Account
end Room
end Trace
end Toth
