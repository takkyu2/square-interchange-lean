module

public import Toth.Batches
public import Toth.ScaleRange

/-! Cut each affected trajectory at its first entry into the patch and its last exit. -/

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

namespace Passage

open Ear Pace Renewal Renewal.Layout Renewal.KeyEdit Real Filter Course.Bars
variable {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {C A W : Set Site}
  {lab : Site → Site} {p q z : Point} {x y w : Site} {l m n j k i r h d a N M : ℕ}
  {P Q F G R : Route} {H U V : Finset Site} {u t b e : List Point}
  {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}
  {z₀ : Point × Point} {R₀ R₁ : Event} {τ : Survey L}
  {E Y S : Set Sample} {ρ : Measure Sample}

variable {F₀ : Finset (Point × Point)} {η : Sample} {α : Type} [Fintype α]
  {x₀ y₀ : α → Point} {via : α → Site}

def ChangedRoom (D : Finset Site) (lab : Site → Site) (U : Finset Site)
    (s : ℝ) (C : Set Site) (ω : Sample) (p : Point) :=
  Room.port s ω D C p ∧ ∃ P, Starts s ω D C lab p P ∧ ¬Free (Target.affected U lab) P.letters

structure SectionAt (D : Finset Site) (lab : Site → Site) (U : Finset Site)
    (s : ℝ) (C : Set Site) (ω : Sample) (p : Point) where
  route : Route
  run : Starts s ω D C lab p route
  pre : List Point
  post : List Point
  head : Point
  cut : Trim (Target.affected U lab) route pre head post
  clear : Free (Target.affected U lab) pre

theorem ChangedRoom.section_exists (h : ChangedRoom D lab U s C ω p) :
    Nonempty (SectionAt D lab U s C ω p) := by
  obtain ⟨_,P,v,e⟩ := h
  obtain ⟨l,x,r,t,f⟩ := trim_first e
  exact ⟨⟨P,v,l,r,x,t,f⟩⟩

def ChangedRoom.pick (h : ChangedRoom D lab U s C ω p) := Classical.choice h.section_exists

namespace SectionAt

variable (a : SectionAt D lab U s C ω p)

def finish := mirror (Target.side (Ear.tip a.route a.post))

theorem entry_key (b : Whole D U lab) : a.head ∈ gates s ω U C :=
  Target.trim_entry b a.run a.cut

theorem exit_key (b : Whole D U lab) :
    a.finish ∈ gates s ω U C ∧ toNext D C (mirror a.finish) = Ear.tip a.route a.post := by
  rw [finish,mirror_mirror]
  exact Target.trim_exit b a.run a.cut

theorem pair (e : Trim (Target.affected U lab) P u q t) (v : Starts s ω D C lab z P)
    (f : p ≠ z) : a.head ≠ q := a.cut.pair e a.run.2.1 v.2.1 (a.run.ne v f)

theorem distinct (b : Whole D U lab) (e : Trim (Target.affected U lab) P u q t)
    (v : Starts s ω D C lab z P) (f : p ≠ z) :
    a.finish ≠ mirror (Target.side (Ear.tip P t)) := by
  intro h
  have r := (a.exit_key b).2
  rw [h,mirror_mirror,(Target.trim_exit b v e).2] at r
  exact a.cut.different e a.run.2.1 v.2.1 (a.run.ne v f) r.symm

end SectionAt

theorem all_edges (h : Interior L σ g s A) (u : ∀ z ∈ U, z ∈ A) :
    incident (precinct L σ U) ⊆ core D := by
  intro e t
  obtain ⟨x,v,w⟩ := incident_mem.mp t
  obtain ⟨d,b⟩ := precinct_mem.mp v
  have a := (wins L σ d).label
  have i := (label_used (σ := σ) injective_id).mpr ⟨_,a,rfl⟩
  have j : room L σ (owner L σ x) ∈ vicinityOf L σ id g (owner L σ x) :=
    Budgeting.neighbour.mpr ⟨i,by simp [Budgeting.spacing]⟩
  exact (h _ a (u _ b)).1 (Finset.mem_biUnion.mpr
    ⟨_,j,incident_mem.mpr ⟨_,area_mem.mpr ⟨d,rfl⟩,w⟩⟩)

theorem gate_kind (u : incident U ⊆ core D) (m : p ∈ gates s ω U {x,y}) :
    free D {x,y} (mirror p) ∨ p = base x ∨ p = base y := by
  rcases mem_gates.mp m with ⟨_,v,w⟩|⟨i,t,_,_,d,rfl⟩
  · exact .inr (by rw [eq_base w];rcases v with v|v <;> simp [show p.1 = _ from v])
  have e : t.1 ∈ incident U := (Finset.mem_filter.mp (walls_iff.mpr d)).1
  obtain ⟨a,b⟩ := core_iff.mp (u e)
  rw [wall_mirror]
  exact .inl ⟨by unfold Dial.src;split <;> assumption,by simp [timeZero]⟩

def routeTip (D : Finset Site) (lab : Site → Site) (U : Finset Site) (s : ℝ) (C : Set Site)
    (ω : Sample) (p : Point) :=
  if h : ChangedRoom D lab U s C ω p then Ear.tip h.pick.route h.pick.post else .inr p

theorem tip_injective (s : ℝ) (D U : Finset Site) (lab : Site → Site) (C : Set Site) (ω : Sample) :
    Set.InjOn (routeTip D lab U s C ω) {p | ChangedRoom D lab U s C ω p} := by
  intro p hp q hq t
  change ChangedRoom _ _ _ _ _ _ _ at hp hq
  rw [routeTip,routeTip,dite_eq_left hp,dite_eq_left hq] at t
  by_contra v
  exact hp.pick.cut.different hq.pick.cut hp.pick.run.2.1 hq.pick.run.2.1
    (hp.pick.run.ne hq.pick.run v) t

theorem tip_mem (b : Whole D U lab) (v : incident U ⊆ core D)
    (d : ChangedRoom D lab U s {x,y} ω p) :
    routeTip D lab U s {x,y} ω p ∈ innerExits D {x,y} (gates s ω U {x,y}) ∪
      ({toNext D {x,y} (base x),toNext D {x,y} (base y)} : Finset (Point ⊕ Point)) := by
  obtain ⟨h,r⟩ := d.pick.exit_key b
  rw [routeTip,dite_eq_left d,← r]
  rcases gate_kind v h with a|a|a
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨h,a⟩,rfl⟩)
  · simp [a]
  simp [a]

theorem cost_entries (v : Layout.Family s g a k N M) (h : Interior L σ g s A)
    (e : FixedPlan L σ g s U V j ω) (b : ∀ z ∈ repairBody L g U V, z ∈ A)
    (d : t.Nodup) (x y : Site) :
    Corridor.score (ChangedRoom D (owner L σ) (precinct L σ (repairBody L g U V)) s {x,y} ω) t ≤
      exitLimit g j + 2 := by
  let F := precinct L σ (repairBody L g U V)
  let T := ChangedRoom D (owner L σ) F s {x,y} ω
  let S := (t.filter (fun z => decide (T z))).toFinset
  let I := innerExits D {x,y} (gates s ω F {x,y})
  let W := ({toNext D {x,y} (base x),toNext D {x,y} (base y)} : Finset (Point ⊕ Point))
  have z (p : Point) (u : p ∈ S) : T p :=
    of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp u)).2
  have w : S.card ≤ (I ∪ W).card :=
    Finset.card_le_card_of_injOn (routeTip D (owner L σ) F s {x,y} ω)
      (fun p m => tip_mem whole_precinct (all_edges h b) (z _ m))
      ((tip_injective ..).mono (fun _ u => z _ u))
  have y₀ : W.card ≤ 2 := (Finset.card_insert_le ..).trans (by simp)
  obtain ⟨_,r⟩ := e.1
  exact (Corridor.score_bound d S (fun p i hp => List.mem_toFinset.mpr
    (List.mem_filter.mpr ⟨i,decide_eq_true hp⟩))).trans (w.trans
      ((Finset.card_union_le ..).trans (Nat.add_le_add (exits_le v.regular r e.2.le _) y₀)))

end Passage
end Tube
end Account
end Room
end Trace
end Toth
