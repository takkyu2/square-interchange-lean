module

public import Toth.Waive
public import Toth.Tickets

/-! Detecting early returns from the same finite ledger used to price active exchanges. -/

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

open Marks Marks.Bands Marks.Bands.Cover Excursion

variable {X Y U V : Site}

def Waiting (D : Finset Site) (X Y : Site) (R : Log) : Prop :=
  ∃ z ∈ ({X,Y} : Set Site), ∃ a : Route, Follows (mapOf D {X,Y} R) a ∧
    inlet a = .inl (base z) ∧ a.terminal.1 ∈ D

def Both (s : ℝ) (ω : Sample) (D : Finset Site) (X Y : Site) :=
  (dest s ω D {X,Y} (base X)).1 ∉ D ∧ (dest s ω D {X,Y} (base Y)).1 ∉ D

theorem ready (hx : X ∈ D) (hy : Y ∈ D) :
    ¬ Waiting D X Y (data s D {X,Y} c ω) ↔ Both s ω D X Y := by
  have z {U : Site} (u : U ∈ ({X,Y} : Set Site)) : Room.port s ω D {X,Y} (base U) :=
    .inl ⟨by rcases u with (rfl|rfl); exact hx; exact hy,u,rfl,rfl⟩
  have b {U : Site} (u : U ∈ ({X,Y} : Set Site))
      (t : (dest s ω D {X,Y} (base U)).1 ∈ D) : Waiting D X Y (data s D {X,Y} c ω) := by
    obtain ⟨a,h⟩ := (z u).start c
    exact ⟨U,u,a,by rw [read_map];exact h.2.1,h.2.2,by rw [h.end_eq];exact t⟩
  constructor
  · exact fun h => ⟨fun t => h (b (by simp) t),fun t => h (b (by simp) t)⟩
  rintro h ⟨U,u,a,k,m,t⟩
  rw [read_map] at k
  have e : Starts s ω D {X,Y} c (base U) a := ⟨z u,k,m⟩
  rw [e.end_eq] at t
  rcases u with (rfl|rfl)
  · exact h.1 t
  exact h.2 t

theorem to_cut (reg : ∀ i, Regular (ω i)) (u : U ∈ ({X,Y} : Set Site)) (a : U ∈ D)
    (b : (dest s ω D {X,Y} (base U)).1 ∈ D) :
    ∃ V, (V = X ∨ V = Y) ∧ Arrival (graph (plane s ω)) (Cover.ports D X Y) U V := by
  have px : Room.port s ω D {X,Y} (base U) := .inl ⟨a,u,rfl,rfl⟩
  have stop := px.stop
  let q := dest s ω D {X,Y} (base U)
  have tz : timeZero q := by_contra fun e => stop ⟨b,fun k => (e k).elim⟩
  have t : q.1 ∈ ({X,Y} : Set Site) := by_contra fun e => stop ⟨b,fun _ => e⟩
  have sub : slot (Cover.ports D X Y) ⊆ border s ω D {X,Y} := by
    rintro p ⟨k,v⟩
    by_cases d : p.1 ∈ D
    · exact .inr (.inl ⟨d,Or.resolve_left v (not_not.mpr d),k⟩)
    refine .inl ⟨d,?_⟩
    rw [eq_base k]
    simp [Valid,base]
  refine ⟨q.1,t,(outside_return natural_plain reg).mp ?_⟩
  rw [← eq_base tz]
  exact (px.destination.2.exit px.inside stop (τ := id) (fun _ _ => rfl)
    (p := base U) rfl).up sub ⟨tz,.inr t⟩

theorem Waiting.dormant (h : Waiting D X Y (data s D {X,Y} c ω))
    (reg : ∀ i, Regular (ω i)) (hx : X ∈ D) (hy : Y ∈ D) : Dormant D X Y (plane s ω) := by
  have t : ¬Both s ω D X Y := fun k => (ready hx hy).mpr k h
  rw [Both,not_and_or,not_not,not_not] at t
  rcases t with t|t
  · obtain ⟨_,l,k⟩ := to_cut reg (by simp) hx t
    exact Dormant.left k l
  obtain ⟨_,l,k⟩ := to_cut reg (by simp) hy t
  exact Dormant.right k l

theorem unchanged (h : data s D C c ω = data s D C c ξ) (e : Skin s D C ω ξ) (p : Point) :
    Changed s D C p p ω ξ := by
  have g := resolved s ξ D C c
  rw [← read_map,h.symm,read_map,
    show {x | Room.port s ξ D C x} = {x | Room.port s ω D C x} from Set.ext fun x => (e.1 x).symm] at g
  intro z a
  rw [Equiv.swap_self,Equiv.refl_apply]
  exact g.eq (resolved ..) _ a


theorem Waiting.marks {η : Mask} (h : Waiting D X Y (data s D {X,Y} c ω))
    (e : Skin s D {X,Y} ω ξ) (k : data s D {X,Y} c ω = data s D {X,Y} c ξ)
    (reg : ∀ i, Regular (ω i)) (reg' : ∀ i, Regular (ξ i))
    (hx : X ∈ D) (hy : Y ∈ D) (ne : X ≠ Y) (d : η ∈ dark D) (a : Site) :
    point (plane s ξ) η a true = point (switched (plane s ω) X Y) η a true := by
  have idEq := (unchanged k e (base X)).on_marks e hx hx (by simp) (by simp) reg reg' d a
  have idSwap : switched (plane s ω) X X = plane s ω := by simp [switched]
  rw [idSwap] at idEq
  rw [idEq]
  apply point_ext
  intro m b
  have l := (h.dormant reg hx hy).invisible (stable_plane reg).1.injective hx hy ne
  exact l {z | η z = true} (fun z hz k => Bool.false_ne_true ((d z k).symm.trans hz)) a m b


end Account
end Room
end Trace
end Toth
