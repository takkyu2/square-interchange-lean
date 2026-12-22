module

public import Toth.NamedPivot
public import Toth.Keyring
public import Toth.RoomTariff

/-! Select the set of ordinary rooms to be used in a repair before truncating exterior clocks. -/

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

namespace Renewal
namespace Layout

open Budgeting Billing

variable {k i j l m r : ℕ} {s : ℝ} {u v w a b : ℤ} {D A B : Finset Site}
  {x y z p q : Site} {C : Set Site} {ω ξ : Sample}

variable {L : Lattice k D} {σ τ : Site → Fin (k+1)}

open Real
variable {e : Edge} {a₀ a₁ : Fin (k+1)}

variable {h : ℕ} {t : ℝ} {F J : Finset Edge}
open Pace

variable {W H Y G Z : Group} {X : Set Sample} {d : ℕ} {a' : ℝ} {I : Type*} {f : Site → I}


variable {g : Garden.Gauge} {U V I₀ B₀ : Finset Site} {R N : ℕ}

open Garden


variable {R T R' T' F₀ : Log} {a b c a₃ b₃ : Point}
  {n : ℕ} {t₀ : List Site} {l₀ : List (Point × Point)}
  {K : ℝ≥0∞} {ρ : Log → ℝ≥0∞} {mask : Finset Point → Point → Bool}
  {lab : Site → Site}

variable {u₁ : PanelRead L σ s} {X₁ Y₁ Z₁ : Set Sample}


variable {P₀ : ℕ} {E : Finset Edge} {ζ η : Sample}

variable {α : Type} [Fintype α] {x₀ y₀ : α → Point} {S : Finset Site} {N₀ : Nodes α U}


open Ear KeyEdit Planar

variable {P Q P' Q' : Route} {v₀ : Site → Bool} {sw : Bool}
  {l₁ l₂ l₃ l₄ l₅ l₆ : List Point} {jobs : List (Job Point)}
  {keep : Point → Bool} {O : Type} {ok : Point → Prop} {idx : Point → O}
  {V₀ : Finset (Point ⊕ Point)} {r₀ r₁ : Point → Point ⊕ Point}

def moveJob (u : Key) (κ : Rename) (j : Job Point) : Job Point :=
  ⟨KeyEdit.move u κ j.start,j.mid.map (KeyEdit.move u κ),KeyEdit.move u κ j.last⟩

def parents (lab : Site → Site) (jobs : List (Job Point)) :=
  (jobs.map fun j => unit lab j.start).toFinset

theorem parent_size (lab : Site → Site) (jobs : List (Job Point)) :
    (parents lab jobs).card ≤ jobs.length := by
  simpa only [parents,List.length_map] using List.toFinset_card_le (jobs.map fun j => unit lab j.start)

theorem move_spine (b : Spine (unit lab) v₀ (Target.affected A lab) l₁ l₂ l₃ jobs)
    (u : Key) (κ : Rename) :
    Spine (unit lab) v₀ (Target.affected A lab) (l₁.map (KeyEdit.move u κ))
      (l₂.map (KeyEdit.move u κ)) (l₃.map (KeyEdit.move u κ)) (jobs.map (moveJob u κ)) := by
  induction b with
  | nil => exact .nil
  | skip h t _ ih => exact .skip h t ih
  | safe h a b c _ ih =>
    rw [List.map_append,List.map_append,List.map_cons,List.map_cons]
    refine .safe h (moved_block a u κ) ?_ (moved_avoid c u κ) ih
    intro x t
    obtain ⟨y,g,rfl⟩ := List.mem_map.mp (show x ∈ (_::_).map (KeyEdit.move u κ) from t)
    exact b y g
  | @mark j p q e J h a _ ih =>
    have t : (j.block.map (KeyEdit.move u κ)) = (moveJob u κ j).block := by
      simp [Job.block,Job.loop,moveJob]
    rw [List.map_append,t]
    obtain ⟨x,l,z⟩ := h.2.2
    exact .mark ⟨h.1,h.2.1,_,List.mem_map_of_mem (f := KeyEdit.move u κ) l,z⟩
      (moved_avoid a u κ) ih

def Uses (lab : Site → Site) (v₀ : Site → Bool) (A : Finset Site) (P Q : Route)
    (F : Finset Site) :=
  ∃ j x r q m J, P.letters = j ++ x::r ∧ Target.affected A lab x ∧
    Spine (unit lab) v₀ (Target.affected A lab) j q m J ∧
    Clear (unit lab) m (x::r) ∧ Clear (unit lab) m Q.letters ∧ parents lab J = F

theorem Uses.move (a : Uses lab v₀ A P Q U) (u : Key) (κ : Rename) :
    Uses lab v₀ A (rewire u κ P) (rewire u κ Q) U := by
  obtain ⟨j,x,r,q,m,J,l,b,k,h,t,rfl⟩ := a
  refine ⟨_,KeyEdit.move u κ x,r.map (KeyEdit.move u κ),_,_,_,by simp [rewire,l],b,
    move_spine k u κ,?_,?_,?_⟩
  · unfold Clear
    rw [List.map_map,List.map_cons,List.map_map]
    exact h
  · unfold Clear rewire
    simp only [List.map_map]
    exact t
  unfold parents
  rw [List.map_map]
  rfl

theorem uses_equal (lab : Site → Site) (v : Site → Bool) (A : Finset Site) (P Q : Route)
    (u : Key) (κ : Rename) :
    Uses lab v A (rewire u κ P) (rewire u κ Q) = Uses lab v A P Q := by
  have h (P : Route) : rewire u κ.symm (rewire u κ P) = P := by
    simp [rewire,List.map_map,Function.comp_def]
  funext F
  exact propext ⟨fun e => by simpa only [h] using e.move u κ.symm,fun e => e.move u κ⟩

def pickedRooms (lab : Site → Site) (v : Site → Bool) (A : Finset Site) (P Q : Route) :=
  if h : ∃ U, Uses lab v A P Q U then h.choose else ∅

theorem pickedRooms_move (lab : Site → Site) (v : Site → Bool) (A : Finset Site) (P Q : Route)
    (u : Key) (κ : Rename) :
    pickedRooms lab v A (rewire u κ P) (rewire u κ Q) = pickedRooms lab v A P Q := by
  unfold pickedRooms
  rw [uses_equal]

theorem pickedRooms_valid (h : Preliminary (unit lab) v₀ (Target.affected A lab)
    P.letters Q.letters) : Uses lab v₀ A P Q (pickedRooms lab v₀ A P Q) := by
  obtain ⟨j,x,r,q,m,J,l,b,k,w,t⟩ := h
  have o : ∃ U, Uses lab v₀ A P Q U := ⟨_,_,_,_,_,_,_,l,b,k,w,t,rfl⟩
  rw [pickedRooms,dite_eq_left o]
  exact o.choose_spec

theorem parent_loc (b : Spine (unit lab) v₀ (Target.affected A lab) l₁ l₂ l₃ jobs)
    (t : SiteOf jobs a) : unit lab a ∈ parents lab jobs := by
  obtain ⟨j,m,rfl|rfl⟩ := t
  · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,m,rfl⟩)
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,m,(b.jobs m).1.2.1⟩)

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
