module

public import Toth.ProjectPaths

/-! Use a common coordinate system for original sites and their local boundary trajectories. -/

@[expose] public section
noncomputable section

open Classical Function Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace Toth
namespace Marks
namespace Bands
namespace Cover

open Cycles Trace Trace.Room Excursion Transit
open Trace.Room.Account Trace.Room.Account.Tube.Passage

variable {s : ℝ} {ω ξ : Sample} {D W I J : Finset Site} {A B U V : Set Site}
  {p q z : Point} {x y v a b u w : Site} {m i n j k r h d l N H : ℕ}
  {P Q R : List Point} {f g σ : Site → Site} {φ : Point → Point}
  {F G : Point → Point → Prop} {Y : ℕ → Set Sample} {η : Mask} {α β δ : ℝ}

structure Models (v : Site) (W : Finset Site) (x y : Site) (f : Site → Site)
    (F : Point → Point → Prop) : Prop where
  single : Corridor.Unique F
  hit : ∀ V ⊆ ports W x y, ∀ a ∈ V, ∀ b,
    Arrival F (checkpoints v V) (stamp v a) (stamp v b) ↔ Arrival (graph f) V a b

theorem slide_mem : a ∈ slide v D ↔ a-v ∈ D := by
  constructor
  · intro e
    obtain ⟨u,i,rfl⟩ := Finset.mem_image.mp e
    simpa using i
  intro e
  exact Finset.mem_image.mpr ⟨_,e,sub_add_cancel ..⟩

theorem local_ports (D : Finset Site) (v x y : Site) :
    localSet v (ports (slide v D) x y) = ports D (x-v) (y-v) := by
  ext a
  simp only [ports,localSet,mem_ofPred,slide_mem,add_sub_cancel_right,eq_sub_iff_add_eq]

theorem stamp_plane (r : ∀ i, Regular (ω i)) (s : ℝ) (v w : Site) :
    plane s ω (w-v) = plane s (shift (-v) ω) w - v := by
  have h : shift v (shift (-v) ω) = ω := by simpa using Direction.shift_cancel (-v) ω
  have t := translated_plane (s := s) (v := v) (ω := shift (-v) ω) (by rwa [h]) (w-v)
  rwa [h,sub_add_cancel,← eq_sub_iff_add_eq] at t

theorem projects (r : ∀ i, Regular (ω i)) (j : Natural φ σ)
    (o : OpenGuide s D {x-v,y-v} ω φ)
    (t : ∀ z, (plane s ω ∘ σ) (z-v) = f z - v) :
    Models v (slide v D) x y f (journey s D {x-v,y-v} univ φ ω) := by
  refine ⟨step_unique _ _ _ _ _ _,?_⟩
  intro V h a i b
  have p : a-v ∈ localSet v V := by simp [localSet,i]
  have k (w) (u : w ∈ localSet v V) (e : w ∈ D) : w ∈ ({x-v,y-v} : Set Site) := by
    have a : w ∈ localSet v (ports (slide v D) x y) := h u
    rw [local_ports] at a
    exact Or.resolve_left a (not_not.mpr e)
  exact (o.arrival k p (b-v)).symm.trans ((outside_return j r).trans (local_arrival t))

def beforeCut (s : ℝ) (D : Finset Site) (v x y : Site) (ω : Sample) :=
  journey s D {x-v,y-v} univ (Equiv.swap (stamp v x) (stamp v y)) ω

def afterCut (s : ℝ) (D : Finset Site) (v x y : Site) (ω : Sample) :=
  journey s D {x-v,y-v} univ id ω

theorem models_after (r : ∀ i, Regular (ω i)) (s : ℝ) (D : Finset Site) (v x y : Site) :
    Models v (slide v D) x y (plane s (shift (-v) ω)) (afterCut s D v x y ω) :=
  projects r natural_plain (OpenGuide.plain ..) (stamp_plane r s v)

theorem models_before (r : ∀ i, Regular (ω i)) (s : ℝ)
    (hx : x-v ∈ D) (hy : y-v ∈ D) :
    Models v (slide v D) x y (switched (plane s (shift (-v) ω)) x y)
      (beforeCut s D v x y ω) := by
  apply projects r (natural_swap ..) (OpenGuide.flip hx hy s ω)
  intro z
  simp only [switched,comp_apply,Equiv.swap_apply_def,sub_left_inj]
  split_ifs <;> exact stamp_plane r _ _ _

theorem outside_both (r : ∀ i, Regular (ω i)) (hx : x-v ∈ D) (hy : y-v ∈ D)
    (u : ¬Dormant (slide v D) x y (plane s (shift (-v) ω))) :
    Both s ω D (x-v) (y-v) := by
  by_contra e
  rw [Both,not_and_or,not_not,not_not] at e
  apply u
  have w {a b : Site} (t : Arrival (graph (plane s ω)) (ports D (x-v) (y-v)) (a-v) (b-v)) :
      Arrival (graph (plane s (shift (-v) ω))) (ports (slide v D) x y) a b := by
    apply (local_arrival (stamp_plane r s v)).mp
    rw [local_ports]
    exact t
  rcases e with l|l
  · obtain ⟨_,h|h,m⟩ := to_cut r (by simp) hx l
    · exact Dormant.left (w (h ▸ m)) (.inl rfl)
    exact Dormant.left (w (h ▸ m)) (.inr rfl)
  obtain ⟨_,h|h,m⟩ := to_cut r (by simp) hy l
  · exact Dormant.right (w (h ▸ m)) (.inl rfl)
  exact Dormant.right (w (h ▸ m)) (.inr rfl)

theorem Models.lift (h : Models v W x y f F) (t : V ⊆ ports W x y) (u : a ∈ V)
    (w : Arrival (graph f) V a b) :
    ∃ P, Corridor.Trip F (checkpoints v V) (stamp v a) (stamp v b) P :=
  Corridor.Trip.lift ((h.hit _ t _ u b).mpr w)

theorem Models.mem {z' : Site} (h : Models v W x y f F) (t : V ⊆ ports W x y) (u : a ∈ V)
    (e : Corridor.Trip F (checkpoints v V) (stamp v a) (stamp v b) P)
    (w : z' ∈ ports W x y) :
    stamp v z' ∈ P ↔ z' = a ∨ z' ∉ V ∧ Arrival (graph f) (insert z' V) a z' := by
  rw [e.mem h.single,(stamp_injective v).eq_iff,checkpoint_mem,← checkpoint_insert]
  rw [h.hit _ (Set.insert_subset w t) _ (Set.mem_insert_of_mem _ u)]

end Cover
end Bands
end Marks
end Toth
