module

public import Toth.UniformFees

/-! Lift first hits of the translated site process to boundary steps. -/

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

def OpenGuide (s : ℝ) (D : Finset Site) (A : Set Site) (ω : Sample) (φ : Point → Point) :=
  (∀ z, Dial.free D A z → φ z = z) ∧ (∀ z : Point, z.1 ∉ D → φ z = z) ∧
    ∀ z, Room.port s ω D A z → Room.port s ω D A (φ z)

theorem OpenGuide.plain (s : ℝ) (D : Finset Site) (A : Set Site) (ω : Sample) :
    OpenGuide s D A ω id := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ u => u⟩

theorem OpenGuide.flip (hx : x ∈ D) (hy : y ∈ D) (s : ℝ) (ω : Sample) :
    OpenGuide s D {x,y} ω (Equiv.swap (base x) (base y)) := by
  have a : Room.port s ω D {x,y} (base x) := .inl ⟨hx,by simp [base],rfl,rfl⟩
  have b : Room.port s ω D {x,y} (base y) := .inl ⟨hy,by simp [base],rfl,rfl⟩
  refine ⟨?_,fun _ => swap_out a b,fun _ h => h.swap_mem a b⟩
  intro z h
  exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl;exact h.2 ⟨rfl,rfl⟩ (by simp [base]))
    (by rintro rfl;exact h.2 ⟨rfl,rfl⟩ (by simp [base]))

theorem OpenGuide.edge (o : OpenGuide s D A ω φ) (h : p ∈ border s ω D A) :
    Exit s ω D A φ p q ↔ journey s D A univ φ ω p q := by
  rcases h with ⟨d,u⟩|k
  · rw [journey,ite_eq_right d]
    constructor
    · intro v
      have j : Hop s ω p q := by
        cases v with
        | last t _ => simpa [guide,o.2.1 p d] using t
        | head t b _ =>
          have a := Exit.outside (D := D) (C := A) (τ := φ) (p := p) t (by rwa [o.2.1 p d])
          exact (b a.mem).elim
      exact ⟨trivial,trivial,u,j⟩
    intro t
    exact Exit.outside (by rw [o.2.1 p d];exact t.2.2.2) (by rwa [o.2.1 p d])
  rw [journey,ite_eq_left (show p.1 ∈ D from k.inside)]
  have u := o.2.2 p k
  refine ⟨fun v => ⟨u,(Exit.determined v u o.1).symm⟩,?_⟩
  rintro ⟨_,rfl⟩
  exact u.destination.2.exit u.inside u.stop o.1 rfl

theorem OpenGuide.arrival (o : OpenGuide s D A ω φ) (k : ∀ a ∈ V, a ∈ D → a ∈ A)
    (u : a ∈ V) (b : Site) :
    Arrival (guide s ω φ) (slot V) (base a) (base b) ↔
      Arrival (journey s D A univ φ ω) (slot V) (base a) (base b) := by
  have w : slot V ⊆ border s ω D A := by
    intro z hz
    by_cases t : z.1 ∈ D
    · exact .inr (.inl ⟨t,k _ hz.2 t,hz.1⟩)
    refine .inl ⟨t,?_⟩
    rw [eq_base hz.1]
    simp [Valid,base]
  have c := w (show base a ∈ slot V from ⟨⟨rfl,rfl⟩,u⟩)
  rw [refine_iff w]
  exact ⟨fun r => r.transport (fun _ j _ m => ⟨(o.edge j).mp m,m.mem⟩) c,
    fun r => r.transport (fun _ j _ m => ⟨(o.edge j).mpr m,((o.edge j).mpr m).mem⟩) c⟩

def localSet (v : Site) (V : Set Site) := {z | z+v ∈ V}

def stamp (v a : Site) := base (a-v)

def checkpoints (v : Site) (V : Set Site) := slot (localSet v V)

theorem stamp_injective (v : Site) : Injective (stamp v) :=
  fun _ _ h => sub_left_inj.mp (show _ - v = _ - v from congrArg Prod.fst h)

theorem checkpoint_mem : stamp v a ∈ checkpoints v V ↔ a ∈ V := by
  simp [stamp,checkpoints,slot,localSet,timeZero,base]

theorem checkpoint_insert (v a : Site) (V : Set Site) :
    checkpoints v (insert a V) = insert (stamp v a) (checkpoints v V) := by
  ext z
  by_cases h : timeZero z
  · rw [eq_base h]
    simp [stamp,checkpoints,slot,localSet,timeZero,base,eq_sub_iff_add_eq]
  exact iff_of_false (fun e => h e.1) fun e =>
    (Set.mem_insert_iff.mp e).elim (by rintro rfl;exact h ⟨rfl,rfl⟩) (fun m => h m.1)

theorem local_arrival (e : ∀ z, g (z-v) = f z - v) :
    Arrival (graph g) (localSet v V) (a-v) (b-v) ↔ Arrival (graph f) V a b := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · have z (x) : f (x+v) = g x + v := by simpa using (congrArg (· + v) (e (x+v))).symm
    have k := h.map_on (f := fun z => z+v) (T := V) (J := graph f) (V := univ)
      (fun _ => Iff.rfl) (fun x _ y t => ⟨(z x).trans (congrArg (· + v) t),trivial⟩) trivial
    simpa using k
  exact h.map_on (f := fun z => z-v) (V := univ)
    (fun x => by simp [localSet]) (fun x _ y t => ⟨(e x).trans (congrArg (· - v) t),trivial⟩) trivial

end Cover
end Bands
end Marks
end Toth
