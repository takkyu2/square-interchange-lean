module

public import Toth.SparseRoad

/-! Simultaneous disjoint passages through prescribed intermediate rooms, with a deterministic list of room labels. -/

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


variable {E : Finset Edge} {α : Type} {u₀ v₀ a b c : Point}
  {i₀ j₀ : α} {t₀ t₁ : List Garden.Link} {p₀ p₁ : Garden.Link}


variable {l l' : List Point} {R : Log}

variable {x₀ y₀ : α → Point} {via : α → Site} {paths : α → List Point} {n : ℕ}


variable [Fintype α] {N₀ : Nodes α U} {P : ℕ}
  {h₀ : Assign s ω (roads L σ N₀) (α × Bool)}


def junctions (f : Nodes α U) (i : α) : Site := f.2.1 i

def bothLegs (L : Lattice k D) (σ : Site → Fin (k+1)) (f : Nodes α U)
    (h : Assign s ω (roads L σ f) (α × Bool)) (i : α) :=
  Layout.segment L σ f h (i,false) ++ Layout.segment L σ f h (i,true)

def stops (f : Nodes α U) (i : α) :=
  (f.1 i).val :: ((course f (i,false)).map Prod.snd ++ (course f (i,true)).map Prod.snd)

structure Endpoints (c : Site → Site) (f : Nodes α U) (x₀ y₀ : α → Point) : Prop where
  first : ∀ i, unit c (x₀ i) = (f.1 i).val
  last : ∀ i, unit c (y₀ i) = (f.2.2 i).val

theorem LinkedArea.lanes (b : LinkedArea U n) (l : U ⊆ L.labels)
    (h : Assign s ω (roads L σ N₀) (α × Bool))
    (t : Cue.Requests s ω (precinct L σ U) C x₀ y₀) (w : Endpoints (owner L σ) N₀ x₀ y₀) :
    Lanes L σ U s ω C x₀ y₀ (junctions N₀) (bothLegs L σ N₀ h) (2*n) := by
  refine ⟨t,?_,?_,?_,?_,?_⟩
  · intro i
    rw [w.first,w.last]
    exact (b.segment l h C (i,false)).append (b.segment l h C (i,true))
  · intro i
    have e := entry_room (t.key i)
    rw [w.first] at e
    have v := (b.segment l h C (i,false)).visit e
    unfold bothLegs
    rw [← List.cons_append,List.map_append]
    exact List.mem_append_left _ v
  · intro i
    simp only [bothLegs,List.length_append,Layout.segment,List.length_map,two_mul]
    exact Nat.add_le_add (b.course_ok ..).length (b.course_ok ..).length
  · intro i
    exact List.nodup_append.mpr ⟨b.once l h _,b.once l h _,
      List.disjoint_iff_ne.mp (b.apart l h (by simp))⟩
  intro i j e
  simp only [bothLegs,List.disjoint_append_left,List.disjoint_append_right]
  exact ⟨⟨b.apart l h (by simp [e]),b.apart l h (by simp [e])⟩,
    ⟨b.apart l h (by simp [e]),b.apart l h (by simp [e])⟩⟩

theorem LinkedArea.names (b : LinkedArea U n) (l : U ⊆ L.labels)
    (h : Assign s ω (roads L σ N₀) (α × Bool)) (j : α × Bool) :
    (Layout.segment L σ N₀ h j).map (unit (owner L σ)) = (course N₀ j).map Prod.snd := by
  rw [Layout.segment,List.map_map]
  exact List.map_congr_left fun _ t =>
    (h.cross _ ∅ (b.used l t) (road_used L σ t)).owners.2

theorem LinkedArea.scheduled (b : LinkedArea U n) (l : U ⊆ L.labels)
    (h : Assign s ω (roads L σ N₀) (α × Bool)) (w : Endpoints (owner L σ) N₀ x₀ y₀) (i : α) :
    (tasks x₀ y₀ (bothLegs L σ N₀ h) i).map (fun z => unit (owner L σ) z.1) = stops N₀ i := by
  rw [show (fun z : Point × Point => unit (owner L σ) z.1) = unit (owner L σ) ∘ Prod.fst
    from rfl,← List.map_map,tasks,orders_left,List.map_cons,w.first,bothLegs,List.map_append,
    b.names l,b.names l,stops]

def schedule (f : Nodes α U) :=
  (Finset.univ : Finset α).toList.flatMap (stops f)

def taskList (x₀ y₀ : α → Point) (paths : α → List Point) :=
  (Finset.univ : Finset α).toList.flatMap (tasks x₀ y₀ paths)

theorem taskList_mem {p : Point × Point} :
    p ∈ taskList x₀ y₀ paths ↔ p ∈ instructions x₀ y₀ paths := by
  simp [taskList,in_instructions]

theorem schedule_length (b : LinkedArea U n) (f : Nodes α U) :
    (schedule f).length ≤ Fintype.card α*(2*n+1) := by
  have e (t : List α) : (t.flatMap (stops f)).length ≤ t.length * (2*n+1) := by
    induction t with
    | nil => simp
    | cons i t ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,add_mul,one_mul]
      simp only [stops,List.length_cons,List.length_append,List.length_map]
      have := (b.course_ok f (i,false)).length
      have := (b.course_ok f (i,true)).length
      omega
  simpa [schedule] using e Finset.univ.toList

theorem LinkedArea.fixed_order (b : LinkedArea U n) (l : U ⊆ L.labels)
    (h : Assign s ω (roads L σ N₀) (α × Bool)) (w : Endpoints (owner L σ) N₀ x₀ y₀) :
    (taskList x₀ y₀ (bothLegs L σ N₀ h)).map (fun z => unit (owner L σ) z.1) =
      schedule N₀ := by
  rw [taskList,schedule,List.map_flatMap]
  exact congrArg (fun k => Finset.univ.toList.flatMap k) (funext (b.scheduled l h w))

theorem compile_paths (b : LinkedArea U n) (l : U ⊆ L.labels)
    (t : Cue.Requests s ω (precinct L σ U) C x₀ y₀) (w : Endpoints (owner L σ) N₀ x₀ y₀)
    (r : ∀ e ∈ roads L σ N₀, Fintype.card α * 2 ≤ tally s ω e) :
    ∃ T : List (Point × Point),
      T.map (fun z => unit (owner L σ) z.1) = schedule N₀ ∧
      Program L σ U s ω C T.toFinset (Fintype.card α * (2*n+1)) ∧
      ∀ R, Realized s D C (owner L σ) R → ExecutesAll T.toFinset R →
        Delivers L σ U C x₀ y₀ (junctions N₀) R := by
  obtain ⟨a⟩ := assign (α := α × Bool) (E := roads L σ N₀) (s := s) (ω := ω)
    (by simpa [Fintype.card_prod] using r)
  have y := b.lanes l a t w
  have d : (taskList x₀ y₀ (bothLegs L σ N₀ a)).toFinset =
      instructions x₀ y₀ (bothLegs L σ N₀ a) := by
    ext p;rw [List.mem_toFinset,taskList_mem]
  refine ⟨_,b.fixed_order l a w,?_⟩
  rw [d]
  exact ⟨y.program,fun _ m u => y.deliver m u⟩

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
