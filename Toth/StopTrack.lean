module

public import Toth.Stations

/-! Stop a trajectory at a physical cut and record its time-zero visits without conditioning its clocks. -/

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

namespace Sprint

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {U W C H : Set Site}
    {c : Site → I} {p q z u : Point} {x y a b : Site} {l m n j k i r h : ℕ}
    {P Q F G : Route} {d : Dir} {v : Choice}


open Course.Bars.Post Marks Marks.Arms Divider
variable {w : Site × Dir} {σ : Site → Site} {τ : Point → Point} {α t Z : ℝ}


open Pace
variable {L : List Point}

theorem extend_trail (t : Trail s ω U C p q L) (e : free U C q) (g : Hop s ω q z) :
    Trail s ω U C p z (L++[q]) := by
  induction t with
  | last a h => exact .head a h e (.last e.1 g)
  | head a h j _ ih => exact .head a h j (ih e g)

theorem stop_track (t : Track s ω U p q n) (a : p.1 ∈ U)
    (b : p.1 ∈ W) (k : p ≠ q ∨ 0 < n) (j : ¬free W C q) :
    ∃ z L, Trail s ω (U ∩ W) C p z L ∧ z.1 ∈ U ∧ ¬free W C z ∧
      laps L + charge z ≤ n + charge p := by
  suffices r : (p = q ∧ n = 0) ∨
      ∃ z L, Trail s ω (U ∩ W) C p z L ∧ z.1 ∈ U ∧ (z = q ∨ ¬free W C z) ∧
        laps L + charge z ≤ n + charge p by
    rcases r with ⟨e,o⟩|⟨z,L,u,f,y,m⟩
    · rcases k with k|k
      · contradiction
      omega
    exact ⟨z,L,u,f,y.elim (fun g => g ▸ j) id,m⟩
  clear k j
  induction t with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | @snoc u q n t h v ih =>
    right
    rcases ih with ⟨rfl,rfl⟩|⟨z,L,r,y,l,f⟩
    · exact ⟨_,_,.last ⟨a,b⟩ h,v,Or.inl rfl,by simp [laps,add_comm]⟩
    by_cases e : free W C z
    · obtain rfl := l.resolve_right (not_not.mpr e)
      exact ⟨_,_,extend_trail r ⟨⟨y,e.1⟩,e.2⟩ h,v,Or.inl rfl,
        by simp only [laps,List.map_append,List.sum_append,List.map_singleton,
          List.sum_singleton] at f ⊢;omega⟩
    exact ⟨_,_,r,y,Or.inr e,by omega⟩

theorem arm_trail (f : ∀ i, Regular (ω i)) (t : Track s ω U (base x) (base y) (j+1))
    (a : x ∈ U) (g : Long (plane s ω) x (j+1)) :
    ∃ L, Trail s ω U {x,y} (base x) (base y) L ∧ laps L ≤ j+1 := by
  have e : ¬free U {x,y} (base y) := fun z => z.2 ⟨rfl,rfl⟩ (Or.inr rfl)
  obtain ⟨z,L,h,v,k,b⟩ := stop_track t a a (Or.inr (Nat.succ_pos j)) e
  rw [inter_self] at h
  have z₀ : timeZero z ∧ z.1 ∈ ({x,y} : Set Site) := by
    by_contra! w
    exact k ⟨v,w⟩
  have z₁ := eq_base z₀.1
  rcases z₀.2 with r|r
  · obtain rfl : z = base x := z₁.trans (congrArg base r)
    obtain ⟨k,m,u⟩ := h.track a
    rw [charge_base] at b u
    obtain ⟨l,rfl⟩ := h.start
    rw [laps,List.map_cons,List.sum_cons,charge_base] at u b
    have i : 0 < k := by omega
    exact (g (k-1) (by omega) (by rw [Nat.sub_add_cancel i];exact m.position f)).elim
  obtain rfl : z = base y := z₁.trans (congrArg base r)
  rw [charge_base,charge_base] at b
  exact ⟨L,h,by omega⟩

def sites (L : List Point) (q : Point) := insert q.1 {x | ∃ p ∈ L, (p : Point).1 = x}

theorem traverse (t : Trail s ω U C p q L) : Walk (sites L q) p.1 q.1 := by
  have o {z y : Point} (e : Hop s ω z y) : span z.1 y.1 ≤ 1 :=
    (Reverse.pair e).1 ▸ mirror_step e.valid
  induction t with
  | last a h =>
    exact .more (.stay (Or.inr ⟨_,List.mem_singleton_self _,rfl⟩)) (o h) (Or.inl rfl)
  | @head p q z l a h _ _ ih =>
    have j : Walk (sites _ _) _ _ := ih
    have k := j.mono (V := sites (p::l) z) (by
      rintro _ (rfl|⟨x,m,rfl⟩)
      · exact Or.inl rfl
      exact Or.inr ⟨_,.tail _ m,rfl⟩)
    exact (Walk.more (.stay (Or.inr ⟨_,.head _,rfl⟩)) (o h) k.left).join k

def forbidden (L : List Point) :=
  ((L.filter (fun x => decide (timeZero x))).map Prod.fst).toFinset

theorem forbidden_size (L : List Point) : (forbidden L).card ≤ laps L := by
  rw [laps_eq]
  exact (List.toFinset_card_le _).trans (List.length_map ..).le

theorem clear_cuts (t : Trail s ω U ∅ p q L)
    (a : x ∉ forbidden L) (b : y ∉ forbidden L) :
    Trail s ω U {x,y} p q L := by
  have f (z : Point) (e : z ∈ L) (u : timeZero z) : z.1 ∉ ({x,y} : Set Site) := by
    have v : z.1 ∈ forbidden L :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨e,decide_eq_true u⟩,rfl⟩)
    rintro (g|g)
    · exact a (g ▸ v)
    exact b (g ▸ v)
  clear a b
  induction t with
  | last a h => exact .last a h
  | head a h z t ih =>
    exact .head a h ⟨z.1,f _ (.tail _ t.first)⟩ (ih fun _ j => f _ (.tail _ j))

end Sprint
end Tube
end Account
end Room
end Trace
end Toth
