module

public import Toth.LocalSlots

/-! The conflicts for a wall clock belong to the walls of rooms at that edge. -/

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

open Real Filter

variable {s : ℝ} {D A B : Finset Site} {ω ζ ξ η : Sample} {X : Finset Edge}
  {C : Set Site} {H W : Group} {p v : Score} {k : ℝ≥0∞} {d b : ℕ}

open Toth.Change
variable {c e : Layer} {F V : Finset Edge} {u t : Tick}
  {T : Finset U} {n N : ℕ} {a r : ℝ}


namespace Staging

open Budgeting

variable {m : ℕ} {x y : Edge} {J : Tick → Set U}

def abutting (W : Group) (x : Edge) := W.filter fun A => x ∈ walls A
def related (W : Group) (x : Edge) := barriers (abutting W x)

theorem related_mem : y ∈ related W x ↔ ∃ A ∈ W, x ∈ walls A ∧ y ∈ walls A := by
  simp [related,abutting,barriers,and_assoc]

theorem abutting_card (z : Separate W) (d : ∀ A ∈ W, (walls A).card+1 ≤ m)
    (x : Edge) : (abutting W x).card ≤ m := by
  by_cases p : (abutting W x).Nonempty
  · obtain ⟨A,b⟩ := p
    obtain ⟨a,c⟩ := Finset.mem_filter.mp b
    refine le_trans (Finset.card_le_card ?_) (overlap z d A a)
    intro B u
    obtain ⟨w,v⟩ := Finset.mem_filter.mp u
    simp only [Finset.mem_filter]
    exact ⟨w,.inr (Finset.not_disjoint_iff.mpr ⟨_,c,v⟩)⟩
  simp [Finset.not_nonempty_iff_eq_empty.mp p]

theorem related_card (z : Separate W) (d : ∀ A ∈ W, (walls A).card+1 ≤ m)
    (x : Edge) : (related W x).card ≤ m*m := by
  refine Finset.card_biUnion_le.trans <| le_trans ?_
    (Nat.mul_le_mul_right m (abutting_card z d x))
  rw [← smul_eq_mul (abutting W x).card,← Finset.sum_const]
  exact Finset.sum_le_sum fun A l => (Nat.le_succ _).trans (d _ (Finset.mem_filter.mp l).1)

def rivals (W : Group) (n : ℕ) (x : Tick) := roster (related W x.1) n
def avoid (c : Layer) (W : Group) (F : Finset Edge) (x : Tick) :=
  names c (related W x.1 \ F)

theorem rivals_mem : u ∈ rivals W n t ↔
    (∃ A ∈ W, t.1 ∈ walls A ∧ u.1 ∈ walls A) ∧ u.2 < n := by
  rw [rivals,roster,Finset.mem_product,related_mem,Finset.mem_range]

theorem room_windows (s₀ : Base s m d) (z : Separate W)
    (d₀ : ∀ A ∈ W, (walls A).card+1 ≤ m)
    (b : ∀ A ∈ W, Capped (walls A \ F) m c) (l : n ≤ m) :
    ∃ J, Windows (roster F n) (rivals W n) (avoid c W F) (gridStep m) J := by
  refine windows _ _ s₀.step_pos ?_ (N := m^4) ?_ ?_
  · intro t i u _ h
    obtain ⟨⟨A,a,r,q⟩,_⟩ := rivals_mem.mp h
    exact rivals_mem.mpr ⟨⟨_,a,q,r⟩,Finset.mem_range.mp (Finset.mem_product.mp i).2⟩
  · intro t _
    have q := related_card z d₀ t.1
    have y : Capped (related W t.1 \ F) m c := by
      intro e i
      obtain ⟨u,v⟩ := Finset.mem_sdiff.mp i
      obtain ⟨A,a,_,r⟩ := related_mem.mp u
      exact b _ a _ (Finset.mem_sdiff.mpr ⟨r,v⟩)
    have i : (avoid c W F t).card ≤ m*m*m :=
      Finset.card_image_le.trans ((capped_ticks y).trans <|
        Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.sdiff_subset).trans q))
    have j : (rivals W n t).card ≤ m*m*m := by
      rw [rivals,roster,Finset.card_product,Finset.card_range]
      exact Nat.mul_le_mul q l
    have w : 2 < m := by exact_mod_cast (show (2:ℝ) < m by linarith [s₀.low])
    refine lt_of_le_of_lt (Nat.add_le_add i j) ?_
    rw [← mul_two,show m^4=m*m*m*m by ring]
    exact Nat.mul_lt_mul_of_pos_left w (by positivity)
  have f := (s₀.ref (i := 1) (j := 2) (by decide) (by decide)).grid
  rwa [pow_one,show m^2*m*m=m^4 by ring] at f

variable {M : Edge → ℕ}

def fits (M : Edge → ℕ) (J : Tick → Set U) (F : Finset Edge) (e : Layer) :=
  ∀ x ∈ F, (e x).1 = M x ∧ ∀ j < M x, (e x).2 j ∈ J (x,j)

theorem fits.tick (h : fits M J F e) (j : ∀ x ∈ F, M x ≤ n) (i : t ∈ ticks F e) :
    t ∈ roster F n ∧ Slots.time e t ∈ J t := by
  obtain ⟨v,w⟩ := mem_ticks.mp i
  have b := h _ v
  rw [b.1] at w
  exact ⟨Finset.mem_product.mpr ⟨v,Finset.mem_range.mpr (w.trans_le (j _ v))⟩,b.2 _ w⟩

theorem fits.gaps (a₀ : A ∈ W) (h : fits M J F e) (j : ∀ x ∈ F, M x ≤ n)
    (l : Windows (roster F n) (rivals W n) (avoid c W F) a J)
    {y₀ : ℝ} (b₀ : y₀ ≤ a) (r : ∀ x ∉ F, c x = e x) (p : Gapped (walls A \ F) y₀ c) :
    Gapped (walls A) y₀ e := by
  have g := gapped_fixed p (fun _ u => r _ (Finset.mem_sdiff.mp u).2)
  have k (t) (b : t ∈ ticks (walls A) e) (w : t.1 ∈ F) :=
    h.tick j (mem_ticks.mpr ⟨w,(mem_ticks.mp b).2⟩)
  have o (t) (b : t ∈ ticks (walls A) e) (w : t.1 ∉ F) :
      t ∈ ticks (walls A \ F) e :=
    mem_ticks.mpr ⟨Finset.mem_sdiff.mpr ⟨(mem_ticks.mp b).1,w⟩,(mem_ticks.mp b).2⟩
  have t₀ (t) (b : t ∈ ticks (walls A) e) (w : t.1 ∈ F) (u) (y : u ∈ ticks (walls A) e)
      (z : u.1 ∉ F) : a ≤ |(Slots.time e t:ℝ)-Slots.time e u| := by
    obtain ⟨v,x⟩ := k _ b w
    apply l.gap _ v _ x
    have q := (mem_ticks.mp y).2
    rw [Slots.time,← r _ z]
    rw [← r _ z] at q
    exact Finset.mem_image_of_mem (Slots.time c) ((mem_ticks (t := u)).mpr
      ⟨Finset.mem_sdiff.mpr ⟨related_mem.mpr ⟨A,a₀,(mem_ticks.mp b).1,(mem_ticks.mp y).1⟩,z⟩,q⟩)
  constructor
  · intro t b
    by_cases u : t.1 ∈ F
    · have v := l.ends _ (k _ b u).1 _ (k _ b u).2
      exact ⟨b₀.trans v.1,by linarith [v.2]⟩
    exact g.1 _ (o _ b u)
  intro t b u y ne
  by_cases w : t.1 ∈ F
  · by_cases z : u.1 ∈ F
    · have i := k _ b w
      have j := k _ y z
      exact b₀.trans (l.apart _ i.1 _ j.1 (rivals_mem.mpr ⟨⟨A,a₀,(mem_ticks.mp b).1,(mem_ticks.mp y).1⟩,
        Finset.mem_range.mp (Finset.mem_product.mp j.1).2⟩) ne _ i.2 _ j.2)
    exact b₀.trans (t₀ _ b w _ y z)
  by_cases z : u.1 ∈ F
  · rw [abs_sub_comm];exact b₀.trans (t₀ _ y z _ b w)
  exact g.2 _ (o _ b w) _ (o _ y z) ne

end Staging

end Renewal
end Account
end Room
end Trace
end Toth
