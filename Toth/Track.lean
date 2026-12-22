module

public import Toth.StripShift

/-! Counting the time-zero sections traversed by a portion of the periodic wiring. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Trace

/-- The initial point is excluded, the final one is included. -/
def charge (p : Point) : ℕ := if timeZero p then 1 else 0

@[simp] theorem charge_base (x : Site) : charge (base x) = 1 :=
  ite_eq_left (show timeZero (base x) from ⟨rfl,rfl⟩)

theorem eq_base {p : Point} (h : timeZero p) : p = base p.1 := by
  exact Prod.ext rfl (Prod.ext h.1 h.2)

inductive Track (s : ℝ) (ω : Sample) (U : Set Site) : Point → Point → ℕ → Prop
  | nil {a} : Track s ω U a a 0
  | snoc {a b c n} : Track s ω U a b n → Hop s ω b c → c.1 ∈ U →
      Track s ω U a c (n + charge c)

variable {s : ℝ} {ω : Sample} {p q r : Point} {n m : ℕ} {U V : Set Site}

theorem Track.weaken (h : Track s ω U p q n) (e : U ⊆ V) : Track s ω V p q n := by
  induction h with
  | nil => exact .nil
  | snoc _ f g ih => exact .snoc ih f (e g)

theorem Track.end_mem (h : Track s ω U p q n) (e : p.1 ∈ U) : q.1 ∈ U := by
  cases h with
  | nil => exact e
  | snoc _ _ g => exact g

theorem Track.concat (h : Track s ω U p q n) (g : Track s ω U q r m) :
    Track s ω U p r (n+m) := by
  induction g with
  | nil => exact h
  | snoc _ e f ih => rw [← Nat.add_assoc]; exact .snoc ih e f

theorem Track.path (h : Track s ω U p q n) : Path s ω p q := by
  induction h with
  | nil => exact .refl
  | snoc _ e _ ih => exact .tail ih e

theorem Track.visit {i : ℕ} (h : Track s ω U p q n) (hi : i < n) :
    ∃ x : Site, Track s ω U p (base x) (i+1) ∧ Track s ω U (base x) q (n-(i+1)) ∧ x ∈ U := by
  induction h with
  | nil => omega
  | @snoc b c m h e f ih =>
    by_cases ht : i < m
    · obtain ⟨x,hx,hr,hm⟩ := ih ht
      refine ⟨x,hx,?_,hm⟩
      rw [show m + charge c - (i+1) = m - (i+1) + charge c by omega]
      exact .snoc hr e f
    unfold charge at hi
    split at hi
    · rename_i hz
      have eq := eq_base hz
      obtain rfl : i = m := by omega
      have en : charge c = 1 := ite_eq_left hz
      refine ⟨c.1,?_,?_,f⟩
      · rw [← eq,← en]; exact .snoc h e f
      rw [← eq, en,Nat.sub_self]
      exact .nil
    omega

theorem Leg.track (h : Leg s ω p q) : Track s ω univ p q (charge q) := by
  induction h with
  | last e => rw [← Nat.zero_add (charge _)]; exact .snoc .nil e (mem_univ _)
  | @head a b c e hn _ ih =>
    have t : Track s ω univ a b (0 + charge b) := .snoc .nil e (mem_univ _)
    simpa [charge,hn] using t.concat ih

theorem full_track (h : ∀ i, Regular (ω i)) (s : ℝ) (x : Site) (k : ℕ) :
    Track s ω univ (base x) (base ((plane s ω)^[k] x)) k := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simpa only [charge_base] using ih.concat (period_leg h _ _).track

theorem Track.next_base (h : Track s ω U p q n) {x : Site} (he : p = base x)
    (hw : ∀ i, Regular (ω i)) :
    Leg s ω q (base ((plane s ω)^[n+1] x)) ∧
      (timeZero q → q = base ((plane s ω)^[n] x)) := by
  induction h with
  | nil => subst p; exact ⟨period_leg hw _ _,fun _ => rfl⟩
  | @snoc b c m _ e _ ih =>
    cases ih.1 with
    | last f =>
      obtain rfl := e.unique f
      rw [charge_base,Function.iterate_succ_apply' _ (m+1)]
      exact ⟨period_leg hw _ _,fun _ => rfl⟩
    | head f hn hl =>
      obtain rfl := e.unique f
      rw [charge,ite_eq_right hn,Nat.add_zero]
      exact ⟨hl,fun h => (hn h).elim⟩

theorem Track.position {x y : Site} (h : Track s ω U (base x) (base y) n)
    (hw : ∀ i, Regular (ω i)) : (plane s ω)^[n] x = y :=
  congrArg Prod.fst ((h.next_base rfl hw).2 ⟨rfl,rfl⟩).symm

theorem Track.unique_source {x y : Site} (h : Track s ω U (base x) q n)
    (g : Track s ω V (base y) q n) (hw : ∀ i, Regular (ω i)) : x = y :=
  (stable_plane (s := s) hw).1.1.iterate (n+1)
    ((h.next_base rfl hw).1.unique (g.next_base rfl hw).1)

def meter (s : ℝ) (ω : Sample) (U : Set Site) (a b : Point × ℕ) : Prop :=
  Hop s ω a.1 b.1 ∧ b.1.1 ∈ U ∧ b.2 = a.2 + charge b.1

theorem meter_iff : Relation.ReflTransGen (meter s ω U) (p,0) (q,n) ↔ Track s ω U p q n := by
  constructor
  · suffices ∀ a, Relation.ReflTransGen (meter s ω U) (p,0) a → Track s ω U p a.1 a.2 from
      this (q,n)
    intro a h
    induction h with
    | refl => exact .nil
    | tail _ he ih => rw [he.2.2]; exact .snoc ih he.1 he.2.1
  intro h
  induction h with
  | nil => exact .refl
  | snoc _ he hm ih => exact .tail ih ⟨he,hm,rfl⟩

theorem measurable_track (s : ℝ) (U : Set Site) (p q : Point) (n : ℕ) :
    Measurable fun ω => Track s ω U p q n := by
  simp_rw [← meter_iff]
  exact measurable_path (R := fun ω => meter s ω U) (fun a b =>
    (measurable_hop ..).and measurable_const) _ _

theorem offset_charge (v : Site) (p : Point) : charge (offset v p) = charge p := by
  rcases p with ⟨x,i,_|t⟩ <;> simp [charge,timeZero,offset]

theorem offset_track (s : ℝ) (v : Site) (ω : Sample) (h : ∀ x, x ∈ U ↔ x+v ∈ V)
    (p q : Point) (n : ℕ) : Track s (shift v ω) U p q n ↔
      Track s ω V (offset v p) (offset v q) n := by
  rw [← meter_iff,← meter_iff]
  refine equiv_path ((offset v).prodCongr (Equiv.refl ℕ)) (R := meter s (shift v ω) U)
    (T := meter s ω V) (fun a b => ?_) (p,0) (q,n)
  change meter s (shift v ω) U a b ↔
    meter s ω V (offset v a.1,a.2) (offset v b.1,b.2)
  simp only [meter,offset_hop,offset_charge]
  exact and_congr Iff.rfl (and_congr (h _) Iff.rfl)

end Trace
end Toth
