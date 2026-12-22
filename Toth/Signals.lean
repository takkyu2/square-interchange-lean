module

public import Toth.Rails

/-! Local signals and their charges. No count of an exterior wall enters the selection rule. -/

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
namespace Garden

open Budgeting Layout

variable {V I B H G A F Z U : Finset Site} {x y z p q : Site}
  {r w d l k K i n b : ℕ} {ρ : Site → ℕ} {T : Site → Finset Site}

structure Gauge where
  m : ℕ
  w : ℕ
  K : ℕ
  b : ℕ
  h : ℕ
  l : ℕ

structure Regular (g : Gauge) : Prop where
  level : 2 ≤ g.m
  width : 100*g.m^1600+2 ≤ g.w
  volume : 1000000*g.K ≤ g.m^1600
  positive : 0 < g.K
  start : 0 < g.b
  height : 2*g.b ≤ g.h
  order : g.h ≤ g.m
  step : 0 < g.l
  edge : g.l*(160*g.w)*g.b ≤ g.h*g.K

structure Signal where
  count : Site → ℕ
  bad : Site → Prop


variable {g : Gauge} {f a : Signal}

def seeds (g : Gauge) (V : Finset Site) (f : Signal) :=
  V.filter fun x => 2*g.b ≤ f.count x ∨ f.bad x

def extra (g : Gauge) (f : Signal) (x : Site) :=
  (if g.m^59 < f.count x then g.m^20 else 0) +
  (if g.m^2900 < f.count x then g.K else 0) +
  (if f.bad x then g.K else 0)

def danger (g : Gauge) (f : Signal) (x : Site) :=
  (if g.h ≤ f.count x then 1 else 0) + extra g f x

def rateAt (g : Gauge) (f : Signal) (x : Site) :=
  min (f.count x) g.h + g.h * extra g f x

def red (g : Gauge) (V : Finset Site) (f : Signal) :=
  full V g.w g.K (danger g f)

def blind (g : Gauge) (V : Finset Site) (f : Signal) :=
  shadow V (large V g.w) (red g V f) (seeds g V f)

def repair (g : Gauge) (V : Finset Site) (f : Signal) (z : Site) (I B : Finset Site) :=
  Complete V (large V g.w) (red g V f) (rateAt g f) g.b g.l z I B

def region (g : Gauge) (V I B : Finset Site) := body V (large V g.w) I B

theorem Regular.two (p : Regular g) : 2 ≤ g.w := by have := p.width; omega

theorem Regular.W (p : Regular g) : 0 < g.w := lt_of_lt_of_le (by decide) p.two

theorem Regular.height₀ (p : Regular g) : g.b ≤ g.h := by have := p.height; omega

theorem paid (g : Gauge) (f : Signal) (x : Site) :
    g.h * danger g f x ≤ rateAt g f x := by
  rw [danger,rateAt,mul_add]
  split <;> simp_all

theorem Regular.paid_high (p : Regular g) {x : Site} (d : 0 < danger g f x) :
    g.b ≤ rateAt g f x :=
  p.height₀.trans ((Nat.le_mul_of_pos_right _ d).trans (paid ..))

theorem Regular.funds (p : Regular g) (V : Finset Site) (f : Signal) :
    Funded V (large V g.w) (sourceAt V g.w (danger g f)) (red g V f)
      (rateAt g f) g.b (g.h*g.K) :=
  funded p.W (fun _ _ => p.paid_high) fun _ _ => paid ..

theorem danger_bad (q : f.bad x) (g : Gauge) : g.K ≤ danger g f x := by
  rw [danger,extra,ite_eq_left q]
  omega

theorem count_small (p : Regular g) (h : rateAt g f x < g.b) :
    f.count x < g.b ∧ ¬ f.bad x := by
  constructor
  · have a := p.height₀
    unfold rateAt at h
    omega
  exact fun b => h.not_ge (p.paid_high (p.positive.trans_le (danger_bad b g)))

theorem Regular.seed_rate (p : Regular g) (V : Finset Site) (f : Signal) :
    seeds g V f ⊆ inside V (rateAt g f) g.b := by
  intro x a
  obtain ⟨u,v⟩ := Finset.mem_filter.mp a
  refine Finset.mem_filter.mpr ⟨u,le_of_not_gt fun e => ?_⟩
  have q := (count_small p e).1
  have r := (count_small p e).2
  rcases v with v|v
  · omega
  exact r v

theorem repair_at (q : Regular g) (d : Field V) (e : z ∈ blind g V f) :
    ∃ I B, repair g V f z I B :=
  close d (q.funds V f).valid q.step (Finset.filter_subset ..)
    (fun _ t => (Finset.mem_filter.mp (q.seed_rate V f t)).2) e

theorem repair.enough (a : repair g V f z I B) (p : Regular g) (e : z ∈ blind g V f) :
    g.b ≤ mass (rateAt g f) I := by
  refine Complete.enough a (p.funds V f)
    (p.height₀.trans (Nat.le_mul_of_pos_right _ p.positive)) ?_
  exact Finset.union_subset_union (grow_in (p.seed_rate V f) le_rfl) (Finset.Subset.refl _) e

theorem repair.budget (a : repair g V f z I B) (p : Regular g) :
    g.l * mass (rateAt g f) (borderSites V (region g V I B)) ≤ 2 * mass (rateAt g f) I :=
  Complete.afford a p.two (p.funds V f) p.edge

theorem repair.size (a : repair g V f z I B) (p : Regular g) :
    g.b * extent g.w I B ≤ 102401*g.l^2 * mass (rateAt g f) I :=
  Complete.extent_cost a p.step (p.funds V f) p.edge

structure Cleaned (g : Gauge) (V U : Finset Site) (f a : Signal) : Prop where
  small : ∀ x ∈ U, a.count x < 2*g.b
  good : ∀ x ∈ U, ¬ a.bad x
  fixed : ∀ x ∈ V, x ∉ U → a.count x = f.count x ∧ (a.bad x ↔ f.bad x)

set_option exponentiation.threshold 3000 in
theorem no_danger (p : Regular g) (r : f.count x < 2*g.b) (q : ¬f.bad x) :
    danger g f x = 0 := by
  have l := r.trans_le p.height
  have d := l.trans_le p.order
  have j : f.count x ≤ g.m^59 := d.le.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  have y : f.count x ≤ g.m^2900 := d.le.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  simp [danger,extra,q,not_le.mpr l,not_lt.mpr j,not_lt.mpr y]

theorem repair.weak (r : repair g V f z I B) (p : Regular g) (v : x ∈ V)
    (e : x ∉ I) (d : y ∈ region g V I B) (u : rad x y ≤ 8) :
    f.count x < g.b ∧ ¬ f.bad x :=
  count_small p (Complete.shelter r v e d u)

theorem repair.rest (r : repair g V f z I B) (p : Regular g)
    (j : Cleaned g V (region g V I B) f a) :
    blind g V a = blind g V f \ region g V I B := by
  have d (x) (u : x ∈ V) (v : x ∈ region g V I B) (e : x ∉ I) :=
    r.weak p u e v (by simp [rad])
  have h : seeds g V a = seeds g V f \ I := by
    ext x
    simp only [seeds,Finset.mem_filter,Finset.mem_sdiff]
    by_cases w : x ∈ V
    · by_cases k : x ∈ region g V I B
      · simp only [not_le.mpr (j.small x k),j.good x k,false_or,and_false,false_iff,
          not_and_or,not_not]
        by_cases e : x ∈ I
        · exact .inr e
        have q := d _ w k e
        simp [q.2,not_le.mpr (show f.count x < 2*g.b by omega)]
      have b := j.fixed x w k
      have e : x ∉ I := fun y => k (Complete.core r y)
      simp [b,e]
    simp [w]
  have m : red g V a = red g V f \ B := by
    refine update_full p.W p.positive (fun _ _ => p.paid_high) r ?_
    intro x u
    by_cases k : x ∈ region g V I B
    · rw [no_danger p (j.small _ k) (j.good _ k)]
      split
      · rfl
      next e => exact (no_danger p (by have := (d _ u k e).1;omega) (d _ u k e).2).symm
    have e : x ∉ I := fun y => k (Complete.core r y)
    have b := j.fixed x u k
    simp [danger,extra,b,e]
  rw [blind,h,m]
  exact Complete.rest r (p.seed_rate V f)

end Garden
end Renewal
end Account
end Room
end Trace
end Toth
