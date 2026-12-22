module

public import Toth.Spare

/-! Both types of exchange send the separating entrance to the second time-zero cut. -/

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

namespace Divider

open Course Course.Bars

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {a b x y z : Site} {i j k h : ℕ} {f : ℕ → Site}

open Ear Seal

variable {V : Finset Point → I → Bool} {G : Set Sample} {J : Finset Edge}
  {F R' : Route} {M : ℝ}

def aims (D : Finset Site) (q p : Point) (E : Finset Point) (g : Point → Point ⊕ Point) :=
  p ∈ E ∧ outer D p ∧ Returns g (.inl p) q

theorem aim_arrival (a : Starts s ω D C c p P) (h : P.terminal = q) :
    ω ∈ outcome s D C c (aims D q p) := by
  refine ⟨source_mem.mpr (a.1.feed_in c),external a.1,P,?_,a.2.2,h⟩
  rw [read_map]
  exact a.2.1

theorem arrival_target (a : ω ∈ outcome s D C c (aims D q p)) :
    Room.port s ω D C p ∧ dest s ω D C p = q := by
  obtain ⟨u,j,Q,e,k,v⟩ := a
  rw [read_map] at e
  have h : Starts s ω D C c p Q := ⟨outside_port j u,e,k⟩
  exact ⟨h.1,h.end_eq.symm.trans v⟩

theorem aim_bound (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I) (q : Point) :
    ∑' p, law s (outcome s D C c (aims D q p)) ≤ 1 := by
  let E := fun p => outcome s D C c (aims D q p)
  have v : Pairwise (Function.onFun Disjoint E) := by
    intro i j n
    refine Set.disjoint_left.mpr fun _ h k => n ?_
    obtain ⟨a,b⟩ := arrival_target h
    obtain ⟨e,f⟩ := arrival_target k
    exact dest_inj _ _ _ _ a e (b.trans f.symm)
  rw [← measure_iUnion v (fun _ => outcome_meas)]
  exact prob_le_one

def Stuck (s : ℝ) (D : Finset Site) (W : Set Site) (x y : Site)
    (c : Site → I) (V : Finset Point → I → Bool) (G : Set Sample) (q : Point) :=
  {ω ∈ G |
    let v := V (keys (data s D {x,y} c ω))
    let k := lit (unit c) v
    ¬timeZero q ∧ ∃ (P Q : Route) (l : List Point),
      Starts s ω D {x,y} c (base x) P ∧ Starts s ω D {x,y} c q Q ∧
      P.terminal = base y ∧ Q.terminal.1 ∉ D ∧
      Thin (unit c) v P.letters l ∧
      ¬ Contact (unit c) (P.letters.filter k) (Q.letters.filter k) ∧
      ∃ i ∈ l.map (unit c), v i = false ∧ i ∈ Q.letters.map (unit c) ∧
        ∃ z ∈ region D c i, z ∈ W}

def instances (s : ℝ) (D : Finset Site) (U W : Set Site) (x y : Site)
    (G : Set Sample) (q : Point) := {ω ∈ linked s U x y ∩ G | q ∈ spare s W D x y ω}

theorem outside_stuck (a : x ∈ U) (k : U ⊆ D) (e : Covers D c U W)
    (net : Network (region D c)) (b : ω ∈ instances s D U W x y G q)
    (h : ω ∉ Stuck s D W x y c V G q) :
    ω ∈ G ∧ Action s D {x,y} c (maskOf c V) (base x) q
      (outcome s D {x,y} c (aims D (base y) q)) (data s D {x,y} c ω) := by
  obtain ⟨⟨u,z⟩,t⟩ := b
  obtain ⟨P,g,r,o⟩ := confined a k e u
  obtain ⟨i,Q,b,f,j⟩ := spare_route t c
  let v := V (keys (data s D {x,y} c ω))
  have m : Contact (unit c) (P.letters.filter (lit (unit c) v)) (Q.letters.filter (lit (unit c) v)) := by
    by_contra l
    obtain ⟨w,d⟩ := thin (unit c) v P.letters
    obtain ⟨u,y,q,s₁⟩ := must_meet g r o net d j
    exact h ⟨z,i,_,_,_,g,b,r,f,d,l,u,y,Bool.eq_false_iff.mpr
      (fun t => l (d.compare.mpr ⟨u,y,t,q⟩)),q,s₁⟩
  obtain ⟨F,L,d⟩ := exchange_iff.mpr m
  refine ⟨z,deliver g b (fun t => i (t ▸ (show timeZero (base x) from ⟨rfl,rfl⟩))) d ?_⟩
  intro ξ _ r₁ _
  exact aim_arrival r₁ (d.exits.2.trans r)

structure Paid (s : ℝ) (D : Finset Site) (U W : Set Site) (x y : Site) (M δ : ℝ) where
  c : Site → ℕ
  V : Finset Point → ℕ → Bool
  J : Finset Edge
  G : Set Sample
  thick : Covers D c U W
  net : Network (region D c)
  open_swap : OpenPrice s D {x,y} c J (maskOf c V) G (ENNReal.ofReal M)
  rare : (law s).real Gᶜ ≤ δ
  stuck : ∀ q, Repairs s D {x,y} c (base x) q (aims D (base y) q) (ENNReal.ofReal M)
    (Stuck s D W x y c V G q)

variable {δ : ℝ}

theorem Paid.total (b : Paid s D U W x y M δ) (a : x ∈ U) (k : U ⊆ D) :
    (∑' q, law s (instances s D U W x y b.G q)) ≤ ENNReal.ofReal M + ENNReal.ofReal M := by
  let R (q) := outcome s D {x,y} b.c (aims D (base y) q)
  let B (q) := Stuck s D W x y b.c b.V b.G q
  let K := ENNReal.ofReal M
  have w (q) : law s (instances s D U W x y b.G q) ≤ (K+K)*law s (R q) := by
    let T := instances s D U W x y b.G q
    rw [add_mul]
    apply (measure_mono (show T ⊆ B q ∪ (T \ B q) from fun _ h => by tauto)).trans
    refine (measure_union_le ..).trans (add_le_add (b.stuck q).pay ?_)
    exact b.open_swap.bound (fun _ t => outside_stuck a k b.thick b.net t.1 t.2)
  apply (tsum_le_tsum w).trans
  rw [ENNReal.tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (aim_bound ..) bot_le).trans (mul_one _).le

end Divider
end Tube
end Account
end Room
end Trace
end Toth
