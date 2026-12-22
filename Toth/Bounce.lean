module

public import Toth.AnnularPrices

/-! An ordered visit to three half-planes forces a short excursion that cannot reach the far line. -/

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

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

variable {U W : Set Site} {a b r : Point} {l l₁ l₂ : List Point}
  {m i j : ℕ} {z : Site} {u v : List Site}

open Relation

theorem neither (t : Segment s ω U p q) (w : Segment s ω W p r)
    (a : q.1 ∉ W) (b : r.1 ∉ U) : False := by
  obtain ⟨f,t⟩ := t
  induction t using ReflTransGen.head_induction_on with
  | refl => exact a w.1
  | head e _ ih =>
    rcases w.2.cases_head with k|⟨_,u,v⟩
    · exact b (k ▸ f)
    obtain rfl := e.1.unique u.1
    exact ih ⟨u.2,v⟩ e.2

theorem split_journey (t : Journey s ω U C p q (l₁++l₂)) :
    ∃ r, Journey s ω U C p r l₁ ∧ Journey s ω U C r q l₂ := by
  induction l₁ generalizing p with
  | nil => exact ⟨_,.nil,t⟩
  | cons x l ih =>
    cases t with
    | cons f g h =>
      obtain ⟨r,u,v⟩ := ih h
      exact ⟨r,.cons f g u,v⟩

theorem part_journey (t : Journey s ω U C p q l) (f : q.1 ∈ U) :
    Segment s ω U p q := by
  induction t with
  | nil => exact ⟨f,.refl⟩
  | cons i e _ ih => exact ⟨i.1,.head ⟨e,(ih f).1⟩ (ih f).2⟩

theorem cut_journey (t : Journey s ω U C p q l)
    (e : l.map Prod.fst = u++z::v) :
    ∃ a m, a.1 = z ∧ Segment s ω U p a ∧ Journey s ω U C a q m ∧
      m.map Prod.fst = z::v := by
  obtain ⟨l₁,l₂,rfl,k,h⟩ := List.map_eq_append_iff.mp e
  obtain ⟨a,b,c⟩ := split_journey t
  have d : free U C a ∧ a.1 = z := by
    cases c with
    | nil => contradiction
    | cons g _ => exact ⟨g,(List.cons.inj h).1⟩
  exact ⟨_,_,d.2,part_journey b d.1.1,c,h⟩

theorem visits_three (t : Journey s ω U C p q l) {x y w : Site} {u v m r : List Site}
    (e : l.map Prod.fst = u++x::(v++y::(m++w::r))) :
    ∃ a b c : Point, Segment s ω U p a ∧ Segment s ω U a b ∧ Segment s ω U b c ∧
      a.1 = x ∧ b.1 = y ∧ c.1 = w := by
  obtain ⟨a,_,f,g,h,i⟩ := cut_journey t e
  obtain ⟨b,_,j,k,o,t⟩ := cut_journey (u := x::v) h i
  obtain ⟨c,_,d,u,_⟩ := cut_journey (u := y::m) o t
  exact ⟨_,_,_,g,k,u,f,j,d⟩

def routeDir : Dir := (true,false)
theorem eastward (x : Site) : coord routeDir x = x.1 := rfl

theorem depart_inside {t : ℤ} {d : Dir} (h : Track s ω U p q m) (hp : p.1 ∈ U)
    (a : coord d p.1 ≤ t) (b : t < coord d q.1) :
    ∃ x ∈ U, coord d x = t ∧ ∃ k : Index, Active s ω x d k ∧
      ∃ i j, Track s ω U p (landing x d k) i ∧
        Track s ω (above d t) (landing x d k) q j ∧ Track s ω U (landing x d k) q j ∧ i+j = m := by
  induction h with
  | nil => exact (b.not_ge a).elim
  | @snoc u v i h e f ih =>
    rcases le_or_gt (coord d u.1) t with hy|hy
    · obtain ⟨he,k,hk,rfl⟩ := e.cross hy b
      exact ⟨u.1,h.end_mem hp,he,k,hk,_,0,.snoc h e f,.nil,.nil,rfl⟩
    obtain ⟨x,hx,he,k,hk,m,n,hr,ht,hu,eq⟩ := ih hy
    exact ⟨x,hx,he,k,hk,m,_,hr,.snoc ht e b,.snoc hu e f,by omega⟩

theorem bounce (j : Segment s ω U p a) (k : Segment s ω U a b) (t : Segment s ω U b r)
    (hh : ∀ z ∈ U, z.1 < (m:ℤ)) (u : a.1.1 ≤ 0) (v : (n:ℤ) < b.1.1) (w : r.1.1 ≤ 0) :
    ∃ x ∈ U, x.1 = 0 ∧ ∃ y : Index, Through s ω x routeDir n y ∧
      ¬Through s ω x routeDir m y ∧ Segment s ω U p (landing x routeDir y) := by
  obtain ⟨x,h,g,y,o,i,j₁,z,e,l,_⟩ :=
    depart_inside k.track.choose_spec k.1 (d := routeDir) (t := 0) u ((Int.natCast_nonneg _).trans_lt v)
  have d : coord routeDir x + n ≤ coord routeDir b.1 := by rw [g,zero_add];exact v.le
  have h₀ := segment z k.1
  have h₁ := segment l h₀.right
  refine ⟨_,h,g,y,⟨o,_,g.symm ▸ e.beyond,d⟩,?_,j.join h₀⟩
  rintro ⟨_,c,q,h⟩
  have f := o.inlet
  rw [g,zero_add] at h
  rw [g] at f q
  exact neither (h₁.join t) ⟨f.2.1,q⟩ (fun z => w.not_gt z) (fun z => h.not_gt (hh _ z))

end Tube
end Account
end Room
end Trace
end Toth
