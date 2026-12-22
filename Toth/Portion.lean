module

public import Toth.Nested

/-! Compare two forward prefixes and read the first exit reached along a stopped segment. -/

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

  {r a b : Point} {U W : Set Site} {V : Point → ℕ → Set Site}
  {i j k l m h : ℕ}

open Relation

def Segment (s : ℝ) (ω : Sample) (U : Set Site) (p q : Point) :=
  p.1 ∈ U ∧ ReflTransGen (fun x y => Hop s ω x y ∧ y.1 ∈ U) p q

theorem segment (t : Track s ω U p q m) (i : p.1 ∈ U) : Segment s ω U p q := by
  induction t with
  | nil => exact ⟨i,.refl⟩
  | snoc _ e h ih => exact ⟨i,.tail ih.2 ⟨e,h⟩⟩

theorem Segment.track (t : Segment s ω U p q) : ∃ m, Track s ω U p q m := by
  obtain ⟨_,t⟩ := t
  induction t with
  | refl => exact ⟨_,.nil⟩
  | tail _ e ih =>
    obtain ⟨_,a⟩ := ih
    exact ⟨_,.snoc a e.1 e.2⟩

theorem Segment.right (t : Segment s ω U p q) : q.1 ∈ U :=
  t.track.choose_spec.end_mem t.1

theorem Segment.join (t : Segment s ω U p q) (u : Segment s ω U q r) : Segment s ω U p r :=
  ⟨t.1,t.2.trans u.2⟩

theorem Segment.mono (t : Segment s ω U p q) (e : U ⊆ W) : Segment s ω W p q :=
  ⟨e t.1,ReflTransGen.mono (fun _ _ h => ⟨h.1,e h.2⟩) _ _ t.2⟩

theorem Segment.map {f : Site → Site} {g : Point → Point} (t : Segment s ω U p q)
    (a : Lifts s ω ζ f g) (d : ∀ x ∈ U, f x ∈ W) : Segment s ζ W (g p) (g q) :=
  ⟨by rw [a.loc];exact d _ t.1, ReflTransGen.lift g (fun _ _ r =>
    ⟨a.step _ _ r.1,by rw [a.loc];exact d _ r.2⟩) _ _ t.2⟩

theorem Segment.compare (t : Segment s ω U p q) (u : Segment s ω U p r) :
    Segment s ω U q r ∨ Segment s ω U r q := by
  obtain ⟨a,t⟩ := t
  induction t using ReflTransGen.head_induction_on with
  | refl => exact .inl u
  | head e h ih =>
    rcases u.2.cases_head with j|⟨b,v,k⟩
    · subst r
      exact .inr ⟨a,.head e h⟩
    obtain rfl := e.1.unique v.1
    exact ih ⟨e.2,k⟩ e.2

theorem Segment.start (t : Segment s ω U p q) (a : p.1 ∈ W) (e : q.1 ∉ W) :
    ∃ z, z.1 ∉ W ∧ z.1 ∈ U ∧ Trip s ω W ∅ p z ∧ Segment s ω U z q := by
  obtain ⟨m,t⟩ := t
  induction t using ReflTransGen.head_induction_on with
  | refl => exact (e a).elim
  | @head x y g t ih =>
    by_cases h : y.1 ∈ W
    · obtain ⟨z,l,k,v,w⟩ := ih h g.2
      exact ⟨_,l,k,.head g.1 ⟨h,by simp⟩ v,w⟩
    exact ⟨_,h,g.2,.last g.1,g.2,t⟩

theorem Segment.exit (t : Segment s ω U p q) (a : Room.port s ω D ∅ p) (e : q.1 ∉ D) :
    Segment s ω U (dest s ω D ∅ p) q := by
  obtain ⟨z,l,_,v,w⟩ := t.start a.inside e
  rwa [a.end_iff.mpr ⟨v,fun r => l r.1⟩]

theorem journey_segment (a : Room.port s ω D ∅ p) {z : Point} (h : dest s ω D ∅ p = z)
    (l : (D : Set Site) ⊆ U) (m : z.1 ∈ U) : Segment s ω U p z := by
  obtain ⟨_,_,e,v⟩ := final_track (a.end_iff.mp h).1
  exact segment (.snoc (e.weaken l) v m) (l a.inside)

theorem Segment.episode (t : Segment s ω (V p i) p a) (e : Segment s ω (V p i) p b)
    (u : Inlet s ω W p) (w : V p i ⊆ W) (z : V p i ⊆ (square (h*n) : Set Site))
    (k : ∀ j < i, a.1 ∉ V p j ∧ b.1 ∉ V p j)
    (f : ∃ d, coord d a.1 + 2*(n:ℤ) ≤ coord d b.1)
    (g : ∃ d, coord d b.1 + 2*(n:ℤ) ≤ coord d a.1) :
    Episode s ω W V h n p i := by
  refine ⟨u,t.1,w,z,?_⟩
  rcases t.compare e with l|l
  · exact ⟨_,_,t.track.choose_spec,fun j m => (k j m).1,_,_,mem_univ _,l.track.choose_spec,f⟩
  exact ⟨_,_,e.track.choose_spec,fun j m => (k j m).2,_,_,mem_univ _,l.track.choose_spec,g⟩

end Tube
end Account
end Room
end Trace
end Toth
