module

public import Toth.Shade
public import Toth.Aligned

/-! Stationary local orders determine every trip even when a new outer boundary crosses a neighbouring tile. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

namespace Cue

open Slots Slots.Cuts

variable {s : ℝ} {ω ξ : Sample} {A : Finset Site} {C : Set Site}
  {i n : ℕ} {p q : Point} {g : Pin} {t : Tick} {j : Option Pin}
open Named
variable {B M : Finset Site} {ζ η : Sample} {H : Finset Edge}


def Silent (s : ℝ) (A : Finset Site) (ω ξ : Sample) :=
  ∀ x ∉ A, ∀ i < pieces s, word (incident {x}) (ω i) = word (incident {x}) (ξ i)

theorem Aside.silent (a : Distinct ω) (b : Distinct (replace (core M) ω ζ))
    (c : Distinct (replace (core M) ω η))
    (e : Aside A (summary s M ω ζ) (summary s M ω η)) :
    Silent s A (replace (core M) ω ζ) (replace (core M) ω η) :=
  fun x k i m => (e.at_site a b c x k ⟨i,Finset.mem_range.mpr m⟩).symm

theorem order_eq {c v : Layer} {t u : Tick} (k : word H c = word H v)
    (a : t ∈ word H c) (b : u ∈ word H c) :
    (tickOrder v).le t u ↔ (tickOrder c).le t u := by
  let R := fun t u => (tickOrder v).le t u ∧ (tickOrder c).le t u
  have r : (word H c).Pairwise R := (k.symm ▸ pairwise_word H v).and (pairwise_word H c)
  let S := fun t u => R t u ∨ R u t
  have : Std.Symm S := ⟨fun _ _ h => Or.symm h⟩
  have f : (word H c).Pairwise S := r.imp Or.inl
  by_cases e : t = u
  · subst t; exact iff_of_true ((tickOrder _).le_refl _) ((tickOrder _).le_refl _)
  rcases f.forall a b e with h|h
  · exact iff_of_true h.1 h.2
  exact iff_of_false (fun l => e ((tickOrder _).le_antisymm _ _ l h.1))
    (fun l => e ((tickOrder _).le_antisymm _ _ l h.2))

theorem sound_iff {c v : Layer} (k : word H c = word H v) (m : t.1 ∈ H) :
    occurs c t ↔ occurs v t := by
  have e : t ∈ word H c ↔ t ∈ word H v := by rw [k]
  simpa [occurs,m] using e

theorem aligned (k : ∀ i < pieces s, word H (ω i) = word H (ξ i)) :
    Align (real ω) (real ξ) s H (fun _ => id) := by
  refine ⟨fun _ _ => rfl,fun i hi t l => (sound_iff (k i hi) l).mp,
    fun i hi u m v => ⟨_,(sound_iff (k i hi) m).mpr v,rfl⟩,?_⟩
  intro i hi t ht l u hu v
  exact order_eq (k i hi) (mem_word.mpr ⟨ht,l⟩) (mem_word.mpr ⟨hu,v⟩)

theorem same_name (p : Point) : Dial.relabel (fun _ => id) p = p := by simp [Dial.relabel]

theorem Silent.walk (z : Silent s A ω ξ) (k : p.1 ∉ A) (v : Valid ω p)
    (h : Hop s ω p q) : Hop s ξ p q := by
  have d : covers (incident {p.1}) {p.1} :=
    fun x y e t => incident_mem.mpr ⟨x,Finset.mem_singleton.mpr y,t⟩
  have f := (aligned (z p.1 k)).step_eq d rfl v q
  rw [same_name] at f
  exact f.mpr ⟨_,h,same_name q⟩

theorem Silent.port_eq (z : Silent s A ω ξ) (d : B = A ∨ Disjoint B A) (p : Point)
    (C : Set Site) : port s ω B C p ↔ port s ξ B C p := by
  refine or_congr Iff.rfl (exists_congr fun i => exists_congr fun t =>
    and_congr_right fun l => ?_)
  by_cases k : door B t.1
  · obtain ⟨x,m,y⟩ : ∃ x ∉ A, adjacent x t.1 := by
      rcases d with rfl|e
      · refine ⟨src B t.1,k.1,?_⟩
        unfold src adjacent; split <;> simp
      refine ⟨dst B t.1,Finset.disjoint_left.mp e k.2,?_⟩
      unfold dst adjacent; split <;> simp
    exact and_congr (sound_iff (z x m i l)
      (incident_mem.mpr ⟨x,Finset.mem_singleton_self _,y⟩)) Iff.rfl
  simp [k]

theorem Silent.travel (z : Silent s A ω ξ) (d : Disjoint B A)
    (h : Trip s ω B C p q) (k : p.1 ∈ B) (v : Valid ω p) : Trip s ξ B C p q := by
  induction h with
  | last h => exact .last (z.walk (Finset.disjoint_left.mp d k) v h)
  | head a b _ ih =>
    exact .head (z.walk (Finset.disjoint_left.mp d k) v a) b (ih b.1 a.valid)

theorem Silent.trip (z : Silent s A ω ξ) (d : Disjoint B A)
    (h : Trip s ω B C p q) (k : port s ω B C p) : Trip s ξ B C p q := by
  apply z.travel d h k.inside
  rcases k with a|⟨i,t,_,l,_,rfl⟩
  · intro t b; simp [a.2.2.2] at b
  exact entry_valid (a := real ω) (g := (i,t)) l B

theorem Silent.books (z : Silent s A ω ξ) (d : Disjoint B A) (C : Set Site) :
    book s ω B C = book s ξ B C := by
  have z' : Silent s A ξ ω := fun _ k _ l => (z _ k _ l).symm
  ext ⟨p,q⟩
  rw [book_mem,book_mem]
  have e := z.port_eq (.inr d) p C
  rw [← e]
  exact and_congr_right fun m => and_congr
    ⟨fun h => z.trip d h m,fun h => z'.trip d h (e.mp m)⟩ Iff.rfl

end Cue
end Room
end Trace
end Toth
