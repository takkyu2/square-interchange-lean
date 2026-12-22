module

public import Toth.Hush

/-! A genuine edit of the physical sample. Uniformity in both the input restriction and the output test. -/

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


open Filter MeasureTheory
open scoped ENNReal

variable {b : ℝ} {h d : ℕ}

theorem increment {J : Block s → Type} {D : (i : Block s) → J i → Set unitInterval}
    {F : Finset Edge} {u v : File F J} {T : Finset (Block s × F)}
    (p : Script D b T u v n) (i : Block s) (f : F) :
    (v i).1 f ≤ (u i).1 f + n := by
  induction p with
  | stay => exact Nat.le_add_right ..
  | @more e u v w n _ x _ ih =>
    suffices (v i).1 f ≤ (u i).1 f + 1 by omega
    by_cases k : i = e.1
    · subst i
      obtain ⟨_,a,_⟩ := x.edits
      by_cases m : f = e.2
      · subst f; exact a.count.le
      rw [a.other m];omega
    rw [x.untouched i k]
    omega

structure Edit (s : ℝ) (ω ξ : Sample) (A M : Finset Site) (C : Set Site)
    (p q : Point) (n : ℕ) : Prop where
  silent : Silent s A ω ξ
  change : Changed s A C p q ω ξ
  fixed : ∀ i e, e ∉ core M → ω i e = ξ i e
  counts : ∀ i < pieces s, ∀ e, (ξ i e).1 ≤ (ω i e).1 + n

structure Ready (s : ℝ) (ω ζ : Sample) (A M : Finset Site) (C : Set Site)
    (p q : Point) (b : ℝ) (n h d : ℕ) : Prop where
  interior : incident A ⊆ core M
  short : Short A d
  credit : Credit (windows s M ω) b n
  small : Small (summary s M ω ζ) h
  size : h+6*d ≤ n
  capacity : (gates s (replace (core M) ω ζ) A C).card + 1 < A.card
  left : p ∈ gates s (replace (core M) ω ζ) A C
  right : q ∈ gates s (replace (core M) ω ζ) A C

theorem Silent.gates_eq (z : Silent s A ω ξ) (C : Set Site) :
    gates s ω A C = gates s ξ A C := by
  ext p
  exact mem_gates.trans ((z.port_eq (.inl rfl) p C).trans mem_gates.symm)

theorem has_anchor (h : p ∈ gates s ω A C) :
    Present (anchor p) (timeline A ω (pieces s)) := by
  intro a e
  have g := (pressed h).1
  simpa [schedule,e] using g

theorem Ready.edit (u : Ready s ω ζ A M C p q b n h d) (a : Distinct ω)
    (k : Distinct (replace (core M) ω ζ)) :
    ∃ v, Script (windows s M ω) b Finset.univ (summary s M ω ζ) v (6*d) ∧
    ∀ η, Distinct (replace (core M) ω η) → summary s M ω η = v →
      Edit s (replace (core M) ω ζ) (replace (core M) ω η) A M C p q (6*d) := by
  obtain ⟨x,y,l,f⟩ := recipe u.short u.capacity u.left u.right
  have sub : core A ⊆ core M := Finset.Subset.trans (Finset.filter_subset ..) u.interior
  have eo := projection a k u.interior _ (le_refl (pieces s))
  have ne : rowUp s M ω (pieces s) le_rfl ≠ [] := by
    obtain ⟨_,m⟩ := up_starts s M ω (by unfold pieces;omega) (le_refl (pieces s))
    rw [m];simp
  have r (j) (w : patch (anchor p) (anchor q) x y j ≠ []) :
      Present j (select A (weave (summary s M ω ζ) (rowUp s M ω (pieces s) le_rfl))) := by
    rw [eo]
    by_cases m : j = anchor p
    · rw [m];exact has_anchor u.left
    by_cases t : j = anchor q
    · rw [t];exact has_anchor u.right
    simp [patch,m,t] at w
  obtain ⟨v,g,t,z⟩ := build A (anchor p) (anchor q) x y sub u.credit
    (valid_file (divisions s M ω) (core M) ζ) u.small (by have := u.size;omega)
    (up_nodup s M ω _ le_rfl) ne (by rw [eo];exact order ..) r
  refine ⟨v,g.mono l,?_⟩
  intro η c e
  subst v
  have w := t.silent a k c
  refine ⟨w,f _ ⟨w.gates_eq C,?_⟩,fun i e m => by simp [replace,m],?_⟩
  · rw [projection a c u.interior,eo,silence] at z
    exact z
  intro i hi e
  by_cases j : e ∈ core M
  · simp only [replace,Finset.mem_coe,j,ite_true]
    exact increment (g.mono l) ⟨i,Finset.mem_range.mpr hi⟩ ⟨e,j⟩
  simp [replace,j]

def price (s : ℝ) (M : Finset Site) (b : ℝ) (d : ℕ) :=
  (Named.value (Finset.univ : Finset (Block s × core M)) b)^(6*d)

theorem edit_bound (a : Fair s ω M) {X Y : Set Sample}
    (t : ∀ᵐ ζ ∂law s, ζ ∈ X → ∃ A C p q n h,
      Ready s ω ζ A M C p q b n h d ∧
      ∀ η, Edit s (replace (core M) ω ζ) (replace (core M) ω η) A M C p q (6*d) → η ∈ Y) :
    law s X ≤ price s M b d * law s Y := by
  apply Named.compare (divisions s M ω)
  filter_upwards [a.2,t] with ζ k f
  intro m
  obtain ⟨A,C,p,q,n,h,u,g⟩ := f m
  obtain ⟨v,r,e⟩ := u.edit a.1 k
  refine ⟨v,r,?_⟩
  filter_upwards [a.2] with η c
  exact fun x => g η (e η c x)

end Cue
end Room
end Trace
end Toth
