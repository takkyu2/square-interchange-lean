module

public import Toth.Duty
public import Toth.Edit
public import Toth.Author

/-! Unrestricted output tests for finitely many connections. Counts, labels and exterior order are controlled simultaneously. -/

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
variable {M : Finset Site} {ζ η : Sample}
open Filter MeasureTheory
open scoped ENNReal

variable {b : ℝ} {h d r : ℕ} {I : Type*} [Fintype I] {X Y : I → Point}

structure Written (s : ℝ) (ω ξ : Sample) (A M : Finset Site) (C : Set Site)
    (w : Code A) (r : ℕ) : Prop where
  silent : Silent s A ω ξ
  applied : Applied s A C ω ξ w
  fixed : ∀ i e, e ∉ core M → ω i e = ξ i e
  counts : ∀ i < pieces s, ∀ e, (ξ i e).1 ≤ (ω i e).1 + r

structure Paper (s : ℝ) (ω ζ : Sample) (A M : Finset Site) (b : ℝ) (n h r : ℕ) : Prop where
  interior : incident A ⊆ core M
  credit : Credit (windows s M ω) b n
  small : Small (summary s M ω ζ) h
  size : h+r ≤ n

theorem Paper.write (u : Paper s ω ζ A M b n h r) (a : Distinct ω)
    (k : Distinct (replace (core M) ω ζ)) (w : Code A) (C : Set Site)
    (l : lengthOn (schedule s A (replace (core M) ω ζ)) w ≤ r) :
    ∃ v, Script (windows s M ω) b Finset.univ (summary s M ω ζ) v r ∧
    ∀ η, Distinct (replace (core M) ω η) → summary s M ω η = v →
      Written s (replace (core M) ω ζ) (replace (core M) ω η) A M C w r := by
  let L := schedule s A (replace (core M) ω ζ)
  have sub : core A ⊆ core M := Finset.Subset.trans (Finset.filter_subset ..) u.interior
  have eo := projection a k u.interior _ (le_refl (pieces s))
  have ne : rowUp s M ω (pieces s) le_rfl ≠ [] := by
    obtain ⟨_,m⟩ := up_starts s M ω (by unfold pieces;omega) (le_refl (pieces s))
    rw [m];simp
  have ready (j) (w' : limitTo L.toFinset w j ≠ []) :
      Present j (select A (weave (summary s M ω ζ) (rowUp s M ω (pieces s) le_rfl))) := by
    have jL : j ∈ L := by
      by_contra no
      simp [limitTo,no] at w'
    rw [eo]
    intro y e
    simpa [L,schedule,e] using jL
  have lr : (∑ j ∈ L.toFinset, (w j).length) ≤ r := by
    unfold lengthOn at l
    convert l using 2
    ext x
    simp [L]
  have ur' := (Nat.add_le_add_left lr h).trans u.size
  obtain ⟨v,g,t,z⟩ := limit_build L.toFinset w sub u.credit
    (valid_file (divisions s M ω) (core M) ζ) u.small ur'
    (up_nodup s M ω _ le_rfl) ne (by rw [eo];exact order ..) ready
  refine ⟨v,g.mono lr,?_⟩
  intro η c e
  subst v
  have y := t.silent a k c
  refine ⟨y,⟨y.gates_eq C,?_⟩,fun i e m => by simp [replace,m],?_⟩
  · rw [projection a c u.interior,eo,silence] at z
    exact z.trans (notes_limit _ _)
  intro i hi e
  by_cases j : e ∈ core M
  · simp only [replace,Finset.mem_coe,j,ite_true]
    exact increment (g.mono lr) ⟨i,Finset.mem_range.mpr hi⟩ ⟨e,j⟩
  simp [replace,j]

theorem written_bound (a : Fair s ω M) {E G : Set Sample}
    (t : ∀ᵐ ζ ∂law s, ζ ∈ E → ∃ A C n h, ∃ w : Code A,
      Paper s ω ζ A M b n h r ∧ lengthOn (schedule s A (replace (core M) ω ζ)) w ≤ r ∧
      ∀ η, Written s (replace (core M) ω ζ) (replace (core M) ω η) A M C w r → η ∈ G) :
    law s E ≤ (Named.value (Finset.univ : Finset (Block s × core M)) b)^r * law s G := by
  apply Named.compare (divisions s M ω)
  filter_upwards [a.2,t] with ζ k f
  intro m
  obtain ⟨A,C,n,h,w,u,l,g⟩ := f m
  obtain ⟨v,r,e⟩ := u.write a.1 k w C l
  refine ⟨v,r,?_⟩
  filter_upwards [a.2] with η c
  exact fun x => g η (e η c x)

structure Met (s : ℝ) (ω ξ : Sample) (A M : Finset Site) (C : Set Site)
    (X Y : I → Point) (r : ℕ) : Prop where
  silent : Silent s A ω ξ
  outputs : ∀ i, dest s ξ A C (X i) = mirror (Y i)
  fixed : ∀ i e, e ∉ core M → ω i e = ξ i e
  counts : ∀ i < pieces s, ∀ e, (ξ i e).1 ≤ (ω i e).1 + r

theorem requests_bound (a : Fair s ω M) {E G : Set Sample}
    (t : ∀ᵐ ζ ∂law s, ζ ∈ E → ∃ A C, ∃ F : Finset Site, ∃ n h d, ∃ X Y : I → Point,
      Paper s ω ζ A M b n h r ∧ Short A d ∧ F ⊆ A ∧
      (∀ x ∈ F, Vacant s (replace (core M) ω ζ) C x) ∧ Fintype.card I ≤ F.card ∧
      Requests s (replace (core M) ω ζ) A C X Y ∧ 4*d*Fintype.card I ≤ r ∧
      ∀ η, Met s (replace (core M) ω ζ) (replace (core M) ω η) A M C X Y r → η ∈ G) :
    law s E ≤ (Named.value (Finset.univ : Finset (Block s × core M)) b)^r * law s G := by
  refine written_bound (b := b) (r := r) a ?_
  filter_upwards [t] with ζ hζ
  intro e
  obtain ⟨A,C,F,n,h,d,X,Y,k,f,i,v,u,z,g,w⟩ := hζ e
  obtain ⟨x,t,l⟩ := z.plan f i v u
  exact ⟨A,C,n,h,x,k,t.trans g,fun η p => w η ⟨p.silent,l _ p.applied,p.fixed,p.counts⟩⟩


end Cue
end Room
end Trace
end Toth
