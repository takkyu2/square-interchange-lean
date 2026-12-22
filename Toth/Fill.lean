module

public import Toth.WallPrice

/-! Construct any admissible table at a separated boundary. No lower bound is assumed for any particular table. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

open Slots Slots.Cuts MeasureTheory
open scoped ENNReal

variable {s : ℝ} {ω ζ ξ : Sample} {A : Finset Site} {C : Set Site}
  {P : Finset Point} {d : ℕ} {K : ℝ≥0∞} {f g : Point → Point}


structure Onto (P : Finset Point) (f : Point → Point) : Prop where
  onto : ∀ z ∈ P, ∃ y ∈ P, f y = mirror z
  inj : InjOn f P
  ends : ∀ x ∈ P, mirror (f x) ∈ P

theorem onto_dest (s : ℝ) (ω : Sample) (A : Finset Site) (C : Set Site) :
    Onto (gates s ω A C) (dest s ω A C) := by
  refine ⟨fun z h => ?_,fun x i y j t =>
    dest_inj s ω A C (mem_gates.mp i) (mem_gates.mp j) t,
    fun x k => mem_gates.mpr (mem_gates.mp k).destination.1⟩
  obtain ⟨y,m,w⟩ := dest_onto (mem_gates.mp h)
  exact ⟨_,mem_gates.mpr m,w⟩

theorem Onto.swap (h : Onto P f) {x y : Point} (a : x ∈ P) (b : y ∈ P) :
    Onto P (f ∘ Equiv.swap x y) := by
  have m (p) (e : p ∈ P) : Equiv.swap x y p ∈ P := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  refine ⟨?_,fun i hi j hj t => (Equiv.swap x y).injective (h.inj (m _ hi) (m _ hj) t),
    fun p hp => h.ends _ (m p hp)⟩
  intro z hz
  obtain ⟨q,w,t⟩ := h.onto _ hz
  exact ⟨_,m _ w,by simpa using t⟩

def feeAll (P : Finset Point) (K : ℝ≥0∞) := P.card ^ P.card * (K^2)^P.card

theorem Priced.align (p : Priced s A ω C d K) (a : Fair s ω A)
    (u : Onto (gates s ω A C) g) (V : Finset Point) (v : V ⊆ gates s ω A C)
    (h : Onto (gates s ω A C) f) (i : ∀ x ∈ gates s ω A C, x ∉ V → f x = g x) :
    law s {ζ | reports s A ω C f ζ} ≤ (K^2)^V.card * law s {ζ | reports s A ω C g ζ} := by
  induction V using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.card_empty,pow_zero,one_mul]
    exact measure_mono fun ζ z x hx => (z x hx).trans (i x hx (by simp))
  | @insert x V hx ih =>
    rw [Finset.card_insert_of_notMem hx,pow_succ',mul_assoc]
    obtain ⟨b,c⟩ := Finset.insert_subset_iff.mp v
    obtain ⟨y,e,k⟩ := h.onto _ (u.ends _ b)
    rw [mirror_mirror] at k
    refine (p.bound a b e f).trans (mul_le_mul_of_nonneg_left (ih c (h.swap b e) ?_) bot_le)
    intro z m n
    by_cases r : z = x
    · subst z;simpa using k
    have q := i z m (by simp [r,n])
    have l : z ≠ y := by
      rintro rfl
      exact r (u.inj m b (q.symm.trans k))
    exact (congrArg f (Equiv.swap_apply_of_ne_of_ne r l)).trans q


def nameMap (P : Finset Point) (r : P → P) (x : Point) :=
  if h : x ∈ P then mirror (r ⟨x,h⟩).val else x

theorem name_exists (t : Onto P f) :
    ∃ r : P → P, ∀ x ∈ P, f x = nameMap P r x := by
  refine ⟨fun x => ⟨_,t.ends _ x.property⟩,fun x h => ?_⟩
  simp [nameMap,h]

theorem Priced.fill (p : Priced s A ω C d K) (a : Fair s ω A)
    (u : Onto (gates s ω A C) g) :
    1 ≤ feeAll (gates s ω A C) K * law s {ζ | reports s A ω C g ζ} := by
  let P := gates s ω A C
  let E := fun r : P → P => {ζ | reports s A ω C (nameMap P r) ζ}
  have z (ζ) : Onto P (dest s (replace (core A) ω ζ) A C) := by
    unfold P
    rw [same_gates A s ω ζ C]
    exact onto_dest ..
  have sub : univ ⊆ ⋃ r, E r := by
    intro ζ _
    obtain ⟨r,k⟩ := name_exists (z ζ)
    exact mem_iUnion.mpr ⟨r,k⟩
  have b (r) : law s (E r) ≤ (K^2)^P.card * law s {ζ | reports s A ω C g ζ} := by
    by_cases t : (E r).Nonempty
    · obtain ⟨ξ,m⟩ := t
      refine le_trans (measure_mono ?_) (p.align a u P (Finset.Subset.refl _) (z ξ)
        (fun _ i j => (j i).elim))
      exact fun ζ h x i => (h x i).trans (m x i).symm
    rw [not_nonempty_iff_eq_empty.mp t,measure_empty]
    exact bot_le
  refine le_trans (by rw [← measure_univ (μ := law s)];exact measure_mono sub)
    ((measure_iUnion_le E).trans ((tsum_le_tsum b).trans ?_))
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
    Fintype.card_coe,nsmul_eq_mul,Nat.cast_pow,feeAll,mul_assoc]


end Room
end Trace
end Toth
