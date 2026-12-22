module

public import Toth.Shell

/-! Allow progressively larger support in three rounds. A previous edit destroys at most a prescribed number of later perimeters. -/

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

namespace Shell

open Filter Real

variable {A M D : Finset Site} {F : Finset Edge} {ω ξ ζ : Sample} {i m n h d : ℕ}
  {s a b : ℝ} {C : Set Site} {L : Finset (Finset Site)}
variable {I : Type*} {c : Site → I} {keep : Point → Bool} {P : ℕ → Finset Site → Finset (Finset Site)}
  {w : ℕ → ℕ} {K : ℝ≥0∞} {j : ℕ} {Q : Finset (Finset Site)}

def Capacity (s : ℝ) (C : Set Site) (A : Finset Site) (ω : Sample) :=
  (gates s ω A C).card + 1 < A.card

theorem cap_meas (s : ℝ) (C : Set Site) (A : Finset Site) :
    MeasurableSet {ω | Capacity s C A ω} := by
  have t : Measurable fun ω => gates s ω A C := by
    apply measurable_to_countable'
    intro v
    change MeasurableSet {ω | gates s ω A C = v}
    simp only [Finset.ext_iff,mem_gates]
    exact (Measurable.forall fun _ => (measurable_port ..).iff measurable_const).setOf
  exact t (Set.to_countable {v : Finset Point | v.card + 1 < A.card}).measurableSet

def check (s : ℝ) (C : Set Site) (D : Finset Site) (Q : Finset (Finset Site))
    (P : ℕ → Finset Site → Finset (Finset Site)) (w : ℕ → ℕ)
    (m d : ℕ) (a : ℝ) (i : ℕ) (ω : Sample) :=
  Bound s (incident D) (m+i*(6*d)) ω ∧ (∀ A ∈ Q, Capacity s C A ω) ∧
  ∀ j : ℕ, i ≤ j → j < 3 → ∀ A ∈ Q,
    (j-i)*w j < (usable s (m+3*(6*d)) a (P j A) ω).card

def sets (s : ℝ) (C : Set Site) (D : Finset Site) (Q : Finset (Finset Site))
    (P : ℕ → Finset Site → Finset (Finset Site)) (w : ℕ → ℕ)
    (m d : ℕ) (a : ℝ) (i : ℕ) := {ω | check s C D Q P w m d a i ω}

structure Scope (D : Finset Site) (c : Site → I) (keep : Point → Bool)
    (Q : Finset (Finset Site)) : Prop where
  covers : ∀ p : Point, p.1 ∈ D → keep p = true → zone D c p ∈ Q
  separate : (↑Q : Set (Finset Site)).PairwiseDisjoint id

theorem sets_meas (s : ℝ) (C : Set Site) (D : Finset Site) (Q : Finset (Finset Site))
    (P : ℕ → Finset Site → Finset (Finset Site)) (w : ℕ → ℕ)
    (m d : ℕ) (a : ℝ) (i : ℕ) : MeasurableSet (sets s C D Q P w m d a i) := by
  have t (j : ℕ) (A : Finset Site) :
      MeasurableSet {ω | (j-i)*w j < (usable s (m+3*(6*d)) a (P j A) ω).card} :=
    usable_meas _ _ _ _ (Set.to_countable
      {v : Finset (Finset Site) | (j-i)*w j < v.card}).measurableSet
  exact ((measurableSet_setOfPred.mp (bound_meas ..)).and ((Measurable.forall fun A =>
    Measurable.forall fun _ => measurableSet_setOfPred.mp (cap_meas ..)).and
    (Measurable.forall fun j => Measurable.forall fun _ => Measurable.forall fun _ =>
      Measurable.forall fun A => Measurable.forall fun _ => measurableSet_setOfPred.mp (t j A)))).setOf

structure Towers (s : ℝ) (D : Finset Site) (Q : Finset (Finset Site))
    (P : ℕ → Finset Site → Finset (Finset Site)) (w : ℕ → ℕ)
    (m d : ℕ) (a b : ℝ) (K : ℝ≥0∞) : Prop where
  gap : 0 < a
  le : a ≤ 1
  rate_pos : 0 < (rate s:ℝ)
  amount : 0 ≤ b
  short : ∀ A ∈ Q, Short A d
  inside : ∀ i < 3, ∀ A ∈ Q, ∀ M ∈ P i A, incident A ⊆ core M ∧ M ⊆ D
  charge : ∀ i < 3, ∀ A ∈ Q, ∀ M ∈ P i A,
    let h := (1+(core M).card)*(m+3*(6*d))+6*d
    (h:ℝ)*h ≤ b * ((rate s:ℝ)*a)
  fee : ∀ i < 3, ∀ A ∈ Q, (∑ M ∈ P i A, Cue.price s M b d) ≤ K
  avoids : ∀ i < 3, ∀ A ∈ Q, ∀ M ∈ P i A,
    ∀ j : ℕ, i < j → j < 3 → ∀ B ∈ Q, (spoilt (P j B) M).card ≤ w j

variable (k : Towers s D Q P w m d a b K) (l : Scope D c keep Q)

include k l in
theorem Towers.next (hi : i < 3) (u : A ∈ Q) (r : M ∈ P i A)
    (h : check s C D Q P w m d a i ω) {p q : Point} (e : Cue.Edit s ω ξ A M C p q (6*d)) :
    check s C D Q P w m d a (i+1) ξ := by
  refine ⟨?_,?_,?_⟩
  · intro j t f y
    refine (e.counts j t f).trans ((Nat.add_le_add_right (h.1 j t f y) _).trans ?_)
    rw [Nat.succ_mul i,Nat.add_assoc]
  · intro B v
    have d : B = A ∨ Disjoint B A := or_iff_not_imp_left.mpr fun ne => l.separate v u ne
    have f : gates s ω B C = gates s ξ B C := by
      ext p
      exact mem_gates.trans ((e.silent.port_eq d p C).trans mem_gates.symm)
    rw [Capacity,← f];exact h.2.1 _ v
  intro j t y B v
  have h₁ := k.avoids i hi A u M r j t y B v
  have h₂ := h.2.2 j ((Nat.le_succ _).trans t) y B v
  have h₃ := remaining e.fixed s (m+3*(6*d)) a (P j B)
  rw [show j-i = (j-(i+1))+1 by omega,Nat.succ_mul] at h₂
  omega


include k l in
theorem Towers.prepared (C : Set Site) :
    Prepared s D C c (core D) keep (sets s C D Q P w m d a) K := by
  refine ⟨sets_meas s C D Q P w m d a,?_⟩
  intro i hi p hp tp
  let A := zone D c p
  have t : A ∈ Q := l.covers p hp tp
  let n := m+3*(6*d)
  let W (M) := sets s C D Q P w m d a i ∩ {ω | Clean s n a M ω}
  refine ⟨P i A,W,b,d,?_,?_,k.fee i hi A t⟩
  · intro ω u
    have q : 0 < (usable s n a (P i A) ω).card :=
      (Nat.zero_le _).trans_lt (u.2.2 i le_rfl hi A t)
    obtain ⟨M,v⟩ := Finset.card_pos.mp q
    obtain ⟨r,h⟩ := Finset.mem_filter.mp v
    exact mem_iUnion₂.mpr ⟨_,r,u,h⟩
  intro M hm
  obtain ⟨e,y⟩ := k.inside i hi A t M hm
  have f : core M ⊆ core D := fun _ g => core_iff.mpr
    ((core_iff.mp g).imp (@y _) (@y _))
  refine ⟨(sets_meas ..).inter (clean_meas ..),f,?_,
    fun ω ξ p q h g => k.next l hi t hm h.1 g⟩
  intro ω ζ x z ξ u hx hy
  have q : Bound s (incident M) n ξ :=
    u.1.1.mono (incident_mono y) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi.le) _)
  have wall : ∀ j, Fixed (walls M) (ξ j) (ω j) :=
    fun j e g => (fixed_wall M ω ζ j _ g).symm
  have c := u.2.copy wall
  have g : Bound s (walls M) n ω := fun j l =>
    (q.mono (Finset.filter_subset ..) le_rfl j l).fixed (wall j)
  refine ⟨_,_,e,k.short A t,c.credit g k.gap k.le k.rate_pos k.amount (k.charge i hi A t M hm),
    small (q.mono (Finset.filter_subset ..) le_rfl),le_rfl,u.1.2.1 A t,hx,hy⟩


def Plentiful (s : ℝ) (Q : Finset (Finset Site))
    (P : ℕ → Finset Site → Finset (Finset Site)) (w : ℕ → ℕ)
    (m d : ℕ) (a : ℝ) (n : ℕ) :=
  ∀ j < 3, ∀ A ∈ Q, n ≤ (P j A).card ∧ 2*(j*w j) ≤ (P j A).card ∧
    (↑(P j A) : Set (Finset Site)).PairwiseDisjoint walls ∧
    ∀ M ∈ P j A, pieces s * (((walls M).card * ((m+3*(6*d):ℕ):ℝ))^2 * (2*a)) ≤ 1/16

theorem first_good (ha : 0 ≤ a) (u : Plentiful s Q P w m d a n) (C : Set Site)
    (D : Finset Site) :
    (law s).real (sets s C D Q P w m d a 0)ᶜ ≤
      (law s).real {ω | ¬Bound s (incident D) m ω} +
      (∑ A ∈ Q, (law s).real {ω | ¬Capacity s C A ω}) + 3*(Q.card:ℝ)*(1/2)^n := by
  let H := {ω | ¬Bound s (incident D) m ω}
  let T (A) := {ω | ¬ Capacity s C A ω}
  let E (q : ℕ × Finset Site) := {ω | (P q.1 q.2).card ≤
    2*(bad (P q.1 q.2) (failed s (m+3*(6*d)) a) ω).card}
  let L := Finset.range 3 ×ˢ Q
  have v : (sets s C D Q P w m d a 0)ᶜ ⊆ (H ∪ ⋃ A ∈ Q, T A) ∪ ⋃ q ∈ L, E q := by
    intro ω o
    by_contra r
    apply o
    refine ⟨?_,fun A m => by_contra fun y =>
      r (.inl (.inr (mem_iUnion₂.mpr ⟨_,m,y⟩))),?_⟩
    · simp only [zero_mul,add_zero]
      exact by_contra fun h => r (.inl (.inl h))
    intro j _ hj A hA
    have t := (u j hj A hA).2.1
    have z : ω ∉ E (j,A) := fun l => r (.inr (mem_iUnion₂.mpr
      ⟨(j,A),Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj,hA⟩,l⟩))
    simp only [E,mem_ofPred_eq] at z
    have g := tally s (m+3*(6*d)) a (P j A) ω
    rw [Nat.sub_zero]
    omega
  refine (measureReal_mono v (measure_ne_top _ _)).trans ((measureReal_union_le ..).trans
    (add_le_add ((measureReal_union_le ..).trans (add_le_add le_rfl
      (measureReal_biUnion_finset_le ..))) ((measureReal_biUnion_finset_le ..).trans ?_)))
  apply le_trans (b := ∑ _q ∈ L, (1/2:ℝ)^n)
  · refine Finset.sum_le_sum fun ⟨j,A⟩ h => ?_
    obtain ⟨t,v⟩ := Finset.mem_product.mp h
    obtain ⟨r,_,y,o⟩ := u j (Finset.mem_range.mp t) A v
    exact (failure ha y o).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) r)
  simp [L]

end Shell
end Account
end Room
end Trace
end Toth
