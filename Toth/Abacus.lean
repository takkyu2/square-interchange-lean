module

public import Toth.Sequence

/-! A sum over adaptively chosen locations is charged using only the shape name and a bounded number of local tags. -/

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

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D A : Finset Site} {C : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d : ℕ} {K : ℝ≥0∞}

open Ear

theorem invoice {X Y : Type*} {F : Y → Type*} [∀ y, Fintype (F y)]
    {m : X → ℝ≥0∞} {p : Y → ℝ≥0∞} {k : ℝ≥0∞}
    {R : (y : Y) → F y → X → Prop}
    (ask : ∀ x, m x ≠ 0 → ∃ y b, R y b x ∧ m x ≤ k*p y)
    (only : ∀ y b x z, m x ≠ 0 → m z ≠ 0 → R y b x → R y b z → x = z) :
    ∑' x, m x ≤ ∑' y, (Fintype.card (F y) : ℝ≥0∞) * (k * p y) := by
  let D (y : Y) (b : F y) (x : X) := R y b x ∧ m x ≠ 0 ∧ m x ≤ k*p y
  let t (x : X) (y : Y) (b : F y) := if D y b x then m x else 0
  have first (x : X) : m x ≤ ∑' y, ∑' b, t x y b := by
    by_cases a : m x = 0
    · rw [a];exact bot_le
    obtain ⟨y,b,h,l⟩ := ask x a
    exact (le_of_eq (ite_eq_left (show D y b x from ⟨h,a,l⟩)).symm).trans
      ((le_tsum (t x y) b).trans (le_tsum (fun y => ∑' b, t x y b) y))
  refine (tsum_le_tsum first).trans ?_
  rw [tsum_comm]
  refine tsum_le_tsum fun y => ?_
  rw [tsum_comm,tsum_fintype]
  suffices ∀ b : F y, ∑' x, t x y b ≤ k*p y by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun b _ => this b)
  intro b
  by_cases a : ∃ x, D y b x
  · obtain ⟨x,h⟩ := a
    rw [tsum_eq_single x]
    · simpa [t,h] using h.2.2
    intro z ne
    exact ite_eq_right fun u => ne (only y b z x u.2.1 h.2.1 u.1 h.1)
  simp only [not_exists] at a
  simp [t,a]

variable {O : Type*} {keep : Point → Bool} {ok : Point → Prop} {index : Point → O}
  {V : Finset (Point ⊕ Point)} {code : V → Option O} {a b : Point}

theorem Guided.spot (k : Guided D A C c keep a b ok index code R T) :
    ∃ x m, Expose (unit c) keep (.inl a) (.inl b) (mapOf D C T) x m ∧ Target.affected A c x := by
  obtain ⟨_,⟨x,m,e,t,_⟩,_⟩ := k.encoded
  exact ⟨_,_,e,t⟩

def Selected (T : Log) (D : Finset Site) (C : Set Site) (c : Site → I)
    (keep : Point → Bool) (a b x : Point) :=
  ∃ m, Expose (unit c) keep (.inl a) (.inl b) (mapOf D C T) x m

def whereAt (T : Log) (D : Finset Site) (C : Set Site) (c : Site → I)
    (keep : Point → Bool) (a b : Point) :=
  if h : ∃ x, Selected T D C c keep a b x then h.choose else a

theorem Guided.located (k : Guided D A C c keep a b ok index code R T) :
    Target.affected A c (whereAt T D C c keep a b) := by
  obtain ⟨x,m,f,o⟩ := k.spot
  have h : ∃ x, Selected T D C c keep a b x := ⟨_,m,f⟩
  obtain ⟨_,g⟩ := h.choose_spec
  rw [whereAt,dite_eq_left h,(g.unique f).1]
  exact o

variable {B : Type*} [Fintype B] [Fintype O]

def denote (D : Finset Site) (C : Set Site) (c : Site → I)
    (keep : Log → Point → Bool) (a b : Point)
    (shapes : Log → Point → B → Finset Site) (T : Log) (i : B) :=
  shapes T (whereAt T D C c (keep T) a b) i

theorem account
    {m : (Finset Site × Log) → ℝ≥0∞} {p : Log → ℝ≥0∞} {keep : Log → Point → Bool}
    {shapes : Log → Point → B → Finset Site}
    {W : Log → Finset Site → Finset (Point ⊕ Point)}
    {allow : Log → Finset Site → Point → Prop}
    {idOf : Log → Finset Site → Point → O}
    (real : ∀ R, m R ≠ 0 → Realized s D C c R.2)
    (choose : ∀ R, m R ≠ 0 → let A := R.1; ∃ T, ∃ t : ↥(W T A) → Option O,
      Guided D A C c (keep T) a b (allow T A) (idOf T A) t R.2 T ∧
      (∀ x, Target.affected A c x → ∃ i, shapes T x i = A) ∧ m R ≤ K*p T)
    (budget : ∀ T i, (W T (denote D C c keep a b shapes T i)).card ≤ d) :
    (∑' R, m R) ≤ (Fintype.card B * (Fintype.card O + 1)^d : ℕ) * (K * ∑' T, p T) := by
  let A₀ := denote D C c keep a b shapes
  let F (T : Log) := Σ i : B, (↥(W T (A₀ T i)) → Option O)
  let rel (T : Log) (j : F T) (R : Finset Site × Log) :=
    A₀ T j.1 = R.1 ∧ Guided D (A₀ T j.1) C c (keep T) a b (allow T (A₀ T j.1)) (idOf T (A₀ T j.1)) j.2 R.2 T
  have f (T : Log) : Fintype.card (F T) ≤ Fintype.card B * (Fintype.card O+1)^d := by
    rw [Fintype.card_sigma]
    refine (Finset.sum_le_sum (g := fun _ => (Fintype.card O+1)^d)
      (fun i _ => ?_)).trans (by simp)
    rw [codes]
    exact Nat.pow_le_pow_right (by omega) (budget _ _)
  have t (R) (h : m R ≠ 0) : ∃ T, ∃ j : F T, rel T j R ∧ m R ≤ K*p T := by
    rcases R with ⟨A,R⟩
    obtain ⟨T,b,h,g,q⟩ := choose _ h
    obtain ⟨i,r⟩ := g _ h.located
    have z : A₀ T i = A := r
    subst A
    exact ⟨T,⟨i,b⟩,⟨rfl,h⟩,q⟩
  refine (invoice (R := rel) t (fun _ _ R S u v h g =>
    Prod.ext (h.1.symm.trans g.1) (Guided.unique (real R u) (real S v) h.2 g.2))).trans ?_
  rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun T => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (f T)) bot_le


end Account
end Room
end Trace
end Toth
