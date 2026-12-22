module

public import Toth.ReaderTilt

/-! A product of likelihood ratios still integrates to one over the unread coordinates. -/

@[expose] public section

namespace Toth

namespace Readers

open Finset Function Real

noncomputable section

variable {G V : Type*} [Fintype G] [Fintype V] [DecidableEq G]
  {p : G → Law V} {i j : G} {f g : (G → V) → ℝ}

/-- The deterministic observation can inspect coordinates adaptively.
Changing an unread coordinate affects neither the read set nor the result. -/
structure Reads (T : (G → V) → Finset G) (X : (G → V) → ℝ) : Prop where
  same : ∀ x i, i ∉ T x → ∀ a, T (update x i a) = T x
  value : ∀ x i, i ∉ T x → ∀ a, X (update x i a) = X x

variable {T : (G → V) → Finset G} {X : (G → V) → ℝ} {U W : (G → V) → G → ℝ}

def spare (U : (G → V) → G → ℝ) (T : (G → V) → Finset G) (x : G → V) :=
  (∑ j, U x j) - ∑ j ∈ T x, U x j

def put (i : G) (f : (G → V) → ℝ) (U : (G → V) → G → ℝ) (x : G → V) (j : G) : ℝ :=
  U x j + if i = j then log (f x) else 0

def Tested (p : G → Law V) (U : (G → V) → G → ℝ) : Prop :=
  ∀ T X, Reads T X →
    (joint p).E (fun x => exp (X x + spare U T x)) = (joint p).E (fun x => exp (X x))

omit [Fintype G] [Fintype V] in
theorem Ignores.put_ne (h : Ignores j U) (hf : Ignores j f) (i : G) :
    Ignores j (put i f U) := by
  intro x a
  funext k
  simp only [put,h x,hf x]

omit [Fintype V] in
theorem spare_put (i : G) (f : (G → V) → ℝ) (U : (G → V) → G → ℝ)
    (T : (G → V) → Finset G) (x : G → V) :
    spare (put i f U) T x = spare U T x + if i ∈ T x then 0 else log (f x) := by
  simp only [put,spare,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  split <;> ring

omit [Fintype V] in
theorem Reads.spare (hr : Reads T X) (hu : Ignores i U) (x : G → V) (hx : i ∉ T x) (a : V) :
    Readers.spare U T (update x i a) = Readers.spare U T x := by
  simp only [Readers.spare,hu x,hr.same x i hx]

theorem Tested.put_ratio (h : Tested p U) (hu : Ignores i U) (hf : ∀ x, 0 < f x) :
    Tested p (put i (ratio p i f) U) := by
  intro T X hr
  let Y (x : G → V) := exp (X x + spare U T x)
  let Z (x : G → V) := exp (X x + spare (put i (ratio p i f) U) T x)
  have eq (x : G → V) : refresh p i Z x = refresh p i Y x := by
    by_cases hx : i ∈ T x
    · apply (p i).congr
      intro a
      have hi : i ∈ T (update x i a) := by
        by_contra hn
        have ht := hr.same _ i hn (x i)
        simp only [update_idem,update_eq_self] at ht
        exact hn (ht ▸ hx)
      simp [Z,Y,spare_put,hi]
    have hy (a : V) : Y (update x i a) = Y x := by
      simp only [Y,hr.value x i hx,hr.spare hu x hx]
    have hz (a : V) : Z (update x i a) = Y x * ratio p i f (update x i a) := by
      simp only [Z,Y,spare_put,hr.same x i hx,hx,ite_false,hr.value x i hx,hr.spare hu x hx,
        ← add_assoc,exp_add,exp_log (ratio_pos hf p i _)]
    unfold refresh
    simp only [hy,hz,Law.const,Law.const_mul]
    exact (congrArg (Y x * ·) (refresh_ratio hf p i x)).trans (mul_one _)
  change (joint p).E Z = _
  rw [← joint_refresh p i Z,funext eq,joint_refresh]
  exact h T X hr

/-- A factorization and two tests chosen before any reader is specified. -/
structure Ledger (p : G → Law V) (s : Finset G) (f : (G → V) → ℝ)
    (U W : (G → V) → G → ℝ) (C : (G → V) → ℝ) : Prop where
  outside : ∀ j ∉ s, Ignores j U ∧ Ignores j W ∧ Ignores j C
  total : ∀ x, ∑ i, U x i = log (f x)
  direct : Tested p U
  dual : Tested p W
  bound : ∀ T x, -spare U T x - spare W T x ≤ C x
  mean : (joint p).E (fun x => f x * C x) ≤ 2 * KL (joint p) f

theorem ledger_exists (p : G → Law V) (s : Finset G) (f : (G → V) → ℝ)
    (hf : ∀ x, 0 < f x) (hn : (joint p).E f = 1)
    (hs : ∀ j ∉ s, Ignores j f) :
    ∃ U W C, Ledger p s f U W C := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have he (x : G → V) : f x = 1 := by
      rw [← hn,← (joint p).const (f x)]
      exact (joint p).congr fun y => ignores_all (fun j => hs j (notMem_empty _)) x y
    refine ⟨fun _ _ => 0,fun _ _ => 0,fun _ => 0,?_⟩
    constructor
    · intro j _
      exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    · simp [he]
    · intro T X _
      simp [spare]
    · intro T X _
      simp [spare]
    · simp [spare]
    · simp [he,KL]
  | @insert i s hi ih =>
    have ho (j : G) (hj : j ∉ s) : Ignores j (refresh p i f) := by
      by_cases he : j = i
      · subst j
        exact ignores_refresh p i f
      exact (hs j (by simp [he,hj])).refresh_ne p he
    obtain ⟨U,W,C,h⟩ := ih (refresh p i f) (refresh_pos p hf i)
      ((joint_refresh p i f).trans hn) ho
    obtain ⟨hu,hw,hc⟩ := h.outside i hi
    refine ⟨put i (ratio p i f) U,put i (ratio p i (mirror p i f)) W,
      fun x => C x + loss p i f x,?_⟩
    constructor
    · intro j hj
      obtain ⟨hji,hjs⟩ := not_or.mp (mt mem_insert.mpr hj)
      obtain ⟨u,v,c⟩ := h.outside j hjs
      have hm := hs j hj
      exact ⟨u.put_ne (hm.ratio_ne hji p) i,v.put_ne ((hm.mirror_ne hji p).ratio_ne hji p) i,
        fun x a => congrArg₂ (· + ·) (c x a) (hm.loss_ne hji p x a)⟩
    · intro x
      simp only [put,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,h.total,ratio,
        log_div (hf x).ne' (refresh_pos p hf i x).ne']
      ring
    · exact h.direct.put_ratio hu hf
    · exact h.dual.put_ratio hw (mirror_pos hf p i)
    · intro T x
      rw [spare_put,spare_put]
      by_cases ht : i ∈ T x
      · simp only [ht,ite_true,add_zero]
        exact (h.bound T x).trans (le_add_of_nonneg_right (loss_pos hf p i x))
      simp only [ht,ite_false]
      linarith only [h.bound T x,loss_bound hf p i x]
    · simp only [mul_add,Law.add,ignore_mul p i f hc]
      linarith only [h.mean,loss_mean hf p i]

end

end Readers
end Toth
