module

public import Toth.ReaderTails

/-! AO2 by coordinate differences with unread entries. No inverse operator is required. -/

@[expose] public section

namespace Toth

namespace Readers

open Finset Function Real

noncomputable section

variable {G V : Type*} [Fintype G] [Fintype V] [DecidableEq G]
  {p : G → Law V} {i j : G} {f g : (G → V) → ℝ}

variable {I : Type*} [Fintype I] {T : I → (G → V) → Finset G} {X : I → (G → V) → ℝ}
    {Z : (G → V) → ℝ} {A : (G → V) → Finset G}

def Predictable (T : I → (G → V) → Finset G) (X : I → (G → V) → ℝ)
    (Z : (G → V) → ℝ) : Prop :=
  (∀ a, Reads (T a) (X a)) ∧
  ∀ x i b, Z (update x i b) ≠ Z x → (users T x i).card = 2

def hidden (A : (G → V) → Finset G) (i : G) (Y : (G → V) → ℝ) (x : G → V) :=
  if i ∈ A x then 0 else Y x

omit [Fintype V] [Fintype G] in
theorem Reads.mem_iff (h : Reads A g) (x : G → V) (i : G) (b : V) :
    i ∈ A (update x i b) ↔ i ∈ A x := by
  constructor
  · intro hi
    by_contra hn
    rw [h.same x i hn] at hi
    contradiction
  intro hi
  by_contra hn
  have he := h.same _ _ hn (x i)
  rw [update_idem,update_eq_self] at he
  exact hn (he ▸ hi)

omit [Fintype V] [Fintype G] in
theorem Reads.mask (h : Reads A g)
    (hg : ∀ x, i ∉ A x → ∀ b, f (update x i b) = f x) :
    Ignores i (hidden A i f) := by
  intro x b
  simp only [hidden,h.mem_iff x i b]
  split
  · rfl
  next hn => rw [hg _ hn]

omit [Fintype V] [Fintype G] in
theorem Predictable.stable (h : Predictable T X Z) (i : G) :
    Ignores i (fun x => (2 - ((users T x i).card : ℝ)) * Z x) := by
  intro x b
  have he : users T (update x i b) i = users T x i := by
    ext a
    simp [users,(h.1 a).mem_iff]
  simp only [he]
  by_cases hz : Z (update x i b) = Z x
  · rw [hz]
  simp [h.2 x i b hz]

omit [Fintype G] in
theorem refresh_residual (p : G → Law V) (i : G) (f : (G → V) → ℝ) :
    refresh p i (fun x => f x - refresh p i f x) = fun _ => 0 := by
  funext x
  change (p i).E _ = _
  simp only [Law.sub,ignores_refresh p i f x,Law.const]
  exact sub_self _

theorem residual_zero (p : G → Law V) (i : G) (f : (G → V) → ℝ)
    (hg : Ignores i g) :
    (joint p).E (fun x => (f x - refresh p i f x) * g x) = 0 := by
  rw [ignore_mul p i _ hg,refresh_residual]
  simp

theorem hidden_pair (p : G → Law V) (i : G) (f : (G → V) → ℝ)
    (h : Reads A Z) (hg : ∀ x, i ∉ A x → ∀ b, g (update x i b) = g x) :
    (joint p).E (fun x => hidden A i (fun y => f y - refresh p i f y) x * g x) = 0 := by
  have he := residual_zero p i f (h.mask hg)
  simpa only [hidden,ite_mul,zero_mul,mul_ite,mul_zero] using he

theorem residual_square (p : G → Law V) (i : G) (f : (G → V) → ℝ) :
    variance (joint p) f = variance (joint p) (refresh p i f) +
      (joint p).E (fun x => (f x - refresh p i f x)^2) := by
  have he (x : G → V) : f x ^ 2 = refresh p i f x ^ 2 + (f x - refresh p i f x)^2 +
      2 * ((f x - refresh p i f x) * refresh p i f x) := by ring
  unfold variance
  simp_rw [he]
  rw [Law.add,Law.add,Law.const_mul,residual_zero p i f (ignores_refresh p i f),joint_refresh]
  ring

theorem hidden_square (p : G → Law V) (i : G) (f : (G → V) → ℝ)
    (h : Reads A Z) (hg : ∀ x, i ∉ A x → ∀ b, g (update x i b) = g x) :
    (joint p).E (fun x => (hidden A i (fun y => f y - refresh p i f y) x + g x)^2) ≤
    (joint p).E (fun x => (f x - refresh p i f x)^2) + (joint p).E (fun x => g x ^ 2) := by
  simp only [add_sq,mul_assoc,Law.add,Law.const_mul,hidden_pair p i f h hg,
    mul_zero,add_zero]
  exact add_le_add_left ((joint p).mono fun x => by
    unfold hidden
    split
    · simpa using sq_nonneg (f x - refresh p i f x)
    exact le_rfl) _

omit [Fintype V] [Fintype G] in
theorem hidden_count (T : I → (G → V) → Finset G) (i : G)
    (g : (G → V) → ℝ) (x : G → V) :
    (∑ a, hidden (T a) i g x) = ((Fintype.card I : ℝ) - (users T x i).card) * g x := by
  have he (a : I) : hidden (T a) i g x = (1 - if i ∈ T a x then 1 else 0) * g x := by
    unfold hidden; split <;> simp
  simp only [he,← sum_mul,sum_sub_distrib,sum_boole,users,sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem hidden_charge (p : G → Law V) (i : G) (f : (G → V) → ℝ)
    (h : Predictable T X Z) :
    (∑ a, (joint p).E (fun x =>
      hidden (T a) i (fun y => f y - refresh p i f y) x * (Z x - X a x))) =
      ((Fintype.card I : ℝ) - 2) * (joint p).E (fun x => (f x - refresh p i f x) * Z x) := by
  let d (x : G → V) := f x - refresh p i f x
  have he (a : I) : (joint p).E (fun x => hidden (T a) i d x * X a x) = 0 :=
    hidden_pair p i f (h.1 a) (fun x => (h.1 a).value x i)
  have eq (x : G → V) : (∑ a, hidden (T a) i d x * Z x) =
      ((Fintype.card I : ℝ) - 2) * (d x * Z x) + d x * ((2 - (users T x i).card : ℝ) * Z x) := by
    rw [← sum_mul,hidden_count]
    ring
  change (∑ a, (joint p).E (fun x => hidden (T a) i d x * (Z x - X a x))) = _
  simp only [mul_sub,Law.sub,he,sub_zero]
  rw [← Law.sum _ _ (fun a x => hidden (T a) i d x * Z x)]
  simp_rw [eq]
  rw [Law.add, Law.const_mul]
  have hz := residual_zero p i f (h.stable i)
  change _ + (joint p).E (fun x => (f x - refresh p i f x) * _) = _
  rw [hz,add_zero]

/-- Simultaneous differences for all readers. A coordinate outside s may
change each witness only when that coordinate was read by this reader. -/
theorem Predictable.differences (h : Predictable T X Z) (p : G → Law V) (s : Finset G)
    (f : (G → V) → ℝ) (hs : ∀ j ∉ s, Ignores j f) :
    ∃ M : I → (G → V) → ℝ,
      (∀ a j, j ∉ s → ∀ x, j ∉ T a x → ∀ b, M a (update x j b) = M a x) ∧
      (∀ a, (joint p).E (fun x => M a x ^ 2) ≤ variance (joint p) f) ∧
      (∑ a, (joint p).E (fun x => M a x * (Z x - X a x))) =
        ((Fintype.card I : ℝ) - 2) * (joint p).E (fun x => (f x - (joint p).E f) * Z x) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have hc (x : G → V) : f x = (joint p).E f := by
      rw [← (joint p).const (f x)]
      exact (joint p).congr fun y => ignores_all (fun j => hs j (notMem_empty _)) x y
    refine ⟨fun _ _ => 0,by simp,?_,?_⟩
    · have he : (fun x => f x ^ 2) = fun _ => ((joint p).E f)^2 :=
        funext fun x => congrArg (· ^ 2) (hc x)
      simp only [variance,he,Law.const,sub_self]
      simp
    · have he : (fun x => (f x - (joint p).E f) * Z x) = fun _ => 0 := by
        funext x; rw [hc x,sub_self,zero_mul]
      rw [he]
      simp
  | @insert i s hi ih =>
    have ho (j : G) (hj : j ∉ s) : Ignores j (refresh p i f) := by
      by_cases he : j = i
      · subst j; exact ignores_refresh p i f
      exact (hs j (by simp [he,hj])).refresh_ne p he
    obtain ⟨M,hm,hv,hc⟩ := ih _ ho
    let d (x : G → V) := f x - refresh p i f x
    refine ⟨fun a x => hidden (T a) i d x + M a x,?_,?_,?_⟩
    · intro a j hj x ht b
      obtain ⟨hji,hjs⟩ := not_or.mp (mt mem_insert.mpr hj)
      simp only [hidden,d,(h.1 a).same x j ht b,hs j hj x b,ho j hjs x b,hm a j hjs x ht b]
    · intro a
      rw [residual_square p i f,add_comm]
      exact (hidden_square p i f (h.1 a) (hm a i hi)).trans (add_le_add_right (hv a) _)
    · simp only [add_mul,Law.add,sum_add_distrib]
      rw [hc,joint_refresh]
      have he (x : G → V) : (f x - (joint p).E f) * Z x =
          (f x - refresh p i f x) * Z x + (refresh p i f x - (joint p).E f) * Z x := by ring
      simp_rw [he]
      rw [Law.add,mul_add,← hidden_charge p i f h]

theorem centered_variance {Ω : Type*} [Fintype Ω] (P : Law Ω) (Y : Ω → ℝ) :
    P.E (fun x => (Y x - P.E Y) * Y x) = variance P Y := by
  simp only [variance,sub_mul,Law.sub,Law.const_mul,sq]

theorem variance_nonneg {Ω : Type*} [Fintype Ω] (P : Law Ω) (Y : Ω → ℝ) :
    0 ≤ variance P Y := by
  have he := P.nonneg_E fun x => sq_nonneg (Y x - P.E Y)
  simp only [sub_sq,Law.add,Law.sub,Law.const,Law.mul_const,Law.const_mul] at he
  unfold variance
  linarith only [he]

/-- A simultaneous prediction error. At least three readers are required. -/
theorem Predictable.bound (h : Predictable T X Z) (p : G → Law V)
    (hr : 3 ≤ Fintype.card I) (err : ℝ)
    (he : ∀ a, (joint p).E (fun x => (Z x - X a x)^2) ≤ err) :
    variance (joint p) Z ≤ 9 * err := by
  obtain ⟨M,_,hv,hc⟩ := h.differences p univ Z (by simp)
  rw [centered_variance] at hc
  have hg (a : I) : 6 * (joint p).E (fun x => M a x * (Z x - X a x)) ≤
      variance (joint p) Z + 9 * err := by
    have hp (x : G → V) : 6 * (M a x * (Z x - X a x)) ≤
        M a x ^ 2 + 9 * (Z x - X a x)^2 := by
      linarith only [sq_nonneg (M a x - 3 * (Z x - X a x))]
    have hh := (joint p).mono hp
    rw [Law.const_mul,Law.add,Law.const_mul] at hh
    linarith only [hh,hv a,he a]
  have hs := sum_le_sum fun a (_ : a ∈ univ) => hg a
  rw [← mul_sum,hc,sum_const,card_univ,nsmul_eq_mul] at hs
  have hn : (3:ℝ) ≤ Fintype.card I := by exact_mod_cast hr
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < Fintype.card I by linarith)).mp
  linarith only [hs,mul_nonneg (sub_nonneg.mpr hn) (variance_nonneg (joint p) Z)]

theorem variance_sign {Ω : Type*} [Fintype Ω] (P : Law Ω) (Z : Ω → ℝ)
    (h : ∀ x, Z x = 1 ∨ Z x = -1 ∨ Z x = 0) :
    4 * P.prob (fun x => Z x = 1) * P.prob (fun x => Z x = -1) ≤ variance P Z := by
  let a (x : Ω) := if Z x = 1 then (1:ℝ) else 0
  let b (x : Ω) := if Z x = -1 then (1:ℝ) else 0
  have he : Z = (fun x => a x - b x) := by
    funext x; rcases h x with hx|hx|hx <;> norm_num [a,b,hx]
  have hs : (fun x => Z x ^ 2) = (fun x => a x + b x) := by
    funext x; rcases h x with hx|hx|hx <;> norm_num [a,b,hx]
  have hm : P.E a + P.E b ≤ 1 := by
    rw [← Law.add]
    exact (P.mono (g := fun _ => 1) fun x => by
      rcases h x with hx|hx|hx <;> norm_num [a,b,hx]).trans_eq (P.const _)
  have hn : 0 ≤ P.E a + P.E b := by
    rw [← Law.add,← hs]
    exact P.nonneg_E fun _ => sq_nonneg _
  change 4 * P.E a * P.E b ≤ variance P Z
  rw [variance,hs,Law.add,he,Law.sub]
  linarith only [mul_nonneg hn (sub_nonneg.mpr hm)]

theorem orientation_bound (h : Predictable T X Z) (p : G → Law V)
    (hr : 3 ≤ Fintype.card I)
    (hz : ∀ x, Z x = 1 ∨ Z x = -1 ∨ Z x = 0)
    (he : ∀ a x, (Z x - X a x)^2 ≤ if Z x = 0 then 1 else 0) :
    4 * (joint p).prob (fun x => Z x = 1) * (joint p).prob (fun x => Z x = -1) ≤
        variance (joint p) Z ∧
      variance (joint p) Z ≤ 9 * (joint p).prob (fun x => Z x = 0) :=
  ⟨variance_sign _ _ hz,h.bound p hr _ fun a => (joint p).mono (he a)⟩


end

end Readers
end Toth
