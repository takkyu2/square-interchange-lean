module

public import Toth.Carrier
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Dist

/-! Realizing the section switches by short strings of allowed adjacent swaps. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Panel

variable {S : Type*} {R : S → S → Prop} {U : Set S} {x y z : S} {d n m : ℕ}
  {p q : Equiv.Perm S}

/-- Execution proceeds from the head to the tail. -/
def play : List (S × S) → Equiv.Perm S
  | [] => Equiv.refl S
  | (a,b)::l => (Equiv.swap a b).trans (play l)

theorem play_append (a b : List (S × S)) :
    play (a ++ b) = (play a).trans (play b) := by
  induction a with
  | nil => rfl
  | cons t a ih =>
    rcases t with ⟨u,v⟩
    rw [List.cons_append,play,play,ih]
    rfl

def Builds (R : S → S → Prop) (n : ℕ) (p : Equiv.Perm S) : Prop :=
  ∃ w : List (S × S), w.length ≤ n ∧ (∀ a ∈ w, R a.1 a.2) ∧ play w = p

theorem Builds.trans (a : Builds R n p) (b : Builds R m q) :
    Builds R (n+m) (p.trans q) := by
  obtain ⟨v,hv,rv,rfl⟩ := a
  obtain ⟨w,hw,rw,rfl⟩ := b
  refine ⟨v ++ w,by simpa using Nat.add_le_add hv hw,fun t ht => ?_,play_append ..⟩
  exact (List.mem_append.mp ht).elim (rv t) (rw t)

theorem Builds.mono (a : Builds R n p) (h : n ≤ m) : Builds R m p := by
  obtain ⟨v,hv,rv,rfl⟩ := a
  exact ⟨v,hv.trans h,rv,rfl⟩

theorem Builds.stay (R : S → S → Prop) (n : ℕ) : Builds R n (Equiv.refl S) :=
  ⟨[],Nat.zero_le _,by simp,rfl⟩

theorem Builds.one (h : R x y) : Builds R 1 (Equiv.swap x y) :=
  ⟨[(x,y)],by simp,by simpa,rfl⟩

inductive Along (R : S → S → Prop) : S → S → ℕ → Prop
  | refl (x : S) : Along R x x 0
  | more {a b c : S} {n : ℕ} : R a b → Along R b c n → Along R a c (n+1)

theorem Along.trans (a : Along R x y n) (b : Along R y z m) : Along R x z (n+m) := by
  induction a with
  | refl => simpa
  | more h _ ih => rw [Nat.succ_add]; exact .more h (ih b)

theorem Along.swap (h : Along R x y n) : Builds R (2*n) (Equiv.swap x y) := by
  induction h with
  | refl => rw [Equiv.swap_self]; exact .stay ..
  | @more x a y n h _ ih =>
    by_cases e : x = y
    · rw [e,Equiv.swap_self]; exact .stay ..
    by_cases b : a = y
    · subst a; exact (Builds.one h).mono (by omega)
    have he : ((Equiv.swap x a).trans (Equiv.swap a y)).trans (Equiv.swap x a) =
        Equiv.swap x y := by
      have k := lift_swap (Equiv.swap x a) x y
      rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (Ne.symm e) (Ne.symm b)] at k
      rw [k]
      ext w
      simp
    rw [← he]
    exact (((Builds.one h).trans ih).trans (.one h)).mono (by omega)

def Connected (R : S → S → Prop) (U : Set S) (d : ℕ) : Prop :=
  ∀ x ∉ U, ∀ y ∉ U, ∃ n ≤ d, Along R x y n

theorem Connected.swap (h : Connected R U d) (hx : x ∉ U) (hy : y ∉ U) :
    Builds R (2*d) (Equiv.swap x y) := by
  obtain ⟨_,le,k⟩ := h x hx y hy
  exact k.swap.mono (Nat.mul_le_mul_left 2 le)

theorem Connected.splice (h : Connected R U d) (hx : x ∉ U) (hy : y ∉ U) (hz : z ∉ U) :
    Builds R (4*d) (splice x y z) :=
  ((h.swap hy hz).trans (h.swap hx hy)).mono (by omega)

theorem exchange [Fintype S] (U : Finset S) (h : Connected R (U : Set S) d)
    (enough : 2 * U.card + 1 < Fintype.card S) (hs : Split p q U)
    (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (ha : q (p x) ∉ U) (hb : p y ∉ U) :
    ∃ r t : Equiv.Perm S, Builds R (4*d) r ∧ Builds R (2*d) t ∧
      ∀ w ∈ U, exitAt (r.trans ((p.trans t).trans q)) U w =
        exitAt (p.trans q) U (Equiv.swap x y w) := by
  obtain ⟨z,c⟩ := available (p.trans q) U hx hy hxy ha enough
  exact ⟨_,_,h.splice ha c.inside c.survives,h.swap hb (hs.indoor c.inside c.survives),
    fun _ hw => sections p q c hw⟩


def effort (δ : S → ℕ) (w : List (S × S)) :=
  (w.map fun a => Nat.dist (δ a.1) (δ a.2)).sum

theorem expense (δ : S → ℕ) (w : List (S × S)) (A : Finset S) :
    ∑ x ∈ A, δ x ≤ ∑ x ∈ A, δ (play w x) + effort δ w := by
  induction w generalizing A with
  | nil => simp [play,effort]
  | cons a w ih =>
    rcases a with ⟨u,v⟩
    let t := Equiv.swap u v
    have il := ih (A.image t)
    rw [Finset.sum_image t.injective.injOn,Finset.sum_image t.injective.injOn] at il
    let g := fun x => if x = u then δ u - δ v else 0
    let k := fun x => if x = v then δ v - δ u else 0
    have step (x : S) (_ : x ∈ A) : δ x ≤ δ (t x) + g x + k x := by
      simp only [g,k,t,Equiv.swap_apply_def]
      split_ifs <;> subst_vars <;> omega
    have sl := Finset.sum_le_sum step
    have gl : ∑ x ∈ A, g x ≤ δ u - δ v := by
      simp [g,Finset.sum_ite_eq']; split <;> omega
    have kl : ∑ x ∈ A, k x ≤ δ v - δ u := by
      simp [k,Finset.sum_ite_eq']; split <;> omega
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at sl
    change _ ≤ ∑ x ∈ A, δ (play w (t x)) + (Nat.dist (δ u) (δ v) + effort δ w)
    rw [Nat.dist]
    omega

theorem carrier_of_depth (p : Equiv.Perm S) (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (ha : p x ∉ U) (D : Finset S) (δ : S → ℕ)
    (hδ : ∀ a ∈ U, δ a = 0) (deep : ∀ a ∈ D, n ≤ δ a) (hn : 0 < n)
    (w : List (S × S)) (he : play w = p) (small : effort δ w < (D.card-1)*n) :
    ∃ z, Carrier p U x y z := by
  by_contra no
  let A := D.erase (p x)
  have bad (a : S) (h : a ∈ A) : p a ∈ U := by
    obtain ⟨ne,hd⟩ := Finset.mem_erase.mp h
    have na : a ∉ U := fun t => (hn.trans_le (deep a hd)).ne' (hδ a t)
    exact by_contra fun t => no ⟨a,hx,hy,hxy,ha,na,t,ne.symm⟩
  have low : A.card*n ≤ ∑ a ∈ A, δ a := by
    simpa using (Finset.sum_le_sum (s := A) (f := fun _ => n)
      (g := δ) (fun a h => deep a (Finset.mem_of_mem_erase h)))
  have high := expense δ w A
  rw [he,Finset.sum_eq_zero (fun a h => hδ _ (bad a h)),zero_add] at high
  exact small.not_ge ((Nat.mul_le_mul_right n
    (show D.card-1 ≤ A.card from Finset.pred_card_le_card_erase)).trans (low.trans high))

theorem exchange_of_depth [Finite S] (h : Connected R U d) (hs : Split p q U)
    (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) (ha : q (p x) ∉ U) (hb : p y ∉ U)
    (D : Finset S) (δ : S → ℕ) (hδ : ∀ a ∈ U, δ a = 0) (deep : ∀ a ∈ D, n ≤ δ a)
    (hn : 0 < n) (w : List (S × S)) (he : play w = p.trans q)
    (small : effort δ w < (D.card-1)*n) :
    ∃ r t : Equiv.Perm S, Builds R (4*d) r ∧ Builds R (2*d) t ∧
      ∀ w ∈ U, exitAt (r.trans ((p.trans t).trans q)) U w =
        exitAt (p.trans q) U (Equiv.swap x y w) := by
  obtain ⟨z,c⟩ := carrier_of_depth (p.trans q) hx hy hxy ha D δ hδ deep hn w he small
  exact ⟨_,_,h.splice ha c.inside c.survives,h.swap hb (hs.indoor c.inside c.survives),
    fun _ hw => sections p q c hw⟩

end Panel
end Toth
