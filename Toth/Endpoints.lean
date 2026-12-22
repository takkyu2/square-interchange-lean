module

public import Toth.Orientation
public import Toth.ReaderCircuit

/-! Endpoint permutations and the three-group orientation inequality. -/

@[expose] public section

namespace Toth

namespace Readers

open Finset Function Real

noncomputable section
open Classical

namespace Circuit

variable {G V I S : Type*} [DecidableEq G] {c : Circuit G V I S (Option I)}

/-- When an outgoing wire is cut the signal is its outlet name. A given
outlet has exactly one incoming wire once existence is known. -/
structure Closed (c : Circuit G V I S (Option I)) : Prop where
  terminal : ∀ x u, c.step x u = none → ∃ i, c.signal x u = some i
  distinct : ∀ x u v i, c.step x u = none → c.step x v = none →
    c.signal x u = some i → c.signal x v = some i → u = v

def exit (c : Circuit G V I S (Option I)) (x : G → V) : ℕ → Option S → Option I
  | 0, _ => none
  | _+1, none => none
  | n+1, some u => match c.step x u with
    | none => c.signal x u
    | some v => exit c x n (some v)

theorem exit_ok (h : Closed c) (x : G → V) {n : ℕ} {a : I} {u : S}
    (ha : c.Visit x a u) (hn : c.after x n (some u) = none) :
    ∃ i v, c.exit x n (some u) = some i ∧ c.Visit x a v ∧
      c.step x v = none ∧ c.signal x v = some i := by
  induction n generalizing u with
  | zero => contradiction
  | succ n ih =>
    rw [exit]
    cases he : c.step x u with
    | none =>
      obtain ⟨i,hi⟩ := h.terminal x u he
      exact ⟨i,u,hi,ha,he,hi⟩
    | some v =>
      rw [show n+1 = 1+n by omega,after_add] at hn
      change c.after x n (c.step x u) = none at hn
      rw [he] at hn
      exact ih (ha.next he) hn

theorem exit_fixed {x : G → V} {n : ℕ} {u : S} {g : G} {b : V}
    (hn : g ∉ c.read x n (some u)) :
    c.exit (update x g b) n (some u) = c.exit x n (some u) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    simp only [read,mem_union,not_or] at hn
    obtain ⟨_,ha,hb⟩ := c.localize x u g hn.1 b
    rw [exit,exit,ha,hb]
    cases e : c.step x u with
    | none => rfl
    | some v =>
      exact ih (by rw [← e]; exact hn.2)

variable [Fintype S]

theorem Closed.exists (h : Closed c) (x : G → V) (a : I) :
    ∃ i v, c.exit x (Fintype.card S) (some (c.start a)) = some i ∧ c.Visit x a v ∧
      c.step x v = none ∧ c.signal x v = some i := exit_ok h x .source (c.stops x a)

def Closed.dest (h : Closed c) (x : G → V) (a : I) := (h.exists x a).choose

theorem Closed.injective (h : Closed c) (x : G → V) : Injective (h.dest x) := by
  intro a b e
  obtain ⟨u,_,hu,he,hs⟩ := (h.exists x a).choose_spec
  obtain ⟨v,_,hv,hf,ht⟩ := (h.exists x b).choose_spec
  have eq := h.distinct x u v _ he hf hs (ht.trans (congrArg some e.symm))
  subst v
  exact hu.unique hv

theorem Closed.fixed (h : Closed c) {x : G → V} {a : I} {i : G}
    (hn : i ∉ c.transcript (Fintype.card S) a x) (b : V) :
    h.dest (update x i b) a = h.dest x a := by
  obtain ⟨_,he,_⟩ := (h.exists x a).choose_spec
  obtain ⟨_,hf,_⟩ := (h.exists (update x i b) a).choose_spec
  exact Option.some.inj (hf.symm.trans ((exit_fixed hn).trans he))

theorem Closed.reads (h : Closed c) (f : I → I → ℝ) (a : I) :
    Reads (c.transcript (Fintype.card S) a) (fun x => f a (h.dest x a)) :=
  ⟨fun _ _ hn _ => (c.fixed hn).1,fun _ _ hn b => congrArg _ (h.fixed hn b)⟩

variable [Fintype I]

theorem Closed.surjective (h : Closed c) (x : G → V) : Surjective (h.dest x) :=
  Finite.surjective_of_injective (h.injective x)

/-- An altered permutation cannot differ at just one inlet. -/
theorem Closed.pivotal (h : Closed c) {x : G → V} {i : G} {b : V}
    (hd : h.dest (update x i b) ≠ h.dest x) :
    (users (c.transcript (Fintype.card S)) x i).card = 2 := by
  let T := c.transcript (Fintype.card S)
  have heard {a : I} (he : h.dest (update x i b) a ≠ h.dest x a) : a ∈ users T x i := by
    exact mem_filter.mpr ⟨mem_univ _, by_contra fun hn => he (h.fixed hn b)⟩
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hd
  obtain ⟨d,hd⟩ := h.surjective x (h.dest (update x i b) a)
  have had : a ≠ d := fun he => ha (hd.symm.trans (congrArg (h.dest x) he.symm))
  have he : h.dest (update x i b) d ≠ h.dest x d := fun e =>
    had ((h.injective _) (hd.symm.trans e.symm))
  have le : ({a,d} : Finset I) ⊆ users T x i := by
    intro j hj
    rcases mem_insert.mp hj with hj|hj
    · exact hj.symm ▸ heard ha
    exact (mem_singleton.mp hj).symm ▸ heard he
  have hlo := card_le_card le
  simp only [card_pair had] at hlo
  exact le_antisymm (c.two _ x i) hlo

inductive Group3 where
  | outer | first | second
  deriving DecidableEq

def Group3.next : Group3 → Group3
  | .outer => .first
  | .first => .second
  | .second => .outer

def vote (a b : Group3) : ℝ :=
  if a.next = b then 1 else if b.next = a then -1 else 0

theorem vote_bound (a b : Group3) : vote a b = 1 ∨ vote a b = -1 ∨ vote a b = 0 := by
  unfold vote
  split
  · exact .inl rfl
  split <;> simp

theorem vote_plus (a b : Group3) : vote a b = 1 ↔ a.next = b := by
  cases a <;> cases b <;> norm_num [Group3.next,vote]

theorem vote_minus (a b : Group3) : vote a b = -1 ↔ b.next = a := by
  cases a <;> cases b <;> norm_num [Group3.next,vote]

def sign (g : I → Group3) (σ : I → I) : ℝ :=
  if ∀ i, (g i).next = g (σ i) then 1
  else if ∀ i, (g (σ i)).next = g i then -1 else 0

theorem sign_values (g : I → Group3) (σ : I → I) :
    sign g σ = 1 ∨ sign g σ = -1 ∨ sign g σ = 0 := by
  unfold sign
  split
  · exact .inl rfl
  split <;> simp

theorem predicts (g : I → Group3) (σ : I → I) (i : I) :
    (sign g σ - vote (g i) (g (σ i)))^2 ≤ if sign g σ = 0 then 1 else 0 := by
  unfold sign
  split
  next h => norm_num [(vote_plus _ _).mpr (h i)]
  split
  next h => norm_num [(vote_minus _ _).mpr (h i)]
  rcases vote_bound (g i) (g (σ i)) with e|e|e <;> norm_num [e]

theorem Closed.orientation [Fintype V] [Fintype G] (h : Closed c) (g : I → Group3)
    (p : G → Law V) (hr : 3 ≤ Fintype.card I) :
    let Z (x : G → V) := sign g (h.dest x)
    4 * (joint p).prob (fun x => Z x = 1) * (joint p).prob (fun x => Z x = -1) ≤
        variance (joint p) Z ∧
      variance (joint p) Z ≤ 9 * (joint p).prob (fun x => Z x = 0) := by
  refine orientation_bound ⟨h.reads (fun i j => vote (g i) (g j)),?_⟩ p hr
    (fun x => sign_values _ _) (fun i x => predicts g (h.dest x) i)
  intro x i b hd
  exact h.pivotal (b := b) fun he => hd (congrArg (sign g) he)

end Circuit

end

end Readers
end Toth
