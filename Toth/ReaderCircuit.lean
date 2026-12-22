module

public import Toth.ReaderTails

/-! Adaptive exploration of a directed circuit with two input ports per coordinate. -/

@[expose] public section

namespace Toth

namespace Readers

open Finset Function Real

/-- At a port one may query all its coordinates. A deterministic observation
and the outgoing wire may depend on any of these values. -/
structure Circuit (G V I S W : Type*) [DecidableEq G] where
  start : I → S
  separate : Injective start
  gates : (G → V) → S → Finset G
  pair : (G → V) → G → Finset S
  ports : ∀ x i, (pair x i).card ≤ 2
  cover : ∀ x u i, i ∈ gates x u → u ∈ pair x i
  signal : (G → V) → S → W
  step : (G → V) → S → Option S
  localize : ∀ x u i, i ∉ gates x u → ∀ a,
    gates (update x i a) u = gates x u ∧
    signal (update x i a) u = signal x u ∧ step (update x i a) u = step x u
  origin : ∀ x u i, step x u ≠ some (start i)
  incoming : ∀ x u v w, step x u = some w → step x v = some w → u = v

namespace Circuit

variable {G V I S W : Type*} [DecidableEq G] (c : Circuit G V I S W)

/-- The same input x is used throughout the path, including repeated queries. -/
inductive Visit (x : G → V) (i : I) : S → Prop
  | source : Visit x i (c.start i)
  | next {u v : S} : Visit x i u → c.step x u = some v → Visit x i v

variable {c} {x : G → V} {i j : I} {u v : S}

theorem Visit.unique (hi : c.Visit x i u) (hj : c.Visit x j u) : i = j := by
  induction hi with
  | source =>
    generalize he : c.start i = a at hj
    cases hj with
    | source => exact c.separate he
    | next _ h => exact (c.origin _ _ i (he ▸ h)).elim
  | @next a b h hab ih =>
    cases hj with
    | source => exact (c.origin _ _ _ hab).elim
    | next h' hcb =>
      obtain rfl := c.incoming _ _ _ _ hab hcb
      exact ih h'

variable (c)

def walk (x : G → V) : ℕ → Option S → List (S × W)
  | 0, _ => []
  | _+1, none => []
  | n+1, some u => (u,c.signal x u) :: walk x n (c.step x u)

def read (x : G → V) : ℕ → Option S → Finset G
  | 0, _ => ∅
  | _+1, none => ∅
  | n+1, some u => c.gates x u ∪ read x n (c.step x u)

theorem read_mem {n : ℕ} {k : G} (hi : c.Visit x i u) (hm : k ∈ c.read x n (some u)) :
    ∃ w, c.Visit x i w ∧ w ∈ c.pair x k := by
  induction n generalizing u with
  | zero => simp [read] at hm
  | succ n ih =>
    rw [read] at hm
    rcases mem_union.mp hm with h|h
    · exact ⟨u,hi,c.cover x u k h⟩
    cases e : c.step x u with
    | none =>
      rw [e] at h
      cases n <;> simp [read] at h
    | some v =>
      rw [e] at h
      exact ih (hi.next e) h

theorem fixed {n : ℕ} {k : G} {a : V} {w : Option S} (hk : k ∉ c.read x n w) :
    c.read (update x k a) n w = c.read x n w ∧
    c.walk (update x k a) n w = c.walk x n w := by
  induction n generalizing w with
  | zero => simp [read,walk]
  | succ n ih =>
    cases w with
    | none => simp [read,walk]
    | some u =>
      simp only [read,mem_union,not_or] at hk
      obtain ⟨hg,ha,hb⟩ := c.localize x u k hk.1 a
      obtain ⟨hl,hr⟩ := ih hk.2
      simp only [read,walk,hg,hb,ha,hl,hr,and_self]

def transcript (n : ℕ) (i : I) (x : G → V) :=
  c.read x n (some (c.start i))

def run (n : ℕ) (i : I) (x : G → V) : List (S × W) :=
  c.walk x n (some (c.start i))

theorem reads (n : ℕ) (out : I → List (S × W) → ℝ) (i : I) :
    Reads (c.transcript n i) (fun x => out i (c.run n i x)) :=
  ⟨fun _ _ h _ => (c.fixed h).1, fun _ _ h _ => congrArg _ (c.fixed h).2⟩

def after (x : G → V) : ℕ → Option S → Option S
  | 0, w => w
  | n+1, w => (after x n w).bind (c.step x)

theorem after_none (x : G → V) (n : ℕ) : c.after x n none = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [after,ih]

theorem after_add (x : G → V) (m n : ℕ) (w : Option S) :
    c.after x (m+n) w = c.after x n (c.after x m w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, after, ih, after]

theorem walk_add (x : G → V) (m n : ℕ) (w : Option S) :
    c.walk x (m+n) w = c.walk x m w ++ c.walk x n (c.after x m w) := by
  induction m generalizing w with
  | zero => simp [walk,after]
  | succ m ih =>
    cases w with
    | none =>
      rw [Nat.succ_add,after_none,walk,walk]
      cases n <;> simp [walk]
    | some u =>
      rw [Nat.succ_add,walk,ih,walk,show m+1 = 1+m by omega,after_add]
      rfl

theorem timed_unique (x : G → V) (i : I) {m n : ℕ} {w : S}
    (hm : c.after x m (some (c.start i)) = some w)
    (hn : c.after x n (some (c.start i)) = some w) : m = n := by
  induction m generalizing n w with
  | zero =>
    obtain rfl := Option.some.inj hm
    cases n with
    | zero => rfl
    | succ n =>
      rw [after] at hn
      cases e : c.after x n (some (c.start i)) with
      | none => simp [e] at hn
      | some a =>
        rw [e] at hn
        exact (c.origin _ _ i hn).elim
  | succ m ih =>
    rw [after] at hm
    cases e : c.after x m (some (c.start i)) with
    | none => simp [e] at hm
    | some a =>
      rw [e] at hm
      cases n with
      | zero =>
        obtain rfl := Option.some.inj hn
        exact (c.origin _ _ i hm).elim
      | succ n =>
        rw [after] at hn
        cases k : c.after x n (some (c.start i)) with
        | none => simp [k] at hn
        | some b =>
          rw [k] at hn
          obtain rfl := c.incoming x a b w hm hn
          exact congrArg Nat.succ (ih e k)

theorem stops [Fintype S] (x : G → V) (i : I) :
    c.after x (Fintype.card S) (some (c.start i)) = none := by
  by_contra h
  let l (n : ℕ) := c.after x n (some (c.start i))
  have hw (n : Fin (Fintype.card S + 1)) : ∃ u, l n = some u := by
    cases e : l n with
    | some u => exact ⟨_,rfl⟩
    | none =>
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ n.isLt)
      unfold l at e
      exact (h (by rw [hm,after_add,e,after_none])).elim
  have hi : Injective (fun n => (hw n).choose) := by
    intro m n he
    exact Fin.ext (c.timed_unique x i (hw m).choose_spec
      ((hw n).choose_spec.trans (congrArg some he.symm)))
  have hk := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fin] at hk
  omega

theorem run_stable [Fintype S] (x : G → V) (i : I) {m : ℕ} (hm : Fintype.card S ≤ m) :
    c.run m i x = c.run (Fintype.card S) i x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [run, walk_add,c.stops]
  cases n <;> simp [walk,run]

variable [Fintype I]

theorem two (n : ℕ) : ReadTwo (c.transcript n) := by
  classical
  intro x k
  let d := users (c.transcript n) x k
  have he (a : d) : ∃ w, c.Visit x a.1 w ∧ w ∈ c.pair x k :=
    c.read_mem .source (mem_filter.mp a.2).2
  let port (a : d) : c.pair x k := ⟨(he a).choose,(he a).choose_spec.2⟩
  have hp : Injective port := by
    intro a b hab
    have e : (he a).choose = (he b).choose := congrArg Subtype.val hab
    have h : c.Visit x b.1 (he a).choose := e.symm ▸ (he b).choose_spec.1
    exact Subtype.ext ((he a).choose_spec.1.unique h)
  have hc := Fintype.card_le_of_injective port hp
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  exact hc.trans (c.ports x k)

theorem variance_bound [Fintype G] [Fintype V] (p : G → Law V) (n : ℕ)
    (out : I → List (S × W) → ℝ) :
    variance (joint p) (fun x => ∑ i, out i (c.run n i x)) ≤
      16 * ∑ i, variance (joint p) (fun x => out i (c.run n i x)) :=
  variance_sum p (c.reads n out) (c.two n)

end Circuit

namespace Gates

open Classical

variable {G I : Type*} [DecidableEq G]

def gate (x : G → Bool) (u : G × Bool) := (u.1, xor (x u.1) u.2)

omit [DecidableEq G] in
theorem gate_involutive (x : G → Bool) : Involutive (gate x) := by
  rintro ⟨i,a⟩
  cases h : x i <;> cases a <;> simp [gate,h]

variable (link : Equiv.Perm (G × Bool)) (s : I ↪ (G × Bool))

noncomputable def follow (x : G → Bool) (u : G × Bool) : Option (G × Bool) :=
  let v := link (gate x u)
  if v ∈ Set.range s then none else some v

/-- At a cut, an input port is an independent inlet. The signal records the
gate value, so the final output port is recoverable even at an immediate exit. -/
noncomputable def circuit : Circuit G Bool I (G × Bool) Bool where
  start := s
  separate := s.injective
  gates _ u := {u.1}
  pair _ i := {(i,true),(i,false)}
  ports i := by simp
  cover := by
    rintro _ ⟨k,a⟩ i hi
    obtain rfl := mem_singleton.mp hi
    cases a <;> simp
  signal x u := x u.1
  step := follow link s
  localize := by
    intro x u i hi a
    have he : u.1 ≠ i := Ne.symm (mt mem_singleton.mpr hi)
    simp [follow,gate,update_of_ne he]
  origin := by
    intro x u i
    unfold follow
    dsimp
    split
    · simp
    next hn =>
      exact fun he => hn ⟨i,(Option.some.inj he).symm⟩
  incoming := by
    intro x u v w hu hv
    have get : ∀ z, follow link s x z = some w → link (gate x z) = w := by
      intro z h
      unfold follow at h
      dsimp at h
      split at h
      · contradiction
      exact Option.some.inj h
    exact (gate_involutive x).injective (link.injective ((get _ hu).trans (get _ hv).symm))

variable [Fintype G] [Fintype I]

noncomputable def trace (i : I) (x : G → Bool) :=
  (circuit link s).run (Fintype.card (G × Bool)) i x

theorem variance_gate (p : G → Law Bool) (out : I → List ((G × Bool) × Bool) → ℝ) :
    variance (joint p) (fun x => ∑ i, out i (trace link s i x)) ≤
      16 * ∑ i, variance (joint p) (fun x => out i (trace link s i x)) :=
  (circuit link s).variance_bound p _ out

end Gates

end Readers
end Toth
