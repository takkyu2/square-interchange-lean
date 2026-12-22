module

public import Toth.Recipe
public import Toth.Script

/-! A finite list of slots ordered across layers. Each insertion is at a named predecessor or at the first position. -/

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
variable {J : Block s → Type} {F : Finset Edge}
  {D : (i : Block s) → J i → Set unitInterval} {u v : File F J}
  {b : ℝ} {r h : ℕ} {W : List (Sigma J)} {a : Sigma J} {e : F}

def line (u : File F J) (a : Sigma J) : List Pin :=
  ((u a.1).2 a.2).map (Prod.mk a.1.val)

def weave (u : File F J) (W : List (Sigma J)) := W.flatMap (line u)

def Small (u : File F J) (n : ℕ) :=
  (∀ i e, (u i).1 e ≤ n) ∧ ∀ a, (line u a).length ≤ n

def Credit (D : (i : Block s) → J i → Set unitInterval) (b : ℝ) (n : ℕ) :=
  ∀ i j, 0 < mass s (D i j) ∧ (n:ℝ)*n ≤ b * mass s (D i j)

structure Next (D : (i : Block s) → J i → Set unitInterval) (b : ℝ)
    (u v : File F J) (e : F) (a : Sigma J) : Prop where
  paid : Plant D b u v (a.1,e)
  op : Adds (u a.1) (v a.1) e a.2

def slotAdd (u : File F J) (a : Sigma J) (e : F) (p : ℕ) : File F J :=
  Function.update u a.1 (Named.add (u a.1) e a.2 p)

theorem Credit.place (c : Credit D b n) (t : Named.Valid u) (k : Small u h) (d : h < n)
    (e : F) (a : Sigma J) (p : ℕ) (l : p ≤ ((u a.1).2 a.2).length) :
    Next D b u (slotAdd u a e p) e a := by
  have r : Adds (u a.1) (slotAdd u a e p a.1) e a.2 := by
    rw [slotAdd,Function.update_self]
    exact ⟨t _,p,l,rfl⟩
  refine ⟨⟨t,fun i q => ?_,a.2,r,(c _ _).1,le_trans ?_ (c _ _).2⟩,r⟩
  · simp [slotAdd,q]
  have x : (u a.1).1 e + 1 ≤ n := Nat.succ_le_of_lt ((k.1 _ _).trans_lt d)
  have y : lens (u a.1) a.2 + 1 ≤ n := by
    have f := (k.2 a).trans_lt d
    simpa [line,lens] using f
  exact mul_le_mul (by exact_mod_cast x) (by exact_mod_cast y) (by positivity) (by positivity)

theorem Next.other (k : Next D b u v e a) {z : Sigma J} (h : z ≠ a) : line v z = line u z := by
  by_cases l : z.1 = a.1
  · rcases z with ⟨i,z⟩
    rcases a with ⟨j,a⟩
    change i = j at l
    subst j
    have g : z ≠ a := by rintro rfl;exact h rfl
    simp only [line,k.op.stable g]
  rw [line,line,k.paid.untouched z.1 l]

theorem Next.same (k : Next D b u v e a) (l : a ∉ W) : weave v W = weave u W := by
  unfold weave
  induction W with
  | nil => rfl
  | cons i W ih =>
    simp only [List.mem_cons,not_or] at l
    rw [List.flatMap_cons,List.flatMap_cons,k.other (Ne.symm l.1),ih l.2]

theorem Next.small (k : Next D b u v e a) (l : Small u h) : Small v (h+1) := by
  constructor
  · intro i f
    by_cases m : i = a.1
    · subst i
      by_cases q : f = e
      · subst f; rw [k.op.count];exact Nat.add_le_add_right (l.1 _ _) _
      rw [k.op.other q]; exact (l.1 _ _).trans (Nat.le_succ _)
    rw [← k.paid.untouched _ m]
    exact (l.1 _ _).trans (Nat.le_succ _)
  intro z
  by_cases q : z = a
  · subst z
    have x := k.op.len
    have y := l.2 a
    simp only [line,List.length_map] at y ⊢
    exact x.le.trans (Nat.add_le_add_right y 1)
  rw [k.other q]; exact (l.2 _).trans (Nat.le_succ _)

theorem Next.same_filter (k : Next D b u v e a) (f : Tick → Bool)
    (y : ∀ j, f (e.val,j) = false) (z : Sigma J) :
    ((v z.1).2 z.2).filter f = ((u z.1).2 z.2).filter f := by
  by_cases q : z = a
  · subst z
    obtain ⟨j,_,l⟩ := k.op.op
    rw [l]
    simp only [Named.add,Function.update_self]
    exact Adds.filter_out j f (y _)
  have g := k.other q
  unfold line at g
  exact congrArg (List.filter f) (List.map_injective_iff.mpr (fun _ _ l => (Prod.mk.inj l).2) g)

def fresh (u : File F J) (a : Sigma J) (e : F) : Pin :=
  (a.1.val,nextName (u a.1) e)

theorem absent (t : Named.Valid u) (e : F) (a : Sigma J) :
    fresh u a e ∉ weave u W := by
  intro m
  obtain ⟨⟨i,j⟩,_,z⟩ := List.mem_flatMap.mp m
  obtain ⟨q,w,f⟩ := List.mem_map.mp z
  obtain ⟨rfl,rfl⟩ : i = a.1 ∧ q = nextName (u a.1) e :=
    ⟨Subtype.ext (Prod.mk.inj f).1,(Prod.mk.inj f).2⟩
  exact (t _).fresh e j w


def Positioned (j : Option Pin) (g : Pin) (l m : List Pin) :=
  match j with
  | none => m = g :: l
  | some a => ∃ p q, l = p ++ a :: q ∧ m = p ++ a :: g :: q

def Present (j : Option Pin) (l : List Pin) :=
  ∀ a, j = some a → a ∈ l

theorem place_line {p : ℕ} (l : p ≤ (line u a).length) :
    line (slotAdd u a e p) a = (line u a).insertIdx p (fresh u a e) := by
  simp only [line,slotAdd,Function.update_self,Named.add,fresh]
  generalize nextName (u a.1) e = y
  unfold line at l
  generalize (u a.1).2 a.2 = L at l ⊢
  induction L generalizing p with
  | nil => simp at l;subst p;rfl
  | cons x L ih =>
    cases p with
    | zero => rfl
    | succ p =>
      simp only [List.map_cons,List.length_cons,Nat.succ_le_succ_iff] at l
      rw [List.insertIdx_succ_cons,List.map_cons,List.map_cons,List.insertIdx_succ_cons,ih l]

theorem insert_pos {p q : List Pin} (g z : Pin) :
    (p ++ g::q).insertIdx (p.length+1) z = p ++ g::z::q := by
  induction p with
  | nil => rfl
  | cons a l ih => rw [List.length_cons,List.cons_append,List.insertIdx_succ_cons,ih];rfl

theorem Credit.plant (c : Credit D b n) (t : Named.Valid u) (k : Small u h) (d : h < n)
    (e : F) (o : W.Nodup) (l : W ≠ []) (a : Present j (weave u W)) :
    ∃ z v, Next D b u v e z ∧ Positioned j (fresh u z e) (weave u W) (weave v W) := by
  cases j with
  | none =>
    cases W with
    | nil => exact (l rfl).elim
    | cons z W =>
      have v := c.place t k d e z 0 (by simp)
      refine ⟨z,_,v,?_⟩
      rw [Positioned,weave,List.flatMap_cons,place_line (by simp),List.insertIdx_zero,
        show List.flatMap (line (slotAdd u z e 0)) W = _ from v.same (List.nodup_cons.mp o).1]
      rfl
  | some p =>
    obtain ⟨z,m,g⟩ := List.mem_flatMap.mp (a p rfl)
    obtain ⟨w,W,rfl⟩ := List.append_of_mem m
    obtain ⟨f,G,hf⟩ := List.append_of_mem g
    have r : f.length+1 ≤ (line u z).length := by simp [hf]
    have v := c.place t k d e z (f.length+1) (by simpa [line] using r)
    have b := List.nodup_append.mp o
    have y : z ∉ w := fun t => b.2.2 _ t z (.head _) rfl
    refine ⟨z,_,v,weave u w ++ f,G ++ weave u W,?_,?_⟩
    · simp [weave,hf]
    have y' := (List.nodup_cons.mp b.2.1).1
    unfold weave
    rw [List.flatMap_append,List.flatMap_cons,place_line r,hf,insert_pos]
    have l₁ := v.same y
    have l₂ := v.same y'
    unfold weave at l₁ l₂
    rw [l₁,l₂]
    simp


end Cue
end Room
end Trace
end Toth
