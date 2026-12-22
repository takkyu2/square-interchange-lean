module

public import Toth.Expose
public import Toth.Sewn

/-! Separate the first arrival to retain and the last departure. The two remaining exterior tails are disjoint. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Wiring

namespace Ear

variable {A U B : Type*} {cell : A → U} {v : U → Bool} {x y z : A}
  {p q r s l m e w u a d : List A} {H : A → Prop} {f g : A → A ⊕ B} {t : A ⊕ B}
variable {J : List (Job A)} {j : Job A}

variable {P Q R S : Path A B} {t₁ t₂ : B} {h : A → A ⊕ B}
  {keep : A → Bool} {i i' : A ⊕ B}

def Last (H : A → Prop) (p : List A) := ∃ j x, p = j ++ [x] ∧ H x

def Away (H : A → Prop) (p : List A) := ∀ j x, p = j ++ [x] → ¬H x

theorem away_single (k : Free H p) : Away H p := fun _ _ eq => k _ (by simp [eq])

theorem suffix_eq (e : p ++ [x] = q ++ [y]) : x = y := by
  have t := congrArg List.reverse e
  simp only [List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append] at t
  exact (List.cons.inj t).1

theorem away_append (k : Away H q) (a : q ≠ []) : Away H (p ++ q) := by
  intro t x m
  cases h : q.reverse with
  | nil => exact (a (List.reverse_eq_nil_iff.mp h)).elim
  | cons y w =>
    have e : q = w.reverse ++ [y] := by simpa using congrArg List.reverse h
    rw [e,← List.append_assoc] at m
    obtain rfl := suffix_eq m
    exact k _ _ e

theorem Spine.away (k : Spine cell v H p q e J) (h : Invisible cell v H) : Away H p := by
  induction k with
  | nil => simp [Away]
  | @skip x p q e J _ f _ ih =>
    by_cases a : p = []
    · rw [a];exact away_single (by simp [Free,f])
    exact away_append (p := [x]) ih a
  | @safe x w p q e J _ _ c _ _ ih =>
    by_cases a : p = []
    · rw [a,List.append_nil];exact away_single c
    exact away_append ih a
  | @mark j p q e J b _ _ ih =>
    by_cases a : p = []
    · rw [a,List.append_nil]
      intro l y eq
      have t : (j.start::j.mid) ++ [j.last] = l ++ [y] := eq
      obtain rfl : j.last = y := suffix_eq t
      exact fun k => Bool.false_ne_true ((h _ k).symm.trans (b.2.1 ▸ b.1))
    exact away_append ih a

structure Trim (H : A → Prop) (P : Path A B) (p : List A) (x : A) (r : List A) : Prop where
  away : Away H p
  atHead : H x
  clear : Free H r
  split : ∃ l, P.letters = p ++ (x::l) ++ r ∧ Last H (x::l)

theorem trim (a : P.letters = p ++ x::w) (k : H x) (b : Away H p) :
    ∃ r, Trim H P p x r ∧ r.Sublist w := by
  by_cases m : ∃ y ∈ w, H y
  · obtain ⟨l,z,r,rfl,i,e⟩ := back m
    exact ⟨_,⟨b,k,e,l++[z],by simp [a],x::l,z,rfl,i⟩,by
      exact (List.sublist_cons_of_sublist _ (List.Sublist.refl _)).trans (List.sublist_append_right ..)⟩
  have d : Free H w := fun y l e => m ⟨_,l,e⟩
  exact ⟨w,⟨b,k,d,[],by simp [a],[],x,rfl,k⟩,.refl _⟩

def tip (P : Path A B) (r : List A) := source r (.inr P.terminal)

theorem Trim.ends (k : Trim H P p x r) :
    ∃ l y, P.letters = l ++ y::r ∧ H y := by
  obtain ⟨w,a,l,y,e,u⟩ := k.split
  exact ⟨p++l,y,by rw [a,e];simp,u⟩

theorem Trim.begins (k : Trim H P p x r) : ∃ l, P.letters = p ++ x::l := by
  obtain ⟨w,a,_⟩ := k.split
  exact ⟨w++r,by rw [a,List.append_assoc]; rfl⟩

theorem Trim.foot (k : Trim H P p x r) (a : Follows f P) : Links f r (.inr P.terminal) := by
  obtain ⟨l,y,t,_⟩ := k.ends
  unfold Follows at a
  rw [t,links_split] at a
  exact a.2.2

theorem Trim.different (k : Trim H P p x r) (l : Trim H Q q y s)
    (a : Follows f P) (b : Follows f Q) (n : P.terminal ≠ Q.terminal) : tip P r ≠ tip Q s :=
  fun e => n (Path.mk.inj (Follows.unique (a := ⟨r,_⟩) (b := ⟨s,_⟩) (k.foot a) (l.foot b) e)).2

theorem Trim.head_mem (k : Trim H P p x r) : x ∈ P.letters := by
  obtain ⟨u,r'⟩ := k.begins
  simp [r']

theorem Trim.left (k : Trim H P p x r) (a : Follows f P) : Links f p (.inl x) := by
  obtain ⟨u,r⟩ := k.begins
  unfold Follows at a
  rw [r] at a
  exact (links_split.mp a).1

theorem Trim.inlet (k : Trim H P p x r) : Wiring.inlet P = source p (.inl x : A ⊕ B) := by
  obtain ⟨u,r⟩ := k.begins
  rw [Wiring.inlet,r,source_append]
  rfl

theorem Trim.disjoint (k : Trim H P p x r) (n : P.letters.Nodup) : p.Disjoint r := by
  obtain ⟨w,a,_⟩ := k.split
  rw [a] at n
  exact List.disjoint_left.mpr fun _ m => List.disjoint_left.mp (List.nodup_append'.mp n).2.2
    (List.mem_append_left _ m)

theorem Trim.sub (k : Trim H P p x r) : p.Sublist P.letters ∧ r.Sublist P.letters := by
  obtain ⟨w,a,_⟩ := k.split
  rw [a]
  exact ⟨(List.sublist_append_left ..).trans (List.sublist_append_left ..),List.sublist_append_right ..⟩

theorem Trim.pair (k : Trim H P p x r) (l : Trim H Q q y s) (a : Follows f P)
    (b : Follows f Q) (n : P.terminal ≠ Q.terminal) : x ≠ y :=
  fun e => List.disjoint_left.mp (a.disjoint b n) k.head_mem (e.symm ▸ l.head_mem)

theorem trim_first (m : ¬Free H P.letters) :
    ∃ p x r, Trim H P p x r ∧ Free H p := by
  have e : ∃ x ∈ P.letters, H x := by simpa [Free] using m
  obtain ⟨p,x,r,a,c,k⟩ := front e
  obtain ⟨r,t,_⟩ := trim a k (away_single c)
  exact ⟨_,_,_,t,c⟩


end Ear
end Wiring
end Toth
