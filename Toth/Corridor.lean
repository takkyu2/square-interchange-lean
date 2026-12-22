module

public import Toth.Trim
public import Toth.Excursion

/-! Shorten an itinerary without losing a designated vertex. Count the requests and the retained observations separately. -/

@[expose] public section
noncomputable section
open Classical Function Set
namespace Toth
namespace Corridor

open Wiring.Ear
variable {A : Type*} {B : Type*} {P H W : A → Prop} {x y z q : A}
  {l m u v t w e : List A} {a b c : List (A × A)}
  {i j k n : ℕ} {f g : A → A → Prop}


def score (W : A → Prop) (l : List A) := (l.filter (fun x => decide (W x))).length

@[simp] theorem score_nil (W : A → Prop) : score W [] = 0 := rfl

@[simp] theorem score_append (W : A → Prop) (l m : List A) :
    score W (l ++ m) = score W l + score W m := by simp [score]

theorem score_cons (W : A → Prop) (x : A) (m : List A) :
    score W (x::m) = score W m + if W x then 1 else 0 := by
  by_cases h : W x <;> simp [score,h]

theorem score_zero (k : Free H l) : score H l = 0 := by
  have t : l.filter (fun x => decide (H x)) = [] :=
    List.filter_eq_nil_iff.mpr fun x a => by simpa using k x a
  exact congrArg List.length t

theorem score_bound [DecidableEq A] (d : l.Nodup) (S : Finset A)
    (h : ∀ x ∈ l, W x → x ∈ S) : score W l ≤ S.card := by
  unfold score
  rw [← List.toFinset_card_of_nodup (d.filter _)]
  apply Finset.card_le_card
  intro x m
  obtain ⟨u,v⟩ := List.mem_filter.mp (List.mem_toFinset.mp m)
  exact h x u (of_decide_eq_true v)

theorem score_weaker (a : ∀ x ∈ l, H x → W x) : score H l ≤ score W l := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    have e := ih (fun y d => a y (List.mem_cons_of_mem _ d))
    rw [score_cons,score_cons]
    exact Nat.add_le_add e (by have := a x (by simp); split_ifs <;> first | decide | tauto)

inductive Fold (H P : A → Prop) : List A → List A → List (A × A) → Prop
  | pass {l : List A} : Free H l → Fold H P l l []
  | bypass {x y : A} {l : List A} :
      H x → H y → Free P (y::l) → Fold H P (x::l ++ [y]) [x] [(x,y)]
  | single {x : A} : H x → Fold H P [x] [x] [(x,x)]
  | join {u v l m : List A} {a b : List (A × A)} :
      Fold H P u v a → Fold H P l m b → Fold H P (u ++ l) (v ++ m) (a ++ b)

namespace Fold

theorem sub (d : Fold H P u v a) : v.Sublist u := by
  induction d with
  | pass | single => exact .refl _
  | bypass => exact .cons_cons _ (List.nil_sublist _)
  | join _ _ e t => exact e.append t

theorem input (d : Fold H P u v a) : (a.map Prod.fst).Sublist u := by
  induction d with
  | pass => exact List.nil_sublist _
  | single => exact .refl _
  | bypass => exact .cons_cons _ (List.nil_sublist _)
  | join _ _ e t => rw [List.map_append];exact e.append t

theorem output (d : Fold H P u v a) : (a.map Prod.snd).Sublist u := by
  induction d with
  | pass => exact List.nil_sublist _
  | single => exact .refl _
  | bypass => exact List.sublist_append_right ..
  | join _ _ e t => rw [List.map_append];exact e.append t

theorem endpoints (d : Fold H P u v a) : ∀ t ∈ a, H t.1 ∧ H t.2 := by
  induction d with
  | pass => simp
  | single h => simpa using h
  | bypass h j _ => simp [h,j]
  | join _ _ e t => exact fun _ b => (List.mem_append.mp b).elim (e _) (t _)

theorem retains (d : Fold H P u v a) : ∀ x ∈ u, P x → x ∈ v := by
  induction d with
  | pass | single => exact fun _ b _ => b
  | @bypass x y l _ _ t =>
    intro z b j
    rcases List.mem_append.mp b with m|m
    · exact List.mem_singleton.mpr ((List.mem_cons.mp m).resolve_right
        fun u => t _ (List.mem_cons_of_mem _ u) j)
    exact (t _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp m))) j).elim
  | join _ _ e t =>
    exact fun _ b p => List.mem_append.mpr ((List.mem_append.mp b).imp (fun h => e _ h p) (fun h => t _ h p))

end Fold

theorem free_append : Free P (u ++ v) ↔ Free P u ∧ Free P v := by
  simp only [Free,List.mem_append,or_imp,forall_and]

theorem free_cons : Free P (x::u) ↔ ¬P x ∧ Free P u := by
  simp [Free]

theorem squeeze (k : Free P l) (H : A → Prop) :
    ∃ v a, Fold H P l v a ∧ a.length ≤ 1 := by
  by_cases c : Free H l
  · exact ⟨l,[],.pass c,by simp⟩
  obtain ⟨u,x,r,rfl,f,h⟩ := front (show ∃ x ∈ l, H x by simpa [Free] using c)
  by_cases t : Free H r
  · exact ⟨_,_,Fold.join (.pass f) ((Fold.single h).join (.pass t)),by simp⟩
  obtain ⟨m,y,v,rfl,j,g⟩ := back (show ∃ x ∈ r, H x by simpa [Free] using t)
  have e := free_append.mp (free_cons.mp (free_append.mp k).2).2
  have d := Fold.bypass (l := m) h j (free_cons.mpr ⟨(free_cons.mp e.2).1,e.1⟩)
  have a := (Fold.pass (P := P) f).join (d.join (.pass g))
  rw [List.append_assoc (x::m) [y] v,List.singleton_append,List.cons_append] at a
  exact ⟨_,_,a,by simp⟩

@[elab_as_elim] theorem shorter {motive : List A → Prop} (l : List A)
    (step : ∀ u, (∀ v : List A, v.length < u.length → motive v) → motive u) : motive l := by
  apply step
  intro v t
  exact shorter v step
termination_by l.length

theorem heavy (H W : A → Prop) (k : ∀ x, H x → ¬W x) (l : List A) :
    ∃ p q r, l = p ++ q ++ r ∧ Free H q ∧ score W l ≤ (score H l + 1) * score W q := by
  induction l using shorter with
  | _ l ih =>
  by_cases c : Free H l
  · exact ⟨[],l,[],by simp,c,by simp [score_zero c]⟩
  obtain ⟨u,x,r,rfl,f,h⟩ := front (show ∃ x ∈ l, H x by simpa [Free] using c)
  obtain ⟨p,q,t,z,b,w⟩ := ih r (by simp; omega)
  have e : score W (u ++ x::r) = score W u + score W r := by
    rw [score_append,score_cons,ite_eq_right (k _ h),Nat.add_zero]
  have j : score H (u ++ x::r) = score H r + 1 := by
    rw [score_append,score_cons,ite_eq_left h,score_zero f,Nat.zero_add]
  rcases le_total (score W u) (score W q) with a|a
  · refine ⟨u ++ x::p,q,t,by simp [z],b,?_⟩
    rw [e,j,Nat.add_mul,one_mul]
    omega
  refine ⟨[],u,x::r,by simp,f,?_⟩
  rw [e,j,Nat.add_mul,one_mul]
  have := w.trans (Nat.mul_le_mul_left _ a)
  omega

theorem short_block (H W : A → Prop) (k : ∀ x, H x → ¬W x) (u : Free P l) :
    ∃ v a, Fold H P l v a ∧ a.length ≤ 2 ∧ score W l ≤ (score H l + 1) * score W v := by
  obtain ⟨p,q,r,rfl,f,e⟩ := heavy H W k l
  obtain ⟨b,d⟩ := free_append.mp u
  obtain ⟨v,a,j,t⟩ := squeeze (free_append.mp b).1 H
  obtain ⟨w,c,i,h⟩ := squeeze d H
  refine ⟨_,_,(j.join (.pass f)).join i,by simp;omega,e.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [score_append,score_append]
  omega

theorem compress (H P W : A → Prop) (k : ∀ x, H x → ¬W x) (d : ∀ x, P x → ¬H x)
    (l : List A) :
    ∃ v a, Fold H P l v a ∧ a.length ≤ 2 * (score P l + 1) ∧
      score W l ≤ (score H l + 1) * score W v := by
  induction l using shorter with
  | _ l ih =>
  by_cases c : Free P l
  · obtain ⟨v,a,g,m,h⟩ := short_block H W k c
    exact ⟨_,_,g,by omega,h⟩
  obtain ⟨u,x,r,rfl,f,h⟩ := front (show ∃ x ∈ l, P x by simpa [Free] using c)
  obtain ⟨v,a,g,m,e⟩ := short_block H W k f
  obtain ⟨w,b,j,q,t⟩ := ih r (by simp;omega)
  have z : Free H [x] := by simp [Free,d _ h]
  refine ⟨_,_,g.join ((Fold.pass z).join j),?_,?_⟩
  · simp only [List.length_append,List.length_nil,score_append,score_cons P x r,ite_eq_left h]
    omega
  rw [show u ++ x::r = u ++ ([x] ++ r) by rfl]
  simp only [score_append]
  rw [Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add (e.trans (Nat.mul_le_mul_right _ (by omega)))
    (Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) (t.trans (Nat.mul_le_mul_right _ (by omega))))

end Corridor
end Toth
