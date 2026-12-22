module

public import Toth.Pace
public import Toth.Exchange

/-! The time-zero cost of a word, including bounds on both outer fragments of a fast crossing. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Trace
namespace Pace

open Real Function

open Wiring

variable {A D B : Type*} {region : A → Finset Site} {i : A} {p q : List A}
    {l u v : List Point} {k : ℕ}

inductive Visits (region : A → Finset Site) : List A → List Point → Prop
  | nil : Visits region [] []
  | cons {i : A} {p : List A} {u v : List Point} : u ≠ [] →
      (∀ z ∈ u, z.1 ∈ region i) → Visits region p v → Visits region (i::p) (u ++ v)

theorem Visits.split (h : Visits region (p ++ q) l) :
    ∃ u v, l = u ++ v ∧ Visits region p u ∧ Visits region q v := by
  induction p generalizing l with
  | nil => exact ⟨_,_,rfl,.nil,h⟩
  | cons i p ih =>
    cases h with
    | @cons _ _ u _ n m h =>
      obtain ⟨a,b,rfl,hp,hq⟩ := ih h
      exact ⟨u++a,b,(List.append_assoc ..).symm,.cons n m hp,hq⟩

theorem Visits.atLetter (h : Visits region (p ++ i :: q) l) :
    ∃ u x v, l = u ++ x ++ v ∧ Visits region p u ∧ Visits region q v ∧
      x ≠ [] ∧ ∀ z ∈ x, z.1 ∈ region i := by
  obtain ⟨u,_,rfl,hp,hq⟩ := h.split
  cases hq with
  | @cons _ _ x v n m h' =>
    exact ⟨u,x,v,(List.append_assoc ..).symm,hp,h',n,m⟩

theorem Visits.nonempty (h : Visits region p l) (m : i ∈ p) : ∃ z ∈ l, z.1 ∈ region i := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem m
  obtain ⟨u,x,v,rfl,_,_,n,e⟩ := h.atLetter
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ n
  exact ⟨z,by simp [hz],e z hz⟩

theorem Visits.length (h : Visits region p l) : p.length ≤ l.length := by
  induction h with
  | nil => exact le_rfl
  | @cons i p u v n _ _ ih =>
    rw [List.length_cons,List.length_append]
    have := List.length_pos_iff.mpr n
    omega

theorem laps_eq (l : List Point) :
    laps l = (l.filter (fun x => decide (timeZero x))).length := by
  induction l with
  | nil => simp [laps]
  | cons x l ih =>
    unfold laps at *
    by_cases h : timeZero x <;> simp [charge,h,ih,Nat.add_comm]

theorem residents (d : l.Nodup) {W : Finset Site} (h : ∀ x ∈ l, x.1 ∈ W) :
    laps l ≤ W.card := by
  rw [laps_eq,← List.toFinset_card_of_nodup (d.filter _)]
  apply le_trans _ (Finset.card_image_le (f := base) (s := W))
  apply Finset.card_le_card
  intro x hx
  obtain ⟨i,t⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
  exact Finset.mem_image.mpr ⟨x.1,h x i,(eq_base (of_decide_eq_true t)).symm⟩

theorem Visits.cost (h : Visits region p l) (d : l.Nodup) (e : ∀ i, (region i).card ≤ k) :
    laps l ≤ p.length * k := by
  induction h with
  | nil => simp [laps]
  | cons _ m _ ih =>
    obtain ⟨a,b,_⟩ := List.nodup_append'.mp d
    rw [List.length_cons,Nat.succ_mul,add_comm _ k]
    simpa only [laps,List.map_append,List.sum_append] using
      Nat.add_le_add ((residents a m).trans (e _)) (ih b)

variable {cell : A → D} {keep : A → Bool} {a b c d : Wiring.Path A B}
    {w : List Point}

theorem total_after (h : Exchange cell keep a b c d)
    (ha : Visits region a.letters l) (hb : Visits region b.letters u)
    (hc : Visits region c.letters v) (hd : Visits region d.letters w)
    (ic : v.Nodup) (id : w.Nodup) (e : ∀ i, (region i).card ≤ k) :
    laps v + laps w ≤ (l.length + u.length)*k := by
  have he := h.perm.length_eq
  rw [List.length_append,List.length_append] at he
  apply (Nat.add_le_add (hc.cost ic e) (hd.cost id e)).trans
  rw [← Nat.add_mul,← he]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add ha.length hb.length)

theorem from_both_ends (h : Exchange cell keep a b c d)
    (hb : Visits region b.letters u)
    (hc : Visits region c.letters v) (hd : Visits region d.letters w)
    (ic : v.Nodup) (id : w.Nodup) (e : ∀ i, (region i).card ≤ k)
    (same : ∀ i j, cell i = cell j → region i = region j) :
    ∃ i ∈ a.letters, ∃ t z v' w' x y, v = t ++ x ++ v' ∧ w = w' ++ y ++ z ∧
      x ≠ [] ∧ y ≠ [] ∧ (∀ q ∈ x, q.1 ∈ region i) ∧ (∀ q ∈ y, q.1 ∈ region i) ∧
      laps w' + laps v' ≤ u.length*k := by
  obtain ⟨p,i,r,q,j,s,he,hg,f,rfl,rfl⟩ := h
  rw [hg] at hb
  obtain ⟨t,x,suf,rfl,_,hs,nx,mx⟩ := Visits.atLetter (p := p) (i := i) (q := s) hc
  obtain ⟨pre,y,z,rfl,hq,_,ny,my⟩ := Visits.atLetter (p := q) (i := j) (q := r) hd
  refine ⟨i,by simp [he],t,z,suf,pre,x,y,rfl,rfl,nx,ny,mx,?_,?_⟩
  · rwa [same _ _ f.2.2.unit]
  have t₁ := (List.nodup_append'.mp (List.nodup_append'.mp id).1).1
  have t₂ := (List.nodup_append'.mp ic).2.1
  apply (Nat.add_le_add (hq.cost t₁ e) (hs.cost t₂ e)).trans
  rw [← Nat.add_mul]
  have := hb.length
  rw [List.length_append,List.length_cons] at this
  exact Nat.mul_le_mul_right _ (by omega)

end Pace
end Trace
end Toth
