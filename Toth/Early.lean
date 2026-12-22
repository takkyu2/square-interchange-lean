module

public import Toth.Rim

/-! First common arrival occurs before any surviving unit misses the outer square. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Planar

open Wiring

variable {A C : Type*} {cell : A → C} {S : C → Set Site} {keep : A → Bool}
  {r n : ℕ} {p q l t e m z v : List A} {a b : A} {x y : Site} {H : Set Site}

def Clear (cell : A → C) (p m : List A) : Prop :=
  ∀ u ∈ p.map cell, u ∉ m.map cell

theorem skipped (h : Pivot cell p a t q b v) (k : Erases cell (p ++ a :: t) e) :
    ∃ l z, e = l ++ a :: z ∧ Clear cell l (q ++ b :: v) := by
  generalize f : p ++ a :: t = c at k
  induction k generalizing p a t with
  | nil => simp at f
  | @step i w u d hb ht _ ih =>
    cases h with
    | hit =>
      obtain rfl := (List.cons.inj f).1
      exact ⟨[],_,rfl,by simp [Clear]⟩
    | @skip j a b w' p' t' _ _ hb' hl hr g =>
      have heq := (List.cons.inj f).1
      subst j
      rw [List.append_assoc] at f
      obtain ⟨l,z,rfl,k⟩ := ih g (last_unique f hb' hb hl ht).2
      refine ⟨i::l,z,rfl,?_⟩
      intro u h
      rcases List.mem_cons.mp h with rfl|m
      · exact hr
      exact k _ m

theorem Thread.cut (h : Thread cell S H (p ++ a :: t) x y) :
    ∃ b ∈ S (cell a), Thread cell S H p x b := by
  induction p generalizing x with
  | nil =>
    cases h with
    | cons g i _ _ => exact ⟨_,i,.done g⟩
  | cons z p ih =>
    cases h with
    | cons g i j k =>
      obtain ⟨b,hb,f⟩ := ih k
      exact ⟨b,hb,.cons g i j f⟩

theorem Clear.disjoint (h : Clear cell l m) (r : Partitioned S) :
    Disjoint (touched cell S l) (touched cell S m) := by
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨u,hu,zu⟩ ⟨v,hv,zv⟩
  exact h u hu ((r u v z zu zv).symm ▸ hv)

def Early (cell : A → C) (S : C → Set Site) (p q : List A) (n : ℕ) : Prop :=
  ∃ e, Erases cell p e ∧ ¬ Clear cell e q ∧
    ∀ l a t, e = l ++ a :: t → Clear cell l q → ∃ u ∈ S (cell a), u ∈ square n

theorem Early.exists_pivot (h : Early cell S p q n) : Contact cell p q := by
  obtain ⟨_,e,w,_⟩ := h
  unfold Clear at w
  push Not at w
  obtain ⟨u,h,k⟩ := w
  exact e.contact u h k

theorem Early.before (h : Early cell S (p ++ a :: t) (q ++ b :: v) n)
    (k : Pivot cell p a t q b v) :
    ∃ l z, Erases cell (p ++ a :: t) (l ++ a :: z) ∧
      ∀ i ∈ a :: l, ∃ u ∈ S (cell i), u ∈ square n := by
  obtain ⟨e,f,_,s⟩ := h
  obtain ⟨l,z,rfl,g⟩ := skipped k f
  refine ⟨l,z,f,?_⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl|h
  · exact s _ _ _ rfl g
  obtain ⟨l',t',rfl⟩ := List.append_of_mem h
  apply s l' i (t' ++ a :: z) (by simp)
  exact fun u hu => g u (by simp [hu])

/-- Uniform in the hidden parts, provided they lie in the inner square. -/
theorem shielded (h : Thread cell S ∅ p x y)
    (f : Rim (touched cell S q) r n) (net : Network S) (part : Partitioned S)
    (e : x ∈ square r) (t : y ∉ square n)
    (hf : ∀ i ∈ p, keep i = false → S (cell i) ⊆ square r)
    (hg : ∀ i ∈ q, keep i = false → S (cell i) ⊆ square r) :
    Early cell S (p.filter keep) (q.filter keep) n := by
  obtain ⟨w,hw⟩ := erases_exists cell (p.filter keep)
  have a := (h.hide net (empty_subset _) hf).erase hw
  have j {l : List A} {b : Site} (hl : Thread cell S (square r) l x b)
      (k : Clear cell l (q.filter keep)) : b ∈ square n := by
    by_contra out
    let V := insert b ((square r : Set Site) ∪ touched cell S l)
    have g := hl.walk net (V := V) (fun _ hz => .inr (.inl hz))
      (fun _ hz => .inr (.inr hz)) (.inr (.inl e)) (.inl rfl)
    obtain ⟨z,⟨⟨hz,hn⟩,hr⟩,u⟩ := f.blocks e out g
    rcases u with rfl|s|s
    · contradiction
    · contradiction
    exact Set.disjoint_left.mp (k.disjoint part) s (retained hg hz hr)
  refine ⟨w,hw,fun h => t (j a h),?_⟩
  rintro l i t rfl k
  obtain ⟨b,hb,d⟩ := a.cut
  exact ⟨b,hb,j d k⟩

end Planar
end Toth
