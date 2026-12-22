module

public import Toth.Planar
public import Toth.Exchange

/-! Passage from a word of visits to connected sets, also after deletion and chronological erasure. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Planar

open Wiring

variable {A U B : Type*} {cell : A → U} {keep : A → Bool}
  {H J V : Set Site} {a b x y : Site} {S : U → Set Site} {u : U} {l p q e : List A}

/-- A gap consists of a single step, or may travel via the hidden region. -/
def Gap (H : Set Site) (a b : Site) : Prop :=
  ∀ V : Set Site, H ⊆ V → a ∈ V → b ∈ V → Walk V a b

theorem adjacent (H : Set Site) (h : span a b ≤ 1) : Gap H a b :=
  fun _ _ ha hb => .more (.stay ha) h hb

theorem Gap.mono (g : Gap H a b) (h : H ⊆ J) : Gap J a b :=
  fun _ e => g _ (h.trans e)

def Network (S : U → Set Site) : Prop :=
  ∀ u, ∀ x ∈ S u, ∀ y ∈ S u, Walk (S u) x y

inductive Thread (cell : A → U) (S : U → Set Site) (H : Set Site) :
    List A → Site → Site → Prop
  | done {a b : Site} : Gap H a b → Thread cell S H [] a b
  | cons {a x : Site} {z : A} {y : Site} {l : List A} {b : Site} : Gap H a x → x ∈ S (cell z) → y ∈ S (cell z) →
      Thread cell S H l y b → Thread cell S H (z :: l) a b

theorem Thread.suffix (h : Thread cell S H (p ++ q) a b) (hp : Block cell u p) :
    ∃ y ∈ S u, Thread cell S H q y b := by
  obtain ⟨z,w,eq,rfl⟩ := hp
  rw [List.reverse_eq_iff.mp eq,List.reverse_cons,List.append_assoc] at h
  generalize hw : w.reverse = v at h
  clear hw
  induction v generalizing a with
  | nil =>
    cases h with
    | cons _ _ hy k => exact ⟨_,hy,k⟩
  | cons _ _ ih =>
    cases h with
    | cons _ _ _ t => exact ih t

theorem Thread.erase (h : Thread cell S H l a b) (he : Erases cell l e) :
    Thread cell S H e a b := by
  induction he generalizing a with
  | nil => exact h
  | step hb _ _ ih =>
    obtain ⟨y,hy,k⟩ := h.suffix hb
    cases h with
    | cons g hx _ _ => exact .cons g hx hy (ih k)

theorem Thread.extend (h : Thread cell S H l a b) (g : Gap H x a) (ha : a ∈ H) :
    Thread cell S H l x b := by
  cases h with
  | done f => exact .done (fun _ e hx hb => (g _ e hx (e ha)).join (f _ e (e ha) hb))
  | cons f i j t =>
    exact .cons (fun _ e hx hb => (g _ e hx (e ha)).join (f _ e (e ha) hb)) i j t

theorem Thread.hide (h : Thread cell S H l a b) (n : Network S)
    (hh : H ⊆ J) (hm : ∀ z ∈ l, keep z = false → S (cell z) ⊆ J) :
    Thread cell S J (l.filter keep) a b := by
  induction h with
  | done g => exact .done (g.mono hh)
  | @cons a x z y l b g i j t ih =>
    have k := ih (fun z hz => hm z (List.mem_cons_of_mem _ hz))
    cases e : keep z with
    | true => simpa [e] using Thread.cons (g.mono hh) i j k
    | false =>
      have m := hm z (by simp) e
      rw [List.filter_cons_of_neg (by simp [e])]
      apply k.extend _ (m j)
      exact fun _ d ha _ => (g _ (hh.trans d) ha (d (m i))).join
        ((n _ _ i _ j).mono (m.trans d))

def touched (cell : A → U) (S : U → Set Site) (l : List A) : Set Site :=
  {p | ∃ u ∈ l.map cell, p ∈ S u}

theorem Thread.walk (h : Thread cell S H l a b) (n : Network S)
    (hh : H ⊆ V) (cover : touched cell S l ⊆ V) (ha : a ∈ V) (hb : b ∈ V) :
    Walk V a b := by
  induction h with
  | done g => exact g _ hh ha hb
  | @cons a x z y l b g i j t ih =>
    have c : S (cell z) ⊆ V := fun _ h => cover ⟨_,by simp,h⟩
    have d : touched cell S l ⊆ V := by
      rintro p ⟨u,hu,m⟩
      exact cover ⟨u,by simp [hu],m⟩
    exact ((g _ hh ha (c i)).join ((n _ _ i _ j).mono c)).join (ih d (c j) hb)


theorem touched_erase (he : Erases cell l e) :
    touched cell S e ⊆ touched cell S l := by
  rintro z ⟨u,hu,hz⟩
  refine ⟨u,?_,hz⟩
  clear hz
  induction he with
  | nil => exact hu
  | step _ _ _ ih =>
    rcases List.mem_cons.mp hu with h|k
    · simp [h]
    simp [ih k]

theorem touched_filter : touched cell S (l.filter keep) ⊆ touched cell S l := by
  rintro z ⟨u,m,k⟩
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
  exact ⟨_,List.mem_map.mpr ⟨v,(List.mem_filter.mp hv).1,rfl⟩,k⟩

def Partitioned (S : U → Set Site) : Prop :=
  ∀ u v, ∀ x ∈ S u, x ∈ S v → u = v

/-- It suffices that the crossing is forced outside both hidden regions.
The original entrance and exit may be included among the hidden sites. -/
theorem Thread.forced (h : Thread cell S H p a b) (k : Thread cell S J q x y)
    (n : Network S) (r : Partitioned S)
    (ha : a ∈ H) (hb : b ∈ H) (hx : x ∈ J) (hy : y ∈ J)
    (sep : ∀ D ⊆ touched cell S p, Walk (H ∪ D) a b →
      Walk (J ∪ touched cell S q) x y → ∃ z ∈ D, z ∈ touched cell S q) :
    Contact cell p q := by
  obtain ⟨e,he⟩ := erases_exists cell p
  obtain ⟨z,⟨u,hu,zu⟩,v,hv,zv⟩ := sep _ (touched_erase he)
    ((h.erase he).walk n subset_union_left subset_union_right (.inl ha) (.inl hb))
    (k.walk n subset_union_left subset_union_right (.inl hx) (.inl hy))
  exact he.contact u hu ((r u v z zu zv).symm ▸ hv)

theorem Thread.crosses (h : Thread cell S H p a b) (k : Thread cell S J q x y)
    (n : Network S) (r : Partitioned S)
    (ha : a ∈ H) (hb : b ∈ H) (hx : x ∈ J) (hy : y ∈ J)
    (lr : ∀ z ∈ H ∪ touched cell S p, x.1 < z.1 ∧ z.1 ≤ y.1)
    (du : ∀ z ∈ J ∪ touched cell S q, a.2 ≤ z.2 ∧ z.2 < b.2)
    (ext₁ : Disjoint H (J ∪ touched cell S q))
    (ext₂ : Disjoint J (H ∪ touched cell S p)) : Contact cell p q := by
  apply h.forced k n r ha hb hx hy
  intro D e w t
  have s : H ∪ D ⊆ H ∪ touched cell S p := union_subset_union_right _ e
  obtain ⟨z,hz,kz⟩ := cross w t (fun p hp => lr p (s hp)) du
  refine ⟨z,Or.resolve_left hz ?_,Or.resolve_left kz ?_⟩
  · exact Set.disjoint_left.mp ext₁.symm kz
  exact Set.disjoint_left.mp ext₂.symm (s hz)

variable {f g : Path A B}

theorem straight_exchange (h : Thread cell S ∅ f.letters a b)
    (k : Thread cell S ∅ g.letters x y) (n : Network S) (r : Partitioned S)
    (ha : a ∈ H) (hb : b ∈ H) (hx : x ∈ J) (hy : y ∈ J)
    (hf : ∀ z ∈ f.letters, keep z = false → S (cell z) ⊆ H)
    (hg : ∀ z ∈ g.letters, keep z = false → S (cell z) ⊆ J)
    (lr : ∀ z ∈ H ∪ touched cell S f.letters, x.1 < z.1 ∧ z.1 ≤ y.1)
    (du : ∀ z ∈ J ∪ touched cell S g.letters, a.2 ≤ z.2 ∧ z.2 < b.2)
    (ext₁ : Disjoint H (J ∪ touched cell S g.letters))
    (ext₂ : Disjoint J (H ∪ touched cell S f.letters)) :
    ∃ f' g', Exchange cell keep f g f' g' := by
  apply exchange_iff.mpr
  have sf : H ∪ touched cell S (f.letters.filter keep) ⊆ H ∪ touched cell S f.letters :=
    union_subset_union_right _ touched_filter
  have sg : J ∪ touched cell S (g.letters.filter keep) ⊆ J ∪ touched cell S g.letters :=
    union_subset_union_right _ touched_filter
  exact (h.hide n (empty_subset _) hf).crosses (k.hide n (empty_subset _) hg)
    n r ha hb hx hy (fun z hz => lr z (sf hz)) (fun z hz => du z (sg hz))
    (ext₁.mono_right sg) (ext₂.mono_right sf)


end Planar
end Toth
