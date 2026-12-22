module

public import Toth.Continue

/-! After omitting the expensive cells, failure to switch two transverse walks locates a specific hidden cell. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Wiring

namespace Ear

variable {A U B : Type*} {cell : A → U} {v : U → Bool} {x y z : A}
  {p q r s l m e w u a d : List A} {H : A → Prop} {f g : A → A ⊕ B} {t : A ⊕ B}


open Planar

variable {S : U → Set Site} {H Y : Set Site} {i j k n : Site}

theorem Thin.rect (w : Thin cell v p e)
    (a : Thread cell S H p i j) (b : Thread cell S Y q k n)
    (net : Network S) (part : Partitioned S)
    (mi : i ∈ H) (mj : j ∈ H) (mk : k ∈ Y) (mn : n ∈ Y)
    (lr : ∀ z ∈ H ∪ touched cell S p, k.1 < z.1 ∧ z.1 ≤ n.1)
    (du : ∀ z ∈ Y ∪ touched cell S q, i.2 ≤ z.2 ∧ z.2 < j.2)
    (ext₁ : Disjoint H (Y ∪ touched cell S q)) (ext₂ : Disjoint Y (H ∪ touched cell S p))
    (miss : ¬ Contact cell (p.filter (lit cell v)) (q.filter (lit cell v))) :
    ∃ u ∈ e.map cell, v u = false ∧ u ∈ q.map cell ∧ ∃ z ∈ S u,
      k.1 < z.1 ∧ z.1 ≤ n.1 ∧ i.2 ≤ z.2 ∧ z.2 < j.2 := by
  have sub : H ∪ touched cell S e ⊆ H ∪ touched cell S p := by
    refine union_subset_union_right _ ?_
    rintro z ⟨u,h,g⟩
    exact ⟨_,(w.sub.map cell).subset h,g⟩
  have l := (w.thread a).walk net subset_union_left subset_union_right (.inl mi) (.inl mj)
  have r := b.walk net subset_union_left subset_union_right (.inl mk) (.inl mn)
  obtain ⟨z,y₁,y₂⟩ := cross l r (fun _ h => lr _ (sub h)) du
  obtain ⟨u,i,h⟩ := y₁.resolve_left (Set.disjoint_left.mp ext₁.symm y₂)
  obtain ⟨u',j,g⟩ := y₂.resolve_left (Set.disjoint_left.mp ext₂.symm (sub y₁))
  obtain rfl := part _ _ _ h g
  exact ⟨_,i,Bool.eq_false_iff.mpr fun k => miss (w.compare.mpr ⟨_,i,k,j⟩),j,_,h,
    (lr _ (sub y₁)).1,(lr _ (sub y₁)).2,du _ y₂⟩

theorem share_target {H : A → Prop} {i : U} (a : i ∈ e.map cell) (b : i ∈ q.map cell)
    (k : ∀ x, cell x = i → H x) : ¬Free H e ∧ ¬Free H q := by
  obtain ⟨j,w,z⟩ := List.mem_map.mp a
  obtain ⟨l,t,h⟩ := List.mem_map.mp b
  exact ⟨fun m => m j w (k j z),fun m => m l t (k l h)⟩

end Ear
end Wiring
end Toth
