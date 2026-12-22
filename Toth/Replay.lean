module

public import Toth.Spine

/-! The cleaned prefix and exchanged tails carry an identifiable first common unit. Its preceding survivor list is unique. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Wiring

namespace Ear

variable {A U B : Type*} {cell : A → U} {v : U → Bool} {x y z : A}
  {p q r s l m e w u a d : List A} {H : A → Prop} {f g : A → A ⊕ B} {t : A ⊕ B}
variable {J : List (Job A)} {j : Job A}

open Planar

theorem erased_unique (h : Erases cell p e) (k : Erases cell p l) : e = l := by
  induction h generalizing l with
  | nil => cases k; rfl
  | @step z w p e b a _ ih =>
    generalize u : (z::w)++p = v at k
    cases k with
    | nil => simp at u
    | @step x r t d c f g =>
      obtain rfl := (List.cons.inj u).1
      obtain rfl := (last_unique u b c a f).2
      rw [ih g]

theorem Avoid.sub {c : U} (h : Wiring.Avoid cell c p) (a : q.Sublist p) :
    Wiring.Avoid cell c q :=
  fun t => h ((a.map cell).subset t)

theorem Spine.heads (k : Spine cell v H p q e J) :
    Erases cell (q.filter (lit cell v)) e := by
  induction k with
  | nil => exact .nil
  | skip a _ _ ih => simpa [lit,a] using ih
  | @safe x w p q e J h b _ z u ih =>
    rw [List.filter_append,List.filter_cons_of_pos (show lit cell v x = true from h)]
    exact .step (filtered_block b h) (Avoid.sub z ((List.filter_sublist ..).trans u.sub)) ih
  | @mark j p q e J a z u ih =>
    rw [List.filter_cons_of_pos (show lit cell v j.start = true from a.1)]
    exact .step (w := []) ⟨_,[],rfl,rfl⟩ (Avoid.sub z ((List.filter_sublist ..).trans u.sub)) ih

theorem extend (f : Erases cell p e) (h : Clear cell e (x::r))
    (k : Clear cell e (l++y::s)) (t : cell x = cell y) (g : Wiring.Avoid cell (cell x) l) :
    Pivot cell p x r l y s := by
  induction f with
  | nil => exact .hit t g
  | @step z w p d b a _ ih =>
    exact .skip b (avoid_append.mpr ⟨a,h _ (List.mem_cons_self ..)⟩)
      (k _ (List.mem_cons_self ..))
      (ih (fun _ u => h _ (.tail _ u)) (fun _ u => k _ (.tail _ u)))

theorem Clear.sub (h : Planar.Clear cell e p) (a : q.Sublist p) : Planar.Clear cell e q :=
  fun _ u t => h _ u ((a.map cell).subset t)

variable {keep : A → Bool}

theorem Spine.pivot (k : Spine cell v H p q e J)
    (f : ∀ z ∈ q, keep z = lit cell v z)
    (c : Clear cell e (x::r)) (d : Clear cell e (l++y::s))
    (hx : keep x = true) (hy : keep y = true)
    (t : cell x = cell y) (g : Wiring.Avoid cell (cell x) l) :
    MaskPivot cell keep q x r l y s := by
  refine ⟨hx,hy,?_⟩
  rw [List.filter_congr f]
  exact extend k.heads (Clear.sub c (.cons_cons _ (List.filter_sublist ..)))
    (Clear.sub d ((List.filter_sublist ..).append (.cons_cons _ (List.filter_sublist ..)))) t
    (Avoid.sub g (List.filter_sublist ..))

theorem Spine.unique (k : Spine cell v H p q e J)
    (f : ∀ z ∈ q, keep z = lit cell v z) (h : Erases cell (q.filter keep) l) : e = l := by
  rw [List.filter_congr f] at h
  exact erased_unique k.heads h
end Ear
end Wiring
end Toth
