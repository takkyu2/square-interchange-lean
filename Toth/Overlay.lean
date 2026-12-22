module

public import Toth.Mend

/-! Move the ordered list of ordinary switches past an arbitrary rewrite of the exceptional region. -/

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

def overlay (H : A → Prop) (g f : A → A ⊕ B) (x : A) :=
  if H x then g x else f x

theorem over (u : ¬H x) (v : ¬H y) (h : Switch cell x y f g) (a : A → A ⊕ B) :
    Switch cell x y (overlay H a f) (overlay H a g) := by
  refine ⟨h.distinct,h.same,by simp [overlay,u,v,h.left],by simp [overlay,u,v,h.right],?_⟩
  intro t e r
  simp [overlay,h.other _ e r]

theorem SeriesOf.overlayed (w : SeriesOf cell J f g)
    (u : ∀ x, SiteOf J x → ¬H x) (a : A → A ⊕ B) (d : ∀ x, ¬H x → a x = f x) :
    SeriesOf cell J a (overlay H a g) := by
  have r : overlay H a f = a := by
    funext t
    unfold overlay
    split
    · rfl
    exact (d _ ‹_›).symm
  suffices ∀ b : A → A ⊕ B, SeriesOf cell J (overlay H b f) (overlay H b g) by
    simpa only [r] using this a
  clear r d a
  induction w with
  | nil => exact fun _ => .nil
  | @next j J f g h k _ ih =>
    intro b
    exact .next (over (u _ ⟨j,.head _,.inl rfl⟩) (u _ ⟨j,.head _,.inr rfl⟩) k b)
      (ih (by rintro t ⟨i,m,z⟩;exact u _ ⟨i,.tail _ m,z⟩) b)

theorem Passage.write (a : Passage H h x t l) (g : A → A ⊕ B) :
    Passage H (overlay H h g) x t l :=
  ⟨a.1.change fun _ m => ite_eq_left (a.2 _ m),a.2⟩

theorem pair.write {t' : A ⊕ B} {swap : Bool} (a : pair cell H h x y t t' swap)
    (g : A → A ⊕ B) : pair cell H (overlay H h g) x y t t' swap := by
  obtain ⟨⟨l,b⟩,v,z,d⟩ := a
  exact ⟨⟨_,b.write _⟩,_,z.write _,d⟩

theorem SeriesOf.unique {g' : A → A ⊕ B} (a : SeriesOf cell J f g)
    (b : SeriesOf cell J f g') : g = g' := by
  induction a with
  | nil => cases b; rfl
  | @next j J f g a s _ ih =>
    cases b with
    | @next _ _ _ _ b w z =>
      have e : a = b := funext (fun x => by
        by_cases h : x = j.start
        · exact h.symm ▸ (s.left.trans w.left.symm)
        by_cases u : x = j.last
        · exact u.symm ▸ (s.right.trans w.right.symm)
        exact (s.other x h u).trans (w.other x h u).symm)
      exact ih (e.symm ▸ z)

end Ear
end Wiring
end Toth
