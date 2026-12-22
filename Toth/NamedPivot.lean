module

public import Toth.GuidedPrice

/-! Reading the room of the canonical pivot on a pair of paths, also after renaming exterior ticks. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

namespace Account

open Slots Slots.Cuts MeasureTheory Wiring Records Records.Given
open scoped ENNReal

namespace Renewal
namespace Layout

open Budgeting Billing

variable {k i j l m r : ℕ} {s : ℝ} {u v w a b : ℤ} {D A B : Finset Site}
  {x y z p q : Site} {C : Set Site} {ω ξ : Sample}

variable {L : Lattice k D} {σ τ : Site → Fin (k+1)}

open Real
variable {e : Edge} {a₀ a₁ : Fin (k+1)}

variable {h : ℕ} {t : ℝ} {F J : Finset Edge}
open Pace

variable {W H Y G Z : Group} {X : Set Sample} {d : ℕ} {a' : ℝ} {I : Type*} {f : Site → I}


variable {g : Garden.Gauge} {U V I₀ B₀ : Finset Site} {R N : ℕ}

open Garden


open KeyEdit

variable {c : Site → Site} {x₁ y₁ a₂ b₂ : Point} {P Q P' Q' : Route}
  {d₀ : Key} {κ : Rename} {l₀ l₁ l₂ l₃ : List Point} {b₀ : Point → Bool}

theorem moved_avoid (d : Avoid (unit c) p l₀) (u : Key) (κ : Rename) :
    Avoid (unit c) p (l₀.map (KeyEdit.move u κ)) := by
  unfold Avoid
  rw [List.map_map]
  exact d

theorem moved_block (d : Wiring.Block (unit c) p l₀) (u : Key) (κ : Rename) :
    Wiring.Block (unit c) p (l₀.map (KeyEdit.move u κ)) := by
  obtain ⟨a,b,j,l⟩ := d
  exact ⟨KeyEdit.move u κ a,b.map (KeyEdit.move u κ),by rw [← List.map_reverse,j,List.map_cons],l⟩

theorem moved_pivot (d : Pivot (unit c) l₀ x₁ l₁ l₂ y₁ l₃) (u : Key) (κ : Rename) :
    Pivot (unit c) (l₀.map (KeyEdit.move u κ)) (KeyEdit.move u κ x₁) (l₁.map (KeyEdit.move u κ))
      (l₂.map (KeyEdit.move u κ)) (KeyEdit.move u κ y₁) (l₃.map (KeyEdit.move u κ)) := by
  induction d with
  | hit x y => exact .hit x (moved_avoid y u κ)
  | skip a b h _ ih =>
    rw [List.map_append,List.map_cons]
    exact .skip (moved_block a u κ)
      (by simpa only [List.map_append,List.map_cons,unit,loc] using moved_avoid b u κ)
      (by simpa only [List.map_append,List.map_cons,unit,loc] using moved_avoid h u κ) ih

def Named (c : Site → Site) (keep : Point → Bool) (P Q : Route) (p : Site) :=
  ∃ l x r t y w, P.letters = l ++ x::r ∧ Q.letters = t ++ y::w ∧
    MaskPivot (unit c) keep l x r t y w ∧ unit c x = p

theorem Named.rename (d : Named c b₀ P Q p) (u : Key) (κ : Rename)
    (j : ∀ x, b₀ (KeyEdit.move u κ x) = b₀ x) :
    Named c b₀ (rewire u κ P) (rewire u κ Q) p := by
  obtain ⟨l,x,r,t,y,w,i,z,m,e⟩ := d
  refine ⟨l.map (KeyEdit.move u κ),KeyEdit.move u κ x,r.map (KeyEdit.move u κ),t.map (KeyEdit.move u κ),KeyEdit.move u κ y,
    w.map (KeyEdit.move u κ),by simp [rewire,i],by simp [rewire,z],
    ⟨(j _).trans m.1,(j _).trans m.2.1,?_⟩,e⟩
  have f : b₀ ∘ KeyEdit.move u κ = b₀ := funext j
  simp only [List.filter_map,f]
  exact moved_pivot m.2.2 u κ

theorem Named.unique (a : Named c b₀ P Q p) (b : Named c b₀ P Q q) : p = q := by
  obtain ⟨_,_,_,_,_,_,r,t,u,rfl⟩ := a
  obtain ⟨_,_,_,_,_,_,w,z,l,rfl⟩ := b
  exact congrArg _ (u.unique l (r.symm.trans w) (t.symm.trans z)).2.1

theorem Named.turn (a : Named c b₀ P Q p) :
    ∃ P' Q', Exchange (unit c) b₀ P Q P' Q' := by
  obtain ⟨_,_,_,_,_,_,r,t,u,_⟩ := a
  exact ⟨_,_,_,_,_,_,_,_,r,t,u,rfl,rfl⟩

theorem Named.picked (d : Named c b₀ P Q p)
    (i : Starts s ω D C c a₂ P) (j : Starts s ω D C c b₂ Q)
    (v : Picked (unit c) b₀ (.inl a₂) (.inl b₂) (mapOf D C (data s D C c ω)) x₁ y₁) :
    unit c x₁ = p := by
  rw [read_map] at v
  obtain ⟨_,_,_,_,_,_,r,t,u,rfl⟩ := d
  exact congrArg _ (v.unique ⟨_,_,i.2.1,j.2.1,i.2.2,j.2.2,_,_,_,_,r,t,u⟩).1

theorem named_iff : (∃ p, Named c b₀ P Q p) ↔
    Contact (unit c) (P.letters.filter b₀) (Q.letters.filter b₀) := by
  rw [← exchange_iff]
  constructor
  · rintro ⟨_,u⟩;exact u.turn
  rintro ⟨_,_,_,_,_,_,_,_,r,t,u,_⟩
  exact ⟨_,_,_,_,_,_,_,r,t,u,rfl⟩

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
