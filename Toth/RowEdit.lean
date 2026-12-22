module

public import Toth.Augment

/-! Implement row prefixes with named clock insertions at fixed wall times. -/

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


def Spells (u : File F J) (w : Sigma J → List F) :=
  ∀ a, (line u a).map (fun g => g.2.1) = (w a).map Subtype.val

theorem spells_file (D : (i : Block s) → J i → Set unitInterval) (F : Finset Edge)
    (ω : Sample) : Spells (file F D ω) (reading D F ω) := by
  intro a
  simp [line,file,tell,reading,observe_val,Function.comp_def]

theorem Spells.eq {w w' : Sigma J → List F} (z : Spells u w) (t : Spells u w') :
    w = w' := by
  funext a
  exact List.map_injective_iff.mpr Subtype.val_injective ((z a).symm.trans (t a))

theorem row_self {ι α : Type*} (w : ι → List α) (i : ι) (l : List α) :
    addRow w i l i = l ++ w i := by simp [addRow]

theorem row_ne {ι α : Type*} (w : ι → List α) (i : ι) (l : List α) (j : ι)
    (q : j ≠ i) : addRow w i l j = w j := by simp [addRow,q]

theorem Spells.cons {w : Sigma J → List F} (z : Spells u w)
    (k : Next D b u (slotAdd u a e 0) e a) :
    Spells (slotAdd u a e 0) (addRow w a [e]) := by
  intro j
  by_cases g : j = a
  · subst j
    rw [place_line (Nat.zero_le _),row_self]
    simp [fresh,nextName,z a]
  rw [k.other g,row_ne _ _ _ _ g,z j]

theorem Credit.prefixes (c : Credit D b n) (t : Named.Valid u) (k : Small u h)
    {w : Sigma J → List F} (z : Spells u w) (a : Sigma J)
    (l : List F) (p : h+l.length ≤ n) :
    ∃ v, Script D b Finset.univ u v l.length ∧ Named.Valid v ∧
      Small v (h+l.length) ∧ Spells v (addRow w a l) := by
  induction l with
  | nil => exact ⟨u,.stay,t,k,by rwa [addRow_nil]⟩
  | cons e l ih =>
    simp only [List.length_cons] at p ⊢
    obtain ⟨v,g,v₀,v₁,v₂⟩ := ih (by omega)
    have i := c.place v₀ v₁ (by omega) e a 0 (Nat.zero_le _)
    have m : Script D b Finset.univ v (slotAdd v a e 0) 1 :=
      .more (Finset.mem_univ _) i.paid .stay
    refine ⟨_,g.join m,i.paid.valid,?_,?_⟩
    · rw [← Nat.add_assoc]
      exact i.small v₁
    have u' := v₂.cons i
    simpa [addRow] using u'


theorem added {T : Finset (Block s × F)}
    (p : Script D b T u v n) (i : Block s) (f : F) :
    (u i).1 f ≤ (v i).1 f := by
  induction p with
  | stay => exact le_rfl
  | @more e u v w n _ x _ ih =>
    apply le_trans _ ih
    by_cases k : i = e.1
    · subst i
      obtain ⟨_,a,_⟩ := x.edits
      by_cases m : f = e.2
      · subst f; rw [a.count];omega
      exact (a.other m).symm.le
    rw [x.untouched i k]



variable {d : ℕ} {ζ η : Sample}

theorem promote (a : Distinct ω) (k : Distinct (replace (core A) ω ζ))
    (credit : Credit (windows s A ω) b n) (small : Small (summary s A ω ζ) h)
    (size : h+6*d ≤ n) (short : Short A d)
    (cap : (gates s ω A C).card + 1 < A.card)
    (hp : p ∈ gates s ω A C) (hq : q ∈ gates s ω A C)
    {f : Point → Point} (g : reports s A ω C f ζ) :
    ∃ t, Script (windows s A ω) b Finset.univ (summary s A ω ζ) t (6*d) ∧
      ∀ η, Distinct (replace (core A) ω η) → summary s A ω η = t →
        reports s A ω C (f ∘ Equiv.swap p q) η := by
  obtain ⟨z,v⟩ := g.produces
  have c := pulses a A C s
  let X := (⟨p,hp⟩ : ↥(gates s ω A C))
  let Y := (⟨q,hq⟩ : ↥(gates s ω A C))
  obtain ⟨i,mi,hi⟩ := c (.inr X) (mem_exits.mpr ⟨_,rfl⟩)
  obtain ⟨j,mj,hj⟩ := c (.inr Y) (mem_exits.mpr ⟨_,rfl⟩)
  have e : 2*(ribbon s A ω C).card + 1 < Fintype.card (Board s A ω C) := by
    simp only [ribbon,exits_card,Board,Deck,Fintype.card_sum,Fintype.card_coe]
    omega
  obtain ⟨u,w,l,m⟩ := augment c (short.net _) (up_nodup ..) hi hj mi mj e
    ((v.agrees a k).mp g)
  obtain ⟨t₁,x,v₁,s₁,e₁⟩ := credit.prefixes (valid_file (divisions s A ω) (core A) ζ)
    small (spells_file _ _ _) i u (by omega)
  obtain ⟨t₂,y,_,_,e₂⟩ := credit.prefixes v₁ s₁ e₁ j w (by omega)
  refine ⟨t₂,(x.join y).mono l,?_⟩
  intro η a' o
  apply ((v.swapped X Y).agrees a a').mpr
  have r : Spells t₂ (inside s A ω η) := by rw [← o];exact spells_file _ _ _
  rw [r.eq e₂]
  exact m


end Cue
end Room
end Trace
end Toth
