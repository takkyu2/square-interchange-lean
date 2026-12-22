module

public import Toth.Tack

/-! Implement the two requested words in reverse insertion order. The two anchors may coincide. -/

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

def Aside (A : Finset Site) (u v : File F J) :=
  (∀ i (e : F), e.val ∉ core A → (v i).1 e = (u i).1 e) ∧
  ∀ (f : Tick → Bool), (∀ t, t.1 ∈ core A → f t = false) →
    ∀ i j, ((v i).2 j).filter f = ((u i).2 j).filter f

theorem Aside.trans {w : File F J} (k : Aside A u v) (l : Aside A v w) :
    Aside A u w :=
  ⟨fun i x m => (l.1 i x m).trans (k.1 i x m),
    fun f g i j => (l.2 f g i j).trans (k.2 f g i j)⟩

theorem Next.aside (k : Next D b u v e a) (x : e.val ∈ core A) : Aside A u v := by
  refine ⟨?_,fun f g i j => k.same_filter f (fun j => g _ x) ⟨i,j⟩⟩
  intro i d y
  by_cases m : i = a.1
  · subst i; exact k.op.other (by rintro rfl;exact y x)
  rw [k.paid.untouched i m]

def Build (w : Code A) (r : ℕ) :=
  ∀ {s : ℝ} {J : Block s → Type} {F : Finset Edge}
    {D : (i : Block s) → J i → Set unitInterval} {u : File F J} {b : ℝ} {n h : ℕ}
    {W : List (Sigma J)}, core A ⊆ F → Credit D b n → Named.Valid u → Small u h →
    h+r ≤ n → W.Nodup → W ≠ [] → (select A (weave u W)).Nodup →
    (∀ j, w j ≠ [] → Present j (select A (weave u W))) →
    ∃ v, Script D b Finset.univ u v r ∧ Aside A u v ∧
      notes (blank (Option Pin) (core A)) (select A (weave v W)) =
      notes w (select A (weave u W))

theorem begin_build (A : Finset Site) : Build (blank (Option Pin) (core A)) 0 := by
  intro s J F D u b n h W _ _ _ _ _ _ _ _ _
  exact ⟨u,.stay,⟨fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩,rfl⟩

theorem Build.grow {w z : Code A} {d : core A} (m : Build z r) (l : Extension w z j d) :
    Build w (r+1) := by
  intro s J F D u b n h W sub credit valid small size once lst order ready
  have nz : w j ≠ [] := by simp [l.graft]
  have here := ready j nz
  let e : F := ⟨d.val,sub d.property⟩
  obtain ⟨a,v,k,p⟩ := credit.plant valid small (by omega) e once lst here.all
  have t := p.select here (Finset.mem_filter.mp d.property).1
  have y : fresh u a e ∉ select A (weave u W) :=
    fun h => absent valid e a (selected.mp h).1
  have av (i) (h : z i ≠ []) : Present i (select A (weave u W)) := by
    by_cases b : i = j
    · exact b.symm ▸ here
    exact ready _ ((l.same _ b).symm ▸ h)
  have f : z (some (fresh u a e)) = [] := by
    by_contra ne
    exact y (av _ ne _ rfl)
  obtain ⟨u',b',c',f'⟩ := m sub credit k.paid.valid (k.small small) (by omega)
    once lst (t.nodup order y) (fun i g => t.preserves (av i g))
  exact ⟨u',.more (Finset.mem_univ _) k.paid b',(k.aside d.property).trans c',
    f'.trans (t.sound order (d := d) rfl l f)⟩

theorem build (A : Finset Site) (i j : Option Pin) (x y : List (core A)) :
    Build (patch i j x y) (x.length+y.length) := by
  induction y using List.reverseRecOn with
  | nil =>
    induction x using List.reverseRecOn with
    | nil =>
      have e : patch i j ([] : List (core A)) [] = blank _ _ := by
        funext k;simp [patch,blank]
      rw [e];exact @begin_build A
    | append_singleton x a ih =>
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero]
      exact ih.grow (j := i) (d := a) ⟨by simp [patch],fun k e => by simp [patch,e]⟩
  | append_singleton y a ih =>
    rw [List.length_append,List.length_singleton,← Nat.add_assoc]
    exact ih.grow (j := j) (d := a) ⟨by simp [patch],fun k e => by simp [patch,e]⟩

end Cue
end Room
end Trace
end Toth
