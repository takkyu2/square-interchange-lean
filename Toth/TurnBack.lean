module

public import Toth.Gluing
public import Toth.Reversal

/-! Reverse one hop of the graphical construction at every arrival, including the seam between two periods. -/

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

namespace Tube

open Planar Grid

open Reversal

namespace Reverse

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

  {u t : Tick} {i : ℕ}

theorem reverse_order {L : Layer} (h : Injective (Slots.time L)) (u t : Tick) :
    (tickOrder (layer L)).le u t ↔ (tickOrder L).le t u := by
  have j (a b : Tick) (e : (tickOrder L).le a b) (n : a ≠ b) :
      (tickOrder (layer L)).le b a := by
    have f : key L a ≤ key L b := e
    have t : Slots.time L a < Slots.time L b :=
      (Prod.Lex.le_iff.mp f).resolve_right (fun l => n (h l.1))
    exact Prod.Lex.le_iff.mpr (Or.inl (unitInterval.strictAnti_symm t))
  by_cases e : t = u
  · subst u
    exact iff_of_true ((tickOrder _).le_refl _) ((tickOrder _).le_refl _)
  refine ⟨fun l => ?_,fun l => j _ _ l e⟩
  rcases (tickOrder L).le_total t u with g|g
  · exact g
  exact (e ((tickOrder _).le_antisymm _ _ (j _ _ g (Ne.symm e)) l)).elim

def boundary (s : ℝ) (i : ℕ) := if i = 0 then 0 else pieces s - i

def turn (s : ℝ) (p : Point) : Point :=
  ((mirror p).1, if p.2.2 = none then boundary s p.2.1 else rev (pieces s) p.2.1, p.2.2)

theorem rev_bound (h : i < pieces s) : rev (pieces s) i < pieces s := by
  simp only [rev,h,ite_true]
  omega

theorem seam (h : i < pieces s) : boundary s (next s i) = rev (pieces s) i := by
  by_cases l : i+1 < pieces s <;> simp [boundary,next,rev,h,l] <;> omega

theorem seam' (h : i < pieces s) : next s (rev (pieces s) i) = boundary s i := by
  unfold boundary next rev
  split_ifs <;> omega

theorem turn_turn (h : p.2.1 < pieces s) : turn s (turn s p) = p := by
  rcases p with ⟨x,i,_ | t⟩
  · change i < pieces s at h
    simp only [turn,mirror,boundary,ite_true,Prod.mk.injEq,true_and,and_true]
    split_ifs <;> omega
  simp [turn,mirror,reverse_rev _ i]

theorem pair (h : Hop s ω p q) :
    (mirror q).1 = p.1 ∧ turn s q = (p.1,rev (pieces s) p.2.1,q.2.2) := by
  rcases h.2 with ⟨_,rfl⟩|⟨t,a,rfl⟩
  · simp [advance,turn,mirror,seam h.1]
  simp [jump,turn,mirror]

theorem opposite (s : ℝ) (e : ∀ i, Injective (Slots.time (ω i))) (i : ℕ) (a b : Tick) :
    (tickOrder (backward s ω (rev (pieces s) i))).le a b ↔ (tickOrder (ω i)).le b a := by
  have g : backward s ω (rev (pieces s) i) = layer (ω i) := by
    unfold backward
    rw [reverse_rev _ i]
  rw [g]
  exact reverse_order (e _) _ _

theorem reverse_available (e : ∀ i, Injective (Slots.time (ω i))) (h : Hop s ω p q) :
    available (backward s ω) (turn s q) t ↔ adjacent p.1 t.1 ∧ occurs (ω p.2.1) t ∧
      ∀ u, q.2.2 = some u → ¬ (tickOrder (ω p.2.1)).le u t := by
  rw [(pair h).2]
  simp only [available,later,backward,reverse_rev _ p.2.1]
  exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun _ =>
    imp_congr_right fun _ => not_congr (opposite s e p.2.1 _ _)))

theorem gap (e : ∀ i, Injective (Slots.time (ω i))) (h : Hop s ω p q)
    (a : available (backward s ω) (turn s q) t) : ¬later (ω p.2.1) p.2.2 t := by
  obtain ⟨b,d,k⟩ := (reverse_available e h).mp a
  intro l
  have o : available ω p t := ⟨b,d,l⟩
  rcases h.2 with ⟨n,_⟩|⟨u,f,rfl⟩
  · exact n ⟨_,o⟩
  exact k u rfl (f.2 t o)

theorem opening (e : ∀ i, Injective (Slots.time (ω i))) (h : Hop s ω p q)
    (a : Valid ω p) (b : p.2.2 = some t) : Trace.first (backward s ω) (turn s q) t := by
  obtain ⟨i,j⟩ := a _ b
  refine ⟨(reverse_available e h).mpr ⟨i,j,?_⟩,?_⟩
  · intro u v
    rcases h.2 with ⟨_,rfl⟩|⟨w,f,rfl⟩
    · contradiction
    obtain rfl : w = u := Option.some.inj v
    exact f.1.2.2 t b
  intro u v
  rw [(pair h).2]
  apply (opposite s e p.2.1 t u).mpr
  by_contra n
  exact gap e h v (fun z t => (Option.some.inj (t.symm.trans b)).symm ▸ n)

theorem step (e : ∀ i, Injective (Slots.time (ω i))) (h : Hop s ω p q) (a : Valid ω p) :
    Hop s (backward s ω) (turn s q) (turn s p) := by
  refine ⟨by rw [(pair h).2]; exact rev_bound h.1,?_⟩
  cases l : p.2.2 with
  | none =>
    left
    refine ⟨by rintro ⟨t,g⟩;exact gap e h g (by simp [later,l]),?_⟩
    rw [(pair h).2]
    rcases p with ⟨x,i,_|t⟩
    · simp [advance,turn,mirror,seam' h.1]
    contradiction
  | some t =>
    right
    refine ⟨t,opening e h a l,?_⟩
    rw [(pair h).2]
    rcases p with ⟨x,i,_|u⟩
    · contradiction
    obtain rfl : u = t := Option.some.inj l
    simp [turn,mirror,jump]


theorem trip (e : ∀ i, Injective (Slots.time (ω i))) (h : Trip s ω D ∅ p q)
    (a : Valid ω p) (b : p.1 ∈ D) : Trip s (backward s ω) D ∅ (turn s q) (turn s p) := by
  induction h with
  | last h => exact .last (step e h a)
  | head h t _ ih =>
    exact (ih h.valid t.1).append ⟨by change (mirror _).1 ∈ D;rw [(pair h).1];exact b,by simp⟩
      (.last (step e h a))

theorem mirror_turn (s : ℝ) (p : Point) : (mirror (turn s p)).1 = p.1 := by
  rcases p with ⟨x,i,_|t⟩ <;> simp [turn,mirror]

theorem backward_port (a : Room.port s ω D ∅ (mirror q)) :
    Room.port s (backward s ω) D ∅ (turn s q) := by
  rcases a with w|⟨i,t,m,h,g,w⟩
  · exact w.2.1.elim
  have u : q = mirror (entry D (i,t)) := by rw [← w,mirror_mirror]
  subst q
  refine .inr ⟨rev (pieces s) i,t,rev_bound m,?_,g,?_⟩
  · simp only [backward,reverse_rev _ i];exact h
  simp [turn,entry,mirror]

theorem backward_trip (e : ∀ i, Injective (Slots.time (ω i))) (h : Channel s D A B ω p) :
    Channel s D B A (backward s ω) (turn s (dest s ω D ∅ p)) := by
  have a : Valid ω p := by
    rcases h.1 with w|⟨i,t,_,j,_,rfl⟩
    · exact w.2.1.elim
    exact entry_valid (a := real ω) (g := (i,t)) j D
  have f := backward_port h.1.destination.1
  have z := f.end_iff.mpr ⟨trip e h.1.destination.2 a h.1.inside,fun u => mirror_out h.1 u.1⟩
  exact ⟨f,by rw [mirror_turn];exact h.2.2,by rw [z];exact h.2.1⟩

theorem port_bound (h : Room.port s ω D ∅ (mirror q)) : q.2.1 < pieces s := by
  rcases h with w|⟨i,t,m,_,_,w⟩
  · exact w.2.1.elim
  rw [show q = mirror (entry D (i,t)) by rw [← w,mirror_mirror],wall_mirror]
  exact m

theorem reverse_le (s : ℝ) (D : Finset Site) (A B : Set Site) :
    mean s D A B ≤ mean s D B A := by
  obtain ⟨h,e⟩ := reparam (focus s D B A) (measure_backward s)
  refine le_trans ?_ e.le
  refine integral_mono_ae (focus s D A B).finite h.finite ?_
  filter_upwards [Reversal.no_ties s] with ω w
  let f := fun p => turn s (dest s ω D ∅ p)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn f
  · exact fun _ g => member.mpr (backward_trip w (member.mp g))
  intro p g q t l
  have a := (member.mp g).1
  have b := (member.mp t).1
  have j := congrArg (turn s) l
  unfold f at j
  rw [turn_turn (port_bound a.destination.1),turn_turn (port_bound b.destination.1)] at j
  exact dest_inj _ _ _ _ a b j

theorem mean_eq (s : ℝ) (D : Finset Site) (A B : Set Site) :
    mean s D A B = mean s D B A :=
  le_antisymm (reverse_le ..) (reverse_le ..)


end Reverse
end Tube
end Account
end Room
end Trace
end Toth
