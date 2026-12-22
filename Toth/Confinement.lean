module

public import Toth.Depth
public import Toth.Annulus

/-! Closing the full trajectory at time zero and locating its minimum radius from a single exchanged visit. -/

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

namespace Seal

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D A : Finset Site} {C : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d : ℕ} {K : ℝ≥0∞}


open Planar


def origin := base 0
def cut : Set Site := {0}

theorem initial (h : (0 : Site) ∈ D) : Room.port s ω D cut origin :=
  .inl ⟨h,rfl,rfl,rfl⟩

theorem zero_entry (k : Room.port s ω D cut p) (t : timeZero p) : p = origin := by
  rw [eq_base t]
  rcases k with a|⟨i,u,_,_,_,rfl⟩
  · exact congrArg base (show p.1 = 0 from a.2.1)
  exact (by simp [entry,timeZero] at t)


theorem holds (t : Trip s ω D C p q) (h : p.1 ∈ D) :
    ∃ V : Set Point, p ∈ V ∧ (∀ x ∈ V, x.1 ∈ D) ∧
      ∀ x ∈ V, ∀ y, Hop s ω x y → y = q ∨ y ∈ V := by
  induction t with
  | last a =>
    exact ⟨{_},rfl,fun _ m => by obtain rfl := Set.mem_singleton_iff.mp m; exact h,
      by rintro _ rfl _ g;exact .inl (g.unique a)⟩
  | @head a b c u v _ ih =>
    obtain ⟨V,e,g,f⟩ := ih v.1
    refine ⟨insert a V,.inl rfl,?_,?_⟩
    · rintro _ (rfl|w)
      · exact h
      exact g _ w
    rintro _ (rfl|w) y l
    · exact .inr (.inr ((l.unique u).symm ▸ e))
    exact (f _ w _ l).imp_right (fun k => .inr k)

variable {P Q F G : Route} {m n : ℕ}

theorem confined (k : Room.port s ω D cut origin) (w : dest s ω D cut origin = origin)
    (b : D ⊆ square (n-1)) : ω ∉ reaches s n := by
  obtain ⟨V,h,g,f⟩ := holds ((k.end_iff.mp w).1) k.inside
  rintro ⟨p,r,u⟩
  apply u
  apply b
  apply g
  change Trace.Path s ω origin p at r
  clear u
  induction r with
  | refl => exact h
  | tail _ l ih => exact (f _ ih _ l).elim (fun e => e.symm ▸ h) id

theorem leaving (h : Starts s ω D cut c origin P) (g : D ⊆ square (n-1))
    (r : ω ∈ reaches s n) : P.terminal.1 ∉ D := by
  rw [h.end_eq]
  intro i
  have w : timeZero (dest s ω D cut origin) ∧ (dest s ω D cut origin).1 ∈ cut :=
    by_contra fun t => h.1.stop ⟨i,by tauto⟩
  have e := eq_base w.1
  rw [show (dest s ω D cut origin).1 = 0 from w.2] at e
  exact confined h.1 e g r

theorem returning (h : Starts s ω D cut c origin P) (g : P.terminal.1 ∉ D) :
    ∃ q Q, Starts s ω D cut c q Q ∧ ¬timeZero q ∧ Q.terminal = origin := by
  obtain ⟨q,p,b⟩ := dest_onto h.1
  obtain ⟨Q,f⟩ := p.start c
  have e : Q.terminal = origin := f.end_eq.trans b
  refine ⟨_,_,f,?_,e⟩
  intro t
  obtain rfl := zero_entry p t
  exact g ((h.unique f).symm ▸ (e.symm ▸ h.1.inside))

theorem returned (h : Starts s ω D cut c origin P) (e : P.terminal = origin)
    (z : x ∈ P.letters) (g : x.1 ∉ square (m-1)) (b : D ⊆ square (n-1)) :
    ω ∈ reaches s m \ reaches s n := by
  obtain ⟨l,t,w⟩ := h.shape
  obtain ⟨_,j⟩ := visit w (t ▸ z)
  exact ⟨⟨_,j.path,g⟩,confined h.1 (h.end_eq.symm.trans e) b⟩

end Seal
end Account
end Room
end Trace
end Toth
