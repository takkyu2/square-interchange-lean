module

public import Toth.TurnBack

/-! Rigid motions, and enlarging a domain while keeping both boundary windows open. -/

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

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

  {D' : Finset Site} {A' B' : Set Site} {f : Site → Site} {g : Point → Point}
  {h : Sample → Sample}

open Filter

theorem enter (v : Valid ω p) (m : p.2.1 < pieces s) (a : p.1 ∈ D)
    (b : (mirror p).1 ∉ D) : Room.port s ω D ∅ p := by
  rcases p with ⟨x,i,_|t⟩
  · exact (b a).elim
  obtain ⟨j,k⟩ := v t rfl
  rcases gate_move (U := D) (t := t) a j with ⟨e,l⟩|u
  · exact .inr ⟨i,t,m,k,l,Prod.ext e.symm rfl⟩
  exact (b u.1).elim

theorem valid_port (a : Room.port s ω D ∅ p) : Valid ω p ∧ p.2.1 < pieces s := by
  rcases a with w|⟨i,t,m,k,_,rfl⟩
  · exact w.2.1.elim
  exact ⟨entry_valid (a := real ω) (g := (i,t)) k D,m⟩

structure Lifts (s : ℝ) (ω ζ : Sample) (f : Site → Site) (g : Point → Point) : Prop where
  loc : ∀ p, (g p).1 = f p.1
  other : ∀ p, (mirror (g p)).1 = f (mirror p).1
  slab : ∀ p, (g p).2.1 = p.2.1
  valid : ∀ p, Valid ω p → Valid ζ (g p)
  step : ∀ p q, Hop s ω p q → Hop s ζ (g p) (g q)

def Motion (s : ℝ) (f : Site → Site) :=
  ∃ (g : Point → Point) (h : Sample → Sample), Injective g ∧
    MeasurePreserving h (law s) (law s) ∧ ∀ᵐ ω ∂law s, Lifts s (h ω) ω f g

theorem Lifts.trip (z : Lifts s ω ζ f g) (a : Trip s ω D ∅ p q)
    (d : ∀ x ∈ D, f x ∈ D') : Trip s ζ D' ∅ (g p) (g q) := by
  induction a with
  | last w => exact .last (z.step _ _ w)
  | head w m _ ih => exact .head (z.step _ _ w) ⟨by rw [z.loc];exact d _ m.1,by simp⟩ ih

def pointsTo (f : Site → Site) (D' : Finset Site) (A A' : Set Site) :=
  ∀ x ∈ A, f x ∈ A' ∧ f x ∉ D'

theorem Lifts.channel (z : Lifts s ω ζ f g) (i : Channel s D A B ω p)
    (d : ∀ x ∈ D, f x ∈ D') (a : pointsTo f D' A A') (b : pointsTo f D' B B') :
    Channel s D' A' B' ζ (g p) := by
  obtain ⟨v,m⟩ := valid_port i.1
  obtain ⟨w,l⟩ := a _ i.2.1
  obtain ⟨y,t⟩ := b _ i.2.2
  have u : Room.port s ζ D' ∅ (g p) := enter (z.valid _ v) (by rw [z.slab];exact m)
    (by rw [z.loc];exact d _ i.1.inside) (by rw [z.other];exact l)
  have j := u.end_iff.mpr ⟨z.trip i.1.destination.2 d,fun r => t (z.loc _ ▸ r.1)⟩
  exact ⟨u,by rw [z.other];exact w,by rw [j,z.loc];exact y⟩

theorem Motion.mean_le (t : Motion s f)
    (d : ∀ x ∈ D, f x ∈ D') (a : pointsTo f D' A A') (b : pointsTo f D' B B') :
    mean s D A B ≤ mean s D' A' B' := by
  obtain ⟨g,h,e,p,w⟩ := t
  obtain ⟨r,j⟩ := reparam (focus s D A B) p
  refine j.symm.le.trans (integral_mono_ae r.finite (focus s D' A' B').finite ?_)
  filter_upwards [w] with ω z
  apply Nat.cast_le.mpr
  exact Finset.card_le_card_of_injOn g (fun _ k =>
    member.mpr (z.channel (member.mp k) d a b)) e.injOn

theorem Motion.comp {u : Site → Site} (a : Motion s f) (b : Motion s u) :
    Motion s (f ∘ u) := by
  obtain ⟨g,h,e,p,w⟩ := a
  obtain ⟨j,k,l,t,z⟩ := b
  refine ⟨g ∘ j,k ∘ h,e.comp l,t.comp p,?_⟩
  filter_upwards [w,p.quasiMeasurePreserving.ae z] with ω a b
  exact ⟨fun _ => (a.loc _).trans (congrArg f (b.loc _)),
    fun _ => (a.other _).trans (congrArg f (b.other _)),
    fun _ => (a.slab _).trans (b.slab _),fun _ v => a.valid _ (b.valid _ v),
    fun _ _ v => a.step _ _ (b.step _ _ v)⟩

theorem stay (s : ℝ) : Motion s id :=
  ⟨id,id,injective_id,MeasurePreserving.id _,ae_of_all _ fun _ =>
    ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ x => x,fun _ _ x => x⟩⟩

theorem slide (s : ℝ) (v : Site) : Motion s (fun x => x+v) := by
  refine ⟨offset v,shift v,(offset v).injective,measure_shift _ _,ae_of_all _ fun ω =>
    ⟨fun _ => rfl,?_,fun _ => rfl,?_,fun _ _ => (offset_hop ..).mp⟩⟩
  · rintro ⟨x,i,_|t⟩
    · rfl
    exact (congrArg Prod.fst (offset_jump v (base x) t)).symm
  rintro ⟨x,i,_|t⟩ a u b
  · contradiction
  obtain rfl : tickShift v t = u := Option.some.inj b
  obtain ⟨l,y⟩ := a t rfl
  refine ⟨?_,y⟩
  change x+v = t.1.1+v ∨ x+v = tip (edgeShift v t.1)
  rw [shift_tip]
  simpa [adjacent] using l

theorem rotate (s : ℝ) (d : Dir) (b : Bool) : Motion s (Frame.site d b) := by
  refine ⟨Frame.pt d b,Frame.rearrange d b,(Frame.pt d b).injective,Frame.mp ..,?_⟩
  filter_upwards [Reversal.no_ties s] with ω w
  refine ⟨fun _ => rfl,?_,fun _ => rfl,?_,fun p q => (Frame.hop_iff d b w s p q).mp⟩
  · rintro ⟨x,i,_|t⟩
    · rfl
    exact (Frame.swap d b x t.1).symm
  rintro ⟨x,i,_|t⟩ a u f
  · contradiction
  obtain rfl : Frame.ring d b t = u := Option.some.inj f
  obtain ⟨l,y⟩ := a t rfl
  exact ⟨(Frame.adjacent_iff _ _ _ _).mp l,y⟩

end Tube
end Account
end Room
end Trace
end Toth
