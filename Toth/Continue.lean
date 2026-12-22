module

public import Toth.Keyring
public import Toth.Blank

/-! A measurable continuation test with all its positions and outlets read from the final set of keys. -/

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

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D A : Finset Site} {C : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d : ℕ} {K : ℝ≥0∞}


open Ear
variable {n : ℕ} [NeZero n] {b a : Point} {keep : Finset Point → Point → Bool}
  {want : Finset Point → (Point → Point ⊕ Point) → Prop}
  {J : Finset Edge} {G : Finset Site → ℕ → Set Sample} {v : I → Bool}


def ContinueAt (D A : Finset Site) (C : Set Site) (c : Site → I) (a b : Point)
    (keep : Finset Point → Point → Bool) (d n : ℕ) [NeZero n]
    (want : Finset Point → (Point → Point ⊕ Point) → Prop) (R : Log) : Prop :=
  let U := outsideKeys c A (keys R)
  ∃ (L : List (Job Point)) (g z : Point → Point ⊕ Point) (v : I → Bool),
    (∀ z, ¬Target.affected A c z → keep (keys R) z = v (unit c z)) ∧
    L.length ≤ d ∧ Accepted c (Target.mask A c v) R L ∧
    SeriesOf (unit c) L (mapOf D C R) g ∧ want (keys R) g ∧
    (∀ x, ¬Target.affected A c x → mapOf D C R x = z x) ∧
    ∃ code : ↥(sockets D C d (keys R) A) → Option (Fin n),
      Coded (unit c) (keep (keys R)) (Target.affected A c) (.inl a) (.inl b) (allowed c n U)
        (labelOf c n U) code z g

def resumeAt (s : ℝ) (D A : Finset Site) (C : Set Site) (c : Site → I) (a b : Point)
    (keep : Finset Point → Point → Bool) (d n : ℕ) [NeZero n]
    (want : Finset Point → (Point → Point ⊕ Point) → Prop) :=
  {ξ | ContinueAt D A C c a b keep d n want (data s D C c ξ)}

theorem resume_meas : MeasurableSet (resumeAt s D A C c a b keep d n want) :=
  (Set.to_countable {R | ContinueAt D A C c a b keep d n want R}).measurableSet.preimage (data_meas s D C c)

def Seats (s : ℝ) (D A : Finset Site) (C : Set Site) (c : Site → I) (v : I → Bool)
    (keep : Finset Point → Point → Bool) (ξ : Sample) (x : Point) :=
  (∀ z, unit c z = unit c x → keep (keys (data s D C c ξ)) z = true) ∧
  ∀ z, ¬Target.affected A c z → keep (keys (data s D C c ξ)) z = v (unit c z)

theorem resume {P Q : Route} {e : List Point} {sw : Bool}
    (f : Starts s ω D C c a P) (h : Starts s ω D C c b Q) (ne : a ≠ b) (u : Whole D A c)
    (z : Thin (unit c) v P.letters e)
    (miss : ¬ Contact (unit c) (P.letters.filter (lit (unit c) v)) (Q.letters.filter (lit (unit c) v)))
    (pp : ¬Free (Target.affected A c) e) (qq : ¬Free (Target.affected A c) Q.letters)
    (r : BoundedKeys s ω D C c v n) (t : (Target.outlets s ω A D C).card ≤ d)
    (ok : ∀ (ξ : Sample) g, Cue.Silent s A ω ξ → Ends g P Q sw →
      (∃ x e, Expose (unit c) (keep (keys (data s D C c ξ))) (.inl a) (.inl b) g x e ∧
        Target.affected A c x) → want (keys (data s D C c ξ)) g) :
    ∃ X Y : Bool → Point, Cue.Requests s ω A C X Y ∧ ∀ ξ M m,
      Cue.Met s ω ξ A M C X Y m → Visits s ξ A C (X true) (X false).1 →
      Seats s D A C c v keep ξ (X false) → ξ ∈ resumeAt s D A C c a b keep d n want := by
  obtain ⟨X,Y,L,x,y,run⟩ := Target.outside f h ne u z miss pp qq
    (positions c n _) (fun _ => r.eligible A) sw
  refine ⟨_,_,x,?_⟩
  intro ξ M m edit pt lit
  obtain ⟨w,p⟩ := run ξ M m edit pt
  obtain ⟨g,l,e,c₀⟩ := p _ lit.1 lit.2
  change ContinueAt D A C c a b keep d n want (data s D C c ξ)
  unfold ContinueAt
  refine ⟨L,g,routes s ω D C c,v,lit.2,y.trans t,entry_accepted w,?_,ok ξ g edit.silent e ?_,?_,?_⟩
  · rwa [read_map]
  · obtain ⟨_,x,m,l,p,_⟩ := c₀
    exact ⟨x,m,l,p⟩
  · rw [read_map]
    exact (Target.remains edit.silent D C c).1
  rw [sockets_eq edit.silent u t,outside_eq edit.silent]
  exact c₀

end Account
end Room
end Trace
end Toth
