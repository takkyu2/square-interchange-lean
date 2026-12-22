module

public import Toth.Stitch
public import Toth.Early

/-! Recoverable routing changes act on entire physical excursions from the cut set. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Wiring

variable {A B : Type*} {f : A → A ⊕ B} {p q : Path A B} {x : A}
  {l : List A} {b : B}

theorem Links.suffix_of_mem (h : Links f l (.inr b)) (e : x ∈ l) :
    ∃ u, Links f (x::u) (.inr b) ∧ u.length < l.length := by
  obtain ⟨v,u,rfl⟩ := List.append_of_mem e
  exact ⟨u,(links_append.mp h).2,by simp; omega⟩

theorem Links.nodup (h : Links f l (.inr b)) : l.Nodup := by
  induction l with
  | nil => simp
  | cons y l ih =>
    apply List.nodup_cons.mpr
    refine ⟨fun e => ?_,ih h.2⟩
    obtain ⟨u,g,hu⟩ := h.2.suffix_of_mem e
    have a : (⟨y::l,b⟩ : Path A B) = ⟨y::u,b⟩ := Follows.unique h g rfl
    have := List.cons.inj (Path.mk.inj a).1
    exact hu.ne (congrArg List.length this.2.symm)

theorem Follows.disjoint (h : Follows f p) (k : Follows f q) (e : p.terminal ≠ q.terminal) :
    p.letters.Disjoint q.letters := by
  apply List.disjoint_left.mpr
  intro x hx ex
  obtain ⟨a,g,_⟩ := Links.suffix_of_mem h hx
  obtain ⟨b,j,_⟩ := Links.suffix_of_mem k ex
  have u : (⟨x::a,p.terminal⟩ : Path A B) = ⟨x::b,q.terminal⟩ := Follows.unique g j rfl
  exact e (Path.mk.inj u).2

theorem Follows.pair_nodup (h : Follows f p) (k : Follows f q) (e : p.terminal ≠ q.terminal) :
    (p.letters ++ q.letters).Nodup :=
  List.nodup_append'.mpr ⟨Links.nodup h,Links.nodup k,h.disjoint k e⟩

theorem Follows.three_nodup {r : Path A B} (h : Follows f p) (k : Follows f q) (j : Follows f r)
    (e : p.terminal ≠ q.terminal) (a : p.terminal ≠ r.terminal) (b : q.terminal ≠ r.terminal) :
    ((p.letters ++ r.letters) ++ q.letters).Nodup := by
  refine List.nodup_append'.mpr ⟨h.pair_nodup j a,Links.nodup k,List.disjoint_left.mpr ?_⟩
  intro x hx hy
  rcases List.mem_append.mp hx with u|u
  · exact List.disjoint_left.mp (h.disjoint k e) u hy
  exact List.disjoint_left.mp (j.disjoint k b.symm) u hy

end Wiring

namespace Trace
namespace Room

open Wiring Dial

abbrev Route := Wiring.Path Point Point

variable {I : Type*} {c : Site → I} {D : Finset Site} {C : Set Site} {s : ℝ} {ω : Sample}
    {p q r : Point} {l : List Point} {a b d : Route}

def Starts (s : ℝ) (ω : Sample) (D : Finset Site) (C : Set Site) (c : Site → I)
    (p : Point) (a : Route) :=
  port s ω D C p ∧ Follows (routes s ω D C c) a ∧ inlet a = .inl p

theorem Starts.shape (h : Starts s ω D C c p a) :
    ∃ l, a.letters = p::l ∧ Stitch s ω D C c p a.terminal l := by
  rcases a with ⟨_|⟨x,l⟩,z⟩
  · have e := h.2.2
    contradiction
  obtain rfl : x = p := Sum.inl.inj h.2.2
  exact ⟨l,rfl,from_links (h.1.feed_in _) h.2.1⟩

theorem Starts.end_eq (h : Starts s ω D C c p a) :
    a.terminal = dest s ω D C p := by
  obtain ⟨_,_,k⟩ := h.shape
  exact (h.1.end_iff.mpr ⟨k.trip,k.finish⟩).symm

theorem Starts.unique (h : Starts s ω D C c p a) (k : Starts s ω D C c p b) :
    a = b := h.2.1.unique k.2.1 (h.2.2.trans k.2.2.symm)

theorem Starts.ne (h : Starts s ω D C c p a) (k : Starts s ω D C c q b) (e : p ≠ q) :
    a.terminal ≠ b.terminal := by
  rw [h.end_eq,k.end_eq]
  exact fun t => e (dest_inj _ _ _ _ h.1 k.1 t)

theorem Starts.thread (h : Starts s ω D C c p a) :
    Planar.Thread (unit c) (region D c) ∅ a.letters p.1 a.terminal.1 := by
  obtain ⟨l,e,k⟩ := h.shape
  rw [e]
  exact k.thread h.1.inside (by simp [span])

theorem Starts.read (h : Starts s ω D C c p a) : ∀ r ∈ a.letters, feed s ω D C c r := by
  obtain ⟨l,e,k⟩ := h.shape
  rw [e]
  exact k.read (h.1.feed_in _)

theorem port.start (h : port s ω D C p) (c : Site → I) :
    ∃ a : Route, Starts s ω D C c p a := by
  obtain ⟨l,k⟩ := h.destination.2.stitch c h.stop
  exact ⟨⟨p::l,_⟩,h,k.links (h.feed_in c),rfl⟩

theorem area_partition (D : Finset Site) (c : Site → I) : Planar.Partitioned (region D c) := by
  intro u v x hu hv
  exact (zone_fiber hu).symm.trans (zone_fiber hv)

end Room
end Trace
end Toth
