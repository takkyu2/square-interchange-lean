module

public import Toth.Mend
public import Toth.Stopping

/-! Translate the marked positions and the two pairings into genuine physical ports of the chosen union of cells. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

namespace Target

open Wiring Wiring.Ear

variable {I O : Type*} {s : ℝ} {D A M : Finset Site} {C : Set Site} {ω ξ : Sample}
  {c : Site → I} {v : I → Bool} {P Q : Route} {a b p q x y : Point}
  {l m r w t : List Point} {ok : Point → Prop} {index : Point → O}
  {h : Point ⊕ Point} {swap : Bool}


def affected (A : Finset Site) (c : Site → I) (p : Point) :=
  unit c p ∈ A.image c

def side (z : Point ⊕ Point) := Sum.elim id id z

def outlets (s : ℝ) (ω : Sample) (A D : Finset Site) (C : Set Site) :=
  (gates s ω A C).image (fun p => toNext D C (mirror p))

theorem outlets_bound (s : ℝ) (ω : Sample) (A D : Finset Site) (C : Set Site) :
    (outlets s ω A D C).card ≤ (gates s ω A C).card := Finset.card_image_le

theorem inside (h : p.1 ∈ A) (c : Site → I) : affected A c p :=
  Finset.mem_image.mpr ⟨_,h,rfl⟩

theorem known (u : Whole D A c) (m : p.1 ∈ D) (k : affected A c p) : p.1 ∈ A := by
  obtain ⟨x,j,t⟩ := Finset.mem_image.mp k
  exact u.2 (base x) j (in_zone.mpr ⟨m,t.symm⟩)

theorem closed (A : Finset Site) (c : Site → I) : Closed (unit c) (affected A c) :=
  fun _ _ t h => by unfold affected;rw [← t];exact h

theorem disjoint (D : Finset Site) (k : ¬affected A c p) : Disjoint (zone D c p) A :=
  Finset.disjoint_left.mpr fun z m t => k
    (Finset.mem_image.mpr ⟨z,t,(in_zone.mp m).2⟩)

theorem next_iff :
    routes s ω D C c p = h ↔
      dest s ω (zone D c p) C p = side h ∧ toNext D C (side h) = h := by
  constructor
  · rintro rfl
    have e (z : Point) : side (toNext D C z) = z := by unfold toNext;split <;> rfl
    simp only [routes,e,and_self]
  rintro ⟨m,g⟩
  rwa [routes,m]

theorem signal (u : Whole D A c)
    (a : feed s ω D C c p) (b : affected A c p)
    (e : routes s ω D C c p = h)
    (o : ∀ y, h = .inl y → ¬affected A c y) :
    mirror (side h) ∈ gates s ω A C ∧ toNext D C (side h) = h := by
  obtain ⟨t,w⟩ := next_iff.mp e
  refine ⟨mem_gates.mpr (u.edge a (known u a.mem b) ((port.end_iff a).mp t) ?_),w⟩
  by_cases f : free D C (side h)
  · exact .inl fun m => o _ (w.symm.trans (ite_eq_left f)) (inside m _)
  exact .inr f

theorem bounds (u : Whole D A c) (a : feed s ω D C c p) (b : affected A c p)
    (e : Out (affected A c) (routes s ω D C c p)) :
    routes s ω D C c p ∈ outlets s ω A D C := by
  obtain ⟨q,m,l⟩ := e
  obtain ⟨i,t⟩ := signal u a b rfl (fun _ e => (Sum.inl.inj (m.symm.trans e)) ▸ l)
  exact Finset.mem_image.mpr ⟨_,i,by rw [mirror_mirror];exact t⟩

theorem trim_exit (u : Whole D A c) (k : Starts s ω D C c a P)
    (e : Trim (affected A c) P l p r) :
    mirror (side (Ear.tip P r)) ∈ gates s ω A C ∧
      toNext D C (side (Ear.tip P r)) = Ear.tip P r := by
  obtain ⟨j,y,m,b⟩ := e.ends
  have a := k.2.1
  unfold Follows at a
  rw [m,links_split] at a
  refine signal u (k.read y (by simp [m])) b a.2.1 ?_
  cases r with
  | nil => intro y h;contradiction
  | cons x r =>
    intro v h
    obtain rfl := Sum.inl.inj h
    exact e.clear _ (.head _)

theorem trim_entry (u : Whole D A c) (k : Starts s ω D C c a P)
    (e : Trim (affected A c) P l p r) :
    p ∈ gates s ω A C := by
  have i := known u (k.read p e.head_mem).mem e.atHead
  apply mem_gates.mpr
  by_cases t : l = []
  · have a₀ : p = a := Sum.inl.inj (show (Sum.inl p : Point ⊕ Point) = .inl a from by
      rw [← k.2.2,e.inlet,t];rfl)
    exact (a₀.symm ▸ k.1 : port s ω D C p).smaller u.1 i
  cases v : l.reverse with
  | nil => exact (t (List.reverse_eq_nil_iff.mp v)).elim
  | cons y w =>
    have eq : l = w.reverse ++ [y] := by simpa using congrArg List.reverse v
    have away := disjoint D (e.away _ _ eq)
    have b := e.left k.2.1
    rw [eq,links_append] at b
    have n : routes s ω D C c y = .inl p := b.2.1
    have g := k.read y (e.sub.1.subset (by simp [eq]))
    have link : Leaves s ω D C c y p := (port.end_iff g).mp (next_iff.mp n).1
    have m := self_mem c g.mem
    exact link.1.arrive m (Finset.disjoint_right.mp away i) i
      (Finset.disjoint_left.mp away (link.1.mirror_mem m))

def two (x y : Point) (j : Bool) := if j then y else x

theorem two_injective (ne : x ≠ y) : Injective (two x y) := by
  rintro (_|_) (_|_) <;> simp [two,ne,ne.symm]

def reverseAt (swap : Bool) (h k : Point ⊕ Point) (j : Bool) :=
  mirror (side (if j == swap then h else k))

theorem requested (u : Whole D A c) (i : Starts s ω D C c a P)
    (j : Starts s ω D C c b Q) (ne : a ≠ b)
    (p₀ : Trim (affected A c) P l p r) (q₀ : Trim (affected A c) Q m q t) (sw : Bool) :
    Cue.Requests s ω A C (two p q) (reverseAt sw (Ear.tip P r) (Ear.tip Q t)) := by
  obtain ⟨x,e⟩ := trim_exit u i p₀
  obtain ⟨y,f⟩ := trim_exit u j q₀
  have n := i.ne j ne
  have is : side (Ear.tip P r) ≠ side (Ear.tip Q t) :=
    fun z => p₀.different q₀ i.2.1 j.2.1 n (by rw [← e,z,f])
  have dis : mirror (side (Ear.tip P r)) ≠ mirror (side (Ear.tip Q t)) :=
    fun z => is (by simpa using congrArg mirror z)
  refine ⟨?_,?_,two_injective (p₀.pair q₀ i.2.1 j.2.1 n),?_⟩
  · rintro (_|_)
    · exact trim_entry u i p₀
    exact trim_entry u j q₀
  · intro k
    unfold reverseAt
    split <;> assumption
  rintro (_|_) (_|_) <;> cases sw <;> simp [reverseAt,dis,dis.symm]


theorem realized (u : Whole D A c) (m : port s ξ A C p)
    (t : dest s ξ A C p = side h) (z : toNext D C (side h) = h) :
    Permit (affected A c) (routes s ξ D C c) p h ∧
    ∀ x, Visits s ξ A C p x → Ear.Detour (unit c) (affected A c) (routes s ξ D C c) p h (c x) := by
  obtain ⟨l,k,d,w⟩ := u.through m t
  rw [z] at k
  have i : Passage (affected A c) (routes s ξ D C c) p h l :=
    ⟨k,fun _ t => inside (d _ t) _⟩
  exact ⟨⟨_,i⟩,fun _ a => ⟨_,i,w _ a⟩⟩

theorem paired (u : Whole D A c) (i : Starts s ω D C c a P)
    (j : Starts s ω D C c b Q)
    (p₀ : Trim (affected A c) P l p r) (q₀ : Trim (affected A c) Q m q t)
    {n : ℕ}
    (e : Cue.Met s ω ξ A M C (two p q) (reverseAt swap (Ear.tip P r) (Ear.tip Q t)) n)
    (g : Visits s ξ A C q p.1) :
    pair (unit c) (affected A c) (routes s ξ D C c) p q (Ear.tip P r) (Ear.tip Q t) swap := by
  have p' := mem_gates.mp ((e.silent.gates_eq C).le (trim_entry u i p₀))
  have q' := mem_gates.mp ((e.silent.gates_eq C).le (trim_entry u j q₀))
  have f := e.outputs false
  have k := e.outputs true
  have r₁ := (trim_exit u i p₀).2
  have r₂ := (trim_exit u j q₀).2
  cases swap <;> simp [reverseAt,two] at f k
  · exact ⟨(realized u p' f r₁).1,(realized u q' k r₂).2 _ g⟩
  exact ⟨(realized u p' f r₂).1,(realized u q' k r₁).2 _ g⟩


end Target
end Room
end Trace
end Toth
