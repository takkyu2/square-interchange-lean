module

public import Toth.Portal

/-! A missed visible contact yields an invisible common cell at a positive distance from both cuts. -/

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

namespace Course

namespace Bars

namespace Post

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {D' : Finset Site} {A' B' : Set Site} {f : Site → Site} {i j k h : ℕ}

variable {a b r u : Bar} {Z : List Bar} {ξ η α β x y : Site} {pos : Bool}

open Filter Toth.Dyadic
variable {u₀ v₀ : ℕ}



variable {X Y z z' : Site} {u v : Point} {F G R₀ : Route}
  {V V' : Finset Point → I → Bool} {S : Set Sample} {J : Finset Edge} {K : ℝ≥0∞}
  {B M δ Z α ε : ℝ}

open Ear Seal


def litAt (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I)
    (V : Finset Point → I → Bool) (ω : Sample) :=
  visibility s D C c (maskOf c V) ω

def Miss (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I)
    (V : Finset Point → I → Bool) (ω : Sample) (P Q : Route) :=
  let k := litAt s D C c V ω
  ¬ Contact (unit c) (P.letters.filter k) (Q.letters.filter k)

def Hot (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I)
    (V : Finset Point → I → Bool) (p q : Point) (S : Set Sample) (H : Set Site)
    (spec : Point → Point → Prop) :=
  {ω ∈ S |
    let v := V (keys (data s D C c ω))
    ∃ (P Q : Route) (e : List Point), Starts s ω D C c p P ∧ Starts s ω D C c q Q ∧
      spec P.terminal Q.terminal ∧ Thin (unit c) v P.letters e ∧ Miss s D C c V ω P Q ∧
      ∃ i ∈ e.map (unit c), v i = false ∧ i ∈ Q.letters.map (unit c) ∧
        ∃ z ∈ region D c i, z ∈ H}

def ring (z : Site) (n : ℕ) := around z (400*n) \ around z (64*n)

theorem collide {spec : Point → Point → Prop} (net : Network (region D c))
    (t : Starts s ω D C c p P) (r : Starts s ω D C c q Q)
    (l : spec P.terminal Q.terminal) (a : ω ∈ S)
    (w : surrounds z (touched (unit c) (region D c) Q.letters) (64*n) (400*n))
    (b : (p.1 ∈ around z (64*n) ∧ P.terminal.1 ∉ around z (400*n)) ∨
      (P.terminal.1 ∈ around z (64*n) ∧ p.1 ∉ around z (400*n)))
    (k : Miss s D C c V ω P Q) : ω ∈ Hot s D C c V p q S (ring z n) spec := by
  let v := V (keys (data s D C c ω))
  obtain ⟨e,h⟩ := thin (unit c) v P.letters
  refine ⟨a,P,Q,e,t,r,l,h,k,?_⟩
  let H := insert P.terminal.1 (insert p.1 (touched (unit c) (region D c) e))
  have m := (h.thread t.thread).walk net (V := H) (empty_subset _)
    (fun _ u => .inr (.inr u)) (.inr (.inl rfl)) (.inl rfl)
  have j : ∃ x ∈ touched (unit c) (region D c) Q.letters,
      x ∈ H ∧ x ∈ around z (400*n) ∧ x ∉ around z (64*n) := by
    rcases b with ⟨i,o⟩|⟨i,o⟩
    · exact w.blocks i o m
    exact w.blocks i o m.flip
  obtain ⟨x,⟨i,y,g⟩,u,y',o⟩ := j
  rcases u with rfl|rfl|⟨i',d,a⟩
  · rcases b with ⟨_,l⟩|⟨l,_⟩ <;> contradiction
  · rcases b with ⟨_,l⟩|⟨l,_⟩ <;> contradiction
  obtain rfl := area_partition D c _ _ _ g a
  exact ⟨_,d,Bool.eq_false_iff.mpr fun t => k (h.compare.mpr ⟨_,d,t,y⟩),y,x,g,y',o⟩

theorem off_boundary (t : Room.port s ω (arena n) C p) (e : ¬timeZero p) (a : 0 < n) :
    p.1 ∉ nearSet n := by
  intro y
  rcases t with h|⟨k,z,_,_,d,rfl⟩
  · exact e h.2.2
  apply d.1
  apply buffered a y
  change span (dst (arena n) z.1) (src (arena n) z.1) ≤ 5*n
  have w : span (dst (arena n) z.1) (src (arena n) z.1) ≤ 1 := by
    unfold src dst
    split <;> simp [span,tip] <;> cases z.1.2 <;> decide
  omega

def Local (D : Finset Site) (c : Site → I) (V : Finset Point → I → Bool) (U : Set Site) :=
  ∀ E x, x ∈ E → x.1 ∈ D → V E (unit c x) = true → ∃ z ∈ region D c (unit c x), z ∈ U

theorem saved (t : Starts s ω (arena n) C c p Q) (a : Double n c Q.letters)
    (f : Local (arena n) c V (around (floor n) (500*n)))
    (w : Exchange (unit c) (litAt s (arena n) C c V ω) P Q F G) :
    surrounds (ceiling n) (touched (unit c) (region (arena n) c) F.letters) (64*n) (400*n) ∧
      Hits (arena n) c (nearSet n) G.letters := by
  obtain ⟨p,x,q,l,y,d,_,h,o,rfl,rfl⟩ := w
  have j := t.read y (by simp [h])
  obtain ⟨z,hz,u⟩ := f _ _ (source_mem.mpr j) j.mem o.2.1
  obtain ⟨l',w,k,g,r⟩ := a.2
  have b : y ∉ w := fun e => g ⟨z,⟨unit _ y,List.mem_map.mpr ⟨_,e,rfl⟩,hz⟩,u⟩
  exact ⟨r.mono (touched_mono fun i hi => List.mem_append_right _
    (List.mem_cons_of_mem _ (other_side (h.symm.trans k) b i hi))),
    z,⟨unit _ y,by simp,hz⟩,Or.inl u⟩

theorem returns_near (t : Starts s ω (arena n) C c p P)
    (f : Local (arena n) c V (around (ceiling n) (500*n)))
    (w : Exchange (unit c) (litAt s (arena n) C c V ω) P Q F G) :
    Hits (arena n) c (nearSet n) F.letters := by
  obtain ⟨p,x,q,l,y,d,h,_,o,rfl,rfl⟩ := w
  have j := t.read x (by simp [h])
  obtain ⟨z,hz,u⟩ := f _ _ (source_mem.mpr j) j.mem o.1
  exact ⟨z,⟨unit _ x,by simp,hz⟩,Or.inr u⟩

end Post
end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
