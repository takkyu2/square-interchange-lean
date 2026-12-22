module

public import Toth.NestedPass

/-! A first switch in the inner band preserves both outer loops. A second one in the middle band misses the reserved prefix. -/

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

namespace Passage

open Ear Pace Renewal Renewal.Layout Renewal.KeyEdit Real Filter Course.Bars
variable {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {C A W : Set Site}
  {lab : Site → Site} {p q z : Point} {x y w : Site} {l m n j k i r h d a N M : ℕ}
  {P Q F G R : Route} {H U V : Finset Site} {u t b e : List Point}
  {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}
  {z₀ : Point × Point} {R₀ R₁ : Event} {τ : Survey L}
  {E Y S : Set Sample} {ρ : Measure Sample}


def band (L : Lattice k D) (n r : ℕ) : Set Site := {p | L.anchor p ∈ square (r*n)}

def sight (L : Lattice k D) (σ : Site → Fin (k+1)) (n r : ℕ) (H : Finset Site) :=
  Layout.visible (owner L σ) (Layout.screen (band L n r)) H

def Close (D : Finset Site) (lab : Site → Site) (n r : ℕ) (p : Point) :=
  ∃ z ∈ region D lab (unit lab p), z ∈ square (r*n)

theorem Close.enlarge (h : Close D lab n r p) (e : r ≤ m) : Close D lab n m p := by
  obtain ⟨a,b,c⟩ := h
  exact ⟨a,b,square_mono (Nat.mul_le_mul_right _ e) c⟩

theorem Close.near (h : Close D lab n r p) (e : p ∈ t) :
    Near (unit lab) (region D lab) (r*n) t := by
  obtain ⟨x,d,a⟩ := h
  exact ⟨x,⟨_,List.mem_map.mpr ⟨_,e,rfl⟩,d⟩,a⟩

theorem in_band (u : unit (owner L σ) p ∈ L.labels)
    (h : unit (owner L σ) p ∈ band L n r) : Close D (owner L σ) n r p :=
  ⟨_,seated u,h⟩

theorem seen (v : Starts s ω D C (owner L σ) q Q) (e : p ∈ Q.letters)
    (h : sight L σ n r H p = true) : Close D (owner L σ) n r p :=
  in_band (wins L σ (v.read _ e).mem).label (of_decide_eq_true h).1

theorem before_letter (h : b ++ p :: t = u ++ e) (a : p ∉ u) : ∃ v, b = u ++ v := by
  induction u generalizing b with
  | nil => exact ⟨_,rfl⟩
  | cons j u ih =>
    cases b with
    | nil => exact (a (List.mem_cons.mpr (.inl (List.cons.inj h).1))).elim
    | cons i b =>
      obtain ⟨rfl,q⟩ := List.cons.inj h
      obtain ⟨v,rfl⟩ := ih q (fun l => a (List.mem_cons_of_mem _ l))
      exact ⟨v,rfl⟩

theorem Front.stays (f : Front D lab n t) (g : t = u ++ p::e) (h : Close D lab n 2300 p)
    (l : List Point) : Front D lab n (u ++ l) := by
  obtain ⟨a,b,z,m,r⟩ := f
  obtain ⟨v,rfl⟩ := before_letter (g.symm.trans z) (fun i => m (h.near i))
  exact ⟨a,v++l,List.append_assoc ..,m,r⟩

theorem Back.stays (f : Back D lab n t) (g : t = u ++ p::e) (h : Close D lab n 630 p)
    (l : List Point) : Shield D lab n 2250 (l ++ e) := by
  obtain ⟨a,b,z,m,r⟩ := f
  exact Rim.mono r (touched_mono fun i hi => List.mem_append_right _
    (other_side (g.symm.trans z) (fun i => m (h.near i)) i hi))

theorem first_turn (v : Starts s ω D C (owner L σ) q Q) (f : Nest D (owner L σ) n Q.letters)
    (e : Exchange (unit (owner L σ)) (sight L σ n 630 H) P Q F G) :
    Shield D (owner L σ) n 2250 F.letters ∧ Front D (owner L σ) n G.letters := by
  obtain ⟨a,x,b,d,y,l,_,o,w,rfl,rfl⟩ := e
  have h := seen v (by simp [o] : y ∈ Q.letters) w.2.1
  exact ⟨by simpa using f.2.2.stays o h (a++[x]),
    f.2.1.stays o (h.enlarge (by decide)) (y::b)⟩

theorem last_turn (v : Starts s ω D C (owner L σ) q Q)
    (e : Exchange (unit (owner L σ)) (sight L σ n 4200 H) P Q F G) :
    Hits D (owner L σ) (Balance.disc n) G.letters := by
  obtain ⟨_,_,_,_,y,_,_,o,w,rfl,rfl⟩ := e
  exact (seen v (by simp [o] : y ∈ Q.letters) w.2.1).near (by simp)

structure Venue (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge)
    (s : ℝ) (n m : ℕ) : Prop where
  thin : 56*k ≤ n
  safe : safety k g ≤ n
  budget : reachCap k m ≤ n
  inside : square (4201*n) ⊆ D
  deep : Inset D (owner L σ) (Balance.disc n) n

theorem Venue.interior (v : Venue L σ g s n m) (l : r ≤ 4200) :
    Interior L σ g s (band L n r) :=
  Layout.interior v.inside v.safe (fun _ u => square_mono (Nat.mul_le_mul_right _ l) u) _ _

theorem Venue.buffer (v : Venue L σ g s n m) (hr : h+2 ≤ r)
    (d : y ∈ region D (owner L σ) x) (b : y ∈ square (h*n)) :
    Buffered L (band L n r) m x := by
  intro p _ j
  have t := Balance.swept v.thin v.budget d j
  have w := Nat.mul_le_mul_right n hr
  rw [Nat.add_mul] at w
  unfold span at t
  rw [square_iff] at b
  exact square_iff.mpr (by omega)

def Defect (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge) (s : ℝ)
    (n m r : ℕ) (ω : Sample) (P Q : Route) :=
  let lab := owner L σ
  let Z := Layout.hidden L σ g s ω
  let V := Layout.screen (band L n r)
  Layout.blocked lab V Z P Q ∧ ∃ x, HiddenContact lab V Z P Q x ∧ Buffered L (band L n r) m x

theorem Venue.find (v : Venue L σ g s n m) (e : h+2 ≤ r) (l : r ≤ 4200)
    (a : Starts s ω D C (owner L σ) p P) (u : p.1 ∈ square (64*n)) (t : P.terminal.1 ∉ D)
    (f : Shield D (owner L σ) n h Q.letters) :
    Defect L σ g s n m r ω P Q ∨
      Contact (unit (owner L σ))
        (P.letters.filter (sight L σ n r (Layout.hidden L σ g s ω)))
        (Q.letters.filter (sight L σ n r (Layout.hidden L σ g s ω))) := by
  apply or_iff_not_imp_right.mpr
  intro b
  obtain ⟨u₀,w⟩ := Ear.thin (unit (owner L σ)) (Layout.screen (band L n r)
    (Layout.hidden L σ g s ω)) P.letters
  have s₀ : square (h*n) ⊆ D := (square_mono (Nat.mul_le_mul_right n (by omega : h ≤ 4201))).trans v.inside
  obtain ⟨x,y,d,q,z,j,k,_⟩ :=
    w.counted a.thread f (connected_rooms L σ) (area_partition _ _) u (fun g => t (s₀ g)) b
  have i := v.buffer e j k
  exact ⟨b,x,⟨Balance.invisible i j d,u₀,w,y,q⟩,i⟩

theorem Defect.actual (w : Defect L σ g s n m r ω P Q)
    (v : Layout.Family s g a k N M) (t : ω ∈ withinCap L σ g s m) :
    ∃ (S B : Finset Site) (j : ℕ), g.b ≤ j ∧ j < m ∧ FixedPlan L σ g s S B j ω ∧
      (∀ p ∈ repairBody L g S B, p ∈ band L n r) ∧
      ∃ V, Marked (owner L σ) (precinct L σ (repairBody L g S B)) (Layout.screen (band L n r))
        (Layout.hidden L σ g s ω) P Q V := by
  obtain ⟨b,x,d,l⟩ := w
  obtain ⟨S,B,p,q,r'⟩ := d.repair v.regular
  have light := l.opens v t p
  exact ⟨S,B,_,q,withinCap.limit t v.regular p,⟨⟨_,p⟩,rfl⟩,
    fun _ u => (of_decide_eq_true (light.1 _ u)).1,d.marked b region_le r'⟩

end Passage
end Tube
end Account
end Room
end Trace
end Toth
