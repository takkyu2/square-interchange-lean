module

public import Toth.Portion

/-! Off-centre exit tests for one strip passage. A failure on both sides forces a traversal between two nested levels. -/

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

namespace Fan

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

  {r a b : Point} {U W : Set Site} {V : Point → ℕ → Set Site}
  {i j k l m h : ℕ}

  {y z v t : ℤ} {w N : ℕ} {u : Site}

def hall (m r : ℕ) (y : ℤ) : Finset Site :=
  Finset.Ioo (0:ℤ) m ×ˢ Finset.Ioo (y-r) (y+r)

def north (m r : ℕ) (y : ℤ) := {x : Site | 0 < x.1 ∧ x.1 < m ∧ x.2 = y+r}
def south (m r : ℕ) (y : ℤ) := {x : Site | 0 < x.1 ∧ x.1 < m ∧ x.2 = y-r}
def front (m r : ℕ) (y : ℤ) := {x : Site | x.1 = m ∧ y-r < x.2 ∧ x.2 < y+r}

def raise (m r : ℕ) (y : ℤ) := north m r y ∪ front m r y
def drop (m r : ℕ) (y : ℤ) := south m r y ∪ front m r y

@[simp] theorem hall_iff : u ∈ hall m n y ↔
    (0 < u.1 ∧ u.1 < m) ∧ y-n < u.2 ∧ u.2 < y+n := by
  simp [hall]

def halfPlane := {x : Site | 0 < x.1}

def InStream (s : ℝ) (ω : Sample) (m : ℕ) (y : ℤ) (p : Point) :=
  (mirror p).1 = (0,y) ∧ p.1 = (1,y) ∧ p.2.1 < pieces s ∧ Inlet s ω halfPlane p ∧
    ∃ q, Segment s ω halfPlane p q ∧ (m:ℤ) ≤ q.1.1

def source (s : ℝ) (m : ℕ) (y : ℤ) (ω : Sample) :=
  (passes s ω (0,y) Frame.east m).image (landing (0,y) Frame.east)

theorem source_in (l : p ∈ source s m y ω) : InStream s ω m y p := by
  obtain ⟨k,i,rfl⟩ := Finset.mem_image.mp l
  obtain ⟨a,q,b,e⟩ := mem_passes.mp i
  exact ⟨(adj_move _ _).2,by simp [landing,Frame.east,move,step],a.1,a.inlet,
    q,⟨a.inlet.2.1,b⟩,by simpa [coord,Frame.east,axis] using e⟩

theorem amount (s : ℝ) (m : ℕ) (y : ℤ) (ω : Sample) :
    ((source s m y ω).card:ℝ) = Trace.count s (0,y) Frame.east m ω := by
  unfold source Trace.count
  rw [Finset.card_image_of_injective _ (fun _ _ h => (landing_injective h).2)]

theorem approach (g : InStream s ω m y p) (m₀ : 2 ≤ m)
    (l : z-(n:ℤ) < y) (h : y < z+n) : Room.port s ω (hall m n z) ∅ p := by
  refine enter g.2.2.2.1.1 g.2.2.1 ?_ ?_
  · rw [g.2.1,hall_iff];exact ⟨⟨by simp,by simp;omega⟩,l,h⟩
  simp [g.1]

theorem side (g : InStream s ω m y p) (a : Room.port s ω (hall m n z) ∅ p)
    {q : Point} (e : dest s ω (hall m n z) ∅ p = q) :
    q.1 ∈ front m n z ∨ q.1 ∈ north m n z ∨ q.1 ∈ south m n z := by
  obtain ⟨r,b,j⟩ := g.2.2.2.2
  have t := b.exit a (by rw [hall_iff];omega)
  have l := t.1
  rw [e] at l
  have v : 0 < q.1.1 := l
  obtain ⟨k,_,f,w⟩ := final_track (a.end_iff.mp e).1
  have d : k.1 ∈ hall m n z := f.end_mem a.inside
  have u : q.1 ∉ hall m n z := e ▸ done a
  have o := mirror_step w.valid
  rw [(Reverse.pair w).1] at o
  rw [hall_iff] at d u
  simp only [front,north,south,Set.mem_ofPred_eq]
  unfold span at o
  omega

def depth (n w j : ℕ) := 4*n+8*w*j
def screen (n w j : ℕ) := depth n w j + 4*w
def band (n w : ℕ) (p : Point) (j : ℕ) : Set Site :=
  {x | 0 < x.1 ∧ x.1 < 64*(n:ℤ) ∧
    p.1.2-(depth n w j + 8*w:ℕ) < x.2 ∧ x.2 < p.1.2+(depth n w j+8*w:ℕ)}

theorem window (g : InStream s ω (64*n) y p) (l : y-3*(w:ℤ) ≤ z) (a : z ≤ y+3*(w:ℤ)) :
    (hall (64*n) (screen n w j) z : Set Site) ⊆ band n w p j := by
  intro u k
  simp only [Finset.mem_coe,hall_iff,screen] at k
  simp [band,g.2.1];omega

theorem frame (g : InStream s ω (64*n) y p) (a : 0 ≤ y) (b : y < n)
    (r : w*N ≤ n) (t : j < N) :
    band n w p j ⊆ (square (64*n) : Set Site) := by
  have l := (Nat.mul_le_mul_left w t).trans r
  intro u q
  simp only [band,Set.mem_ofPred_eq,g.2.1,depth] at q
  rw [Finset.mem_coe,square_iff]
  rw [show 8*w*j = 8*(w*j) by ring] at q
  rw [Nat.mul_succ] at l
  omega

theorem outer (g : InStream s ω (64*n) y p) (u : Site)
    (a : depth n w j + y ≤ u.2 ∨ u.2 ≤ y-(depth n w j:ℤ)) (t : i < j) :
    u ∉ band n w p i := by
  have l := Nat.mul_le_mul_left (8*w) t
  rw [Nat.mul_succ] at l
  simp only [band,Set.mem_ofPred_eq,g.2.1,depth] at *
  omega


def upwards (s : ℝ) (m r : ℕ) (y v : ℤ) :=
  stream s (hall m r (y+v)) {(0,y)} (raise m r (y+v))

def downwards (s : ℝ) (m r : ℕ) (y v : ℤ) :=
  stream s (hall m r (y-v)) {(0,y)} (drop m r (y-v))

def Qualifies (s : ℝ) (ω : Sample) (n w j : ℕ) (v : ℤ) (p : Point) :=
  p ∈ upwards s (64*n) (screen n w j) p.1.2 v ω ∨
  p ∈ downwards s (64*n) (screen n w j) p.1.2 v ω

theorem double (g : InStream s ω (64*n) y p) (a : 0 ≤ y) (b : y < n)
    (r : w*N ≤ n) (t : j < N) (hw : 0 < w) (v₀ : 0 ≤ v) (v₁ : v ≤ 3*w)
    (miss : ¬Qualifies s ω n w j v p) :
    Episode s ω halfPlane (band n w) 64 n p j := by
  have hn : 0 < n := by omega
  have f : 2 ≤ 64*n := by omega
  let R := screen n w j
  have h : (R:ℤ) = (depth n w j:ℤ)+4*w := by simp [R,screen]
  have e : (4:ℤ)*n ≤ depth n w j := by unfold depth;omega
  have u := approach g f (z := y+v) (n := R) (by omega) (by omega)
  have d := approach g f (z := y-v) (n := R) (by omega) (by omega)
  let A := dest s ω (hall (64*n) R (y+v)) ∅ p
  let B := dest s ω (hall (64*n) R (y-v)) ∅ p
  rw [Qualifies,g.2.1] at miss
  have u' : A.1 ∈ south (64*n) R (y+v) := by
    rcases side g u rfl with m|m|m
    · exact (miss (.inl (member.mpr ⟨u,g.1,.inr m⟩))).elim
    · exact (miss (.inl (member.mpr ⟨u,g.1,.inl m⟩))).elim
    exact m
  have d' : B.1 ∈ north (64*n) R (y-v) := by
    rcases side g d rfl with m|m|m
    · exact (miss (.inr (member.mpr ⟨d,g.1,.inr m⟩))).elim
    · exact m
    exact (miss (.inr (member.mpr ⟨d,g.1,.inl m⟩))).elim
  obtain ⟨x₁,x₂,x₃⟩ := u'
  obtain ⟨y₁,y₂,y₃⟩ := d'
  have xa : A.1 ∈ band n w p j := by simp only [band,g.2.1,mem_ofPred_eq];omega
  have ya : B.1 ∈ band n w p j := by simp only [band,g.2.1,mem_ofPred_eq];omega
  have α := journey_segment u rfl (window g (by omega) (by omega)) xa
  have β := journey_segment d rfl (window g (by omega) (by omega)) ya
  apply Segment.episode α β g.2.2.2.1 (fun _ k => k.1) (frame g a b r t)
  · intro i l
    exact ⟨outer g A.1 (.inr (by omega)) l,outer g B.1 (.inl (by omega)) l⟩
  · exact ⟨(true,true),by change A.1.2 + 2*(n:ℤ) ≤ B.1.2;omega⟩
  exact ⟨(false,true),by change -B.1.2 + 2*(n:ℤ) ≤ -A.1.2;omega⟩


end Fan
end Tube
end Account
end Room
end Trace
end Toth
