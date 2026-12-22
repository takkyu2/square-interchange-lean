module

public import Toth.Across

/-! Separate the sites at successive levels by using fewer grid lines. Each pair can then be charged once, regardless of the local orientation. -/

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

namespace Sprint

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {U W C H : Set Site}
    {c : Site → I} {p q z u : Point} {x y a b : Site} {l m n j k i r h : ℕ}
    {P Q F G : Route} {d : Dir} {v : Choice}


open Course.Bars.Post Marks Marks.Arms Divider
variable {w : Site × Dir} {σ : Site → Site} {τ : Point → Point} {α t Z : ℝ}


def court (v : Choice) (n : ℕ) :=
  (square (3*n)).filter fun x => level v n < coord v.1 x ∧ coord v.1 x < level v n + n

theorem on_court : x ∈ court v n ↔
    x ∈ square (3*n) ∧ level v n < coord v.1 x ∧ coord v.1 x < level v n + n :=
  Finset.mem_filter

theorem buffer_deep (t : ∀ y, span x y ≤ 4*k+1 → y ∈ D) : Deep D k x := by
  intro s ω p h
  rcases h with e|⟨i,u,a,b,r,rfl⟩
  · exact e.2.1.elim
  by_contra! o
  have w : span (src D u.1) (dst D u.1) ≤ 1 := by
    unfold src dst
    split <;> simp [span,tip] <;> cases u.1.2 <;> decide
  apply r.1
  apply t
  have b₁ := o (false,false)
  have b₂ := o (false,true)
  have b₃ := o (true,false)
  have b₄ := o (true,true)
  simp [coord,axis,entry] at b₁ b₂ b₃ b₄
  unfold span at w ⊢
  omega

theorem projection_change (d : Dir) (x y : Site) :
    coord d y ≤ coord d x + span x y := by
  rcases d with ⟨_|_,_|_⟩ <;> simp only [coord,axis,span,Bool.false_eq_true,↓reduceIte] <;> omega

def station (v : Choice) (n m i : ℕ) : ℤ :=
  level v n + ↑(n/4) + ↑(65536*(m*i))

theorem margins (z : 0 < m) (t : n = m*(1048576*r)) (h : i < r) :
    1048576*m ≤ n ∧ level v n + ↑(n/4) ≤ station v n m i ∧
      station v n m i ≤ level v n + ↑(n/2) := by
  have f : n = 1048576*(m*r) := by rw [t];ring
  have j := Nat.mul_le_mul_left m (show i+1 ≤ r by omega)
  rw [Nat.mul_succ] at j
  unfold station
  omega

theorem interior (z : 0 < m) (t : n = m*(1048576*r)) (h : i < r) (b : 64*k ≤ n)
    (a : x ∈ square (2*n+1)) (e : coord v.1 x = station v n m i)
    (j : span x y ≤ 30002*m) :
    y ∈ court v n ∧ Deep (court v n) k y := by
  obtain ⟨g,u,l⟩ := margins (v := v) z t h
  have f (q) (d : span y q ≤ 4*k+1) : q ∈ court v n := by
    have w : span x q ≤ 30002*m + (4*k+1) := by unfold span at j d ⊢;omega
    have w' : span q x ≤ 30002*m + (4*k+1) := by unfold span at w ⊢;omega
    have a₁ := projection_change v.1 x q
    have a₂ := projection_change v.1 q x
    rw [on_court]
    refine ⟨?_,by omega,by omega⟩
    simp [square] at a ⊢
    unfold span at w
    omega
  exact ⟨f _ (by simp [span]),buffer_deep f⟩

def nearLevel (v : Choice) (n m i : ℕ) (y : Site) :=
  ∃ x ∈ square (2*n+1), coord v.1 x = station v n m i ∧ span x y ≤ 30002*m

theorem separated (h : 0 < m) (a : nearLevel v n m i y) (b : nearLevel v n m j y) : i = j := by
  obtain ⟨x,_,e,t⟩ := a
  obtain ⟨z,_,f,u⟩ := b
  have w : span x z ≤ 60004*m := by unfold span at t u ⊢;omega
  have w' : span z x ≤ 60004*m := by unfold span at w ⊢;omega
  have a₁ := projection_change v.1 x z
  have a₂ := projection_change v.1 z x
  unfold station at e f
  by_contra k
  rcases lt_or_gt_of_ne k with b|b
  · have l := Nat.mul_le_mul_left m (show i+1 ≤ j from b)
    rw [Nat.mul_succ] at l
    omega
  have l := Nat.mul_le_mul_left m (show j+1 ≤ i from b)
  rw [Nat.mul_succ] at l
  omega

def WindowAt (v : Choice) (n m i : ℕ) (U : Set Site) (w : Site × Dir) :=
  Across m w U ∧ ∀ y ∈ pad w m (m+m), nearLevel v n m i y

def traverses (v : Choice) (n : ℕ) (U : Set Site) :=
  U ⊆ ↑(square (2*n+1)) ∧ ∃ x y, Walk U x y ∧ coord v.1 x = level v n + 1 ∧
    level v n + n ≤ coord v.1 y

theorem window_at (z : 0 < m) (t : n = m*(1048576*r)) (h : i < r)
    (g : traverses v n U) :
    ∃ w ∈ placements m (1048576*r), WindowAt v n m i U w := by
  obtain ⟨d,a,b⟩ := margins (v := v) z t h
  obtain ⟨l,x,y,g,e,f⟩ := g
  have w (x y : Site) (l : span x y ≤ 1) : coord v.1 y ≤ coord v.1 x + 1 :=
    (projection_change v.1 x y).trans (by omega)
  obtain ⟨q,u,k⟩ := Course.Bars.last_level g w (g := station v n m i) (by omega) (by omega)
  have j := l k.left.1
  have o : q ∈ square (2*(m*(1048576*r))+1) := by rwa [← t]
  obtain ⟨p,p',g'⟩ := align_grid z (by omega : 0 < 1048576*r) o
  have exit : y-anchor m p ∉ square (11000*m) := by
    intro v'
    have i : span q y ≤ 22002*m := by
      simp [square] at g' v'
      unfold span
      omega
    have := projection_change v.1 q y
    omega
  obtain ⟨d',m'⟩ := across (k.mono inter_subset_left) g' exit
  refine ⟨(anchor m p,d'),Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ p',
    Finset.mem_univ _⟩,m',?_⟩
  intro y e'
  refine ⟨q,j,u,?_⟩
  have r' := (pad_ends z e').2.2
  change span (anchor m p) y ≤ _ at r'
  simp [square] at g'
  unfold span at r' ⊢
  omega

end Sprint
end Tube
end Account
end Room
end Trace
end Toth
