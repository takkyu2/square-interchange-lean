module

public import Toth.RoutedMass

/-! An integer grid for arbitrary large rectangular domains, including the end rows. -/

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

namespace Renewal
namespace Layout

open Budgeting Billing

variable {k i j l m r : ℕ} {s : ℝ} {u v w a b : ℤ} {D A B : Finset Site}
  {x y z p q : Site} {C : Set Site} {ω ξ : Sample}


abbrev rad := Budgeting.separation

structure Axis (k : ℕ) (a b : ℤ) where
  last : ℤ
  first : 18 ≤ last
  node : ℤ → ℤ
  start : node 0 = a
  stop : node last = b
  step : ∀ i : ℤ, 0 ≤ i → i < last →
    node i + 18*k ≤ node (i+1) ∧ node (i+1) ≤ node i + 19*k

theorem axis_exists (h : 0 < k) (l : a + 324*k ≤ b) : Nonempty (Axis k a b) := by
  let n := (b-a).toNat
  let t := 18*k
  let r := n % t
  let q := n / t
  have p : 0 < t := by unfold t;omega
  have w : 18 ≤ q := (Nat.le_div_iff_mul_le p).mpr (by unfold n t;omega)
  have e : r + t*q = n := Nat.mod_add_div n t
  have y : r ≤ k*q := (Nat.mod_lt _ p).le.trans (by
    rw [Nat.mul_comm k]
    exact Nat.mul_le_mul_right _ w)
  let f := fun i : ℤ => a + ↑(t*i.toNat + min r (k*i.toNat))
  refine ⟨⟨q,by omega,f,by simp [f],?_,?_⟩⟩
  · simp only [f,Int.toNat_natCast,min_eq_left y,Nat.add_comm (t*q) r,e]
    unfold n
    omega
  intro i u _
  have g : (i+1).toNat = i.toNat + 1 := by omega
  simp only [f,g,Nat.mul_add,Nat.mul_one]
  unfold t
  omega

variable {α : Axis k a b}

theorem Axis.gap (α : Axis k a b) {v : ℤ} (p : 0 ≤ u) (q : u < v) (t : v ≤ α.last) :
    α.node u + 18*k ≤ α.node v := by
  by_cases e : v ≤ u+1
  · rw [show v = u+1 by omega]
    exact (α.step u p (by omega)).1
  have g := α.gap p (show u < v-1 by omega) (by omega)
  have l := (α.step (v-1) (by omega) (by omega)).1
  rw [Int.sub_add_cancel] at l
  omega
termination_by (v-u).toNat
decreasing_by omega

theorem Axis.far (α : Axis k a b) (p : 0 ≤ u) (q : u+1 < v) (t : v ≤ α.last) :
    α.node u + 36*k ≤ α.node v := by
  have := α.gap (u := u+1) (by omega) q t
  have := (α.step u p (by omega)).1
  omega

theorem Axis.range (α : Axis k a b) (p : 0 ≤ u) (q : u ≤ α.last) :
    a ≤ α.node u ∧ α.node u ≤ b := by
  refine ⟨α.start.ge.trans ?_,le_trans ?_ α.stop.le⟩
  · rcases p.eq_or_lt with i|i
    · rw [i]
    have := α.gap le_rfl i q;omega
  rcases q.eq_or_lt with i|i
  · rw [i]
  have := α.gap p i le_rfl;omega

theorem Axis.close (α : Axis k a b) {u : ℤ} (p : 0 ≤ u) (q : u ≤ α.last)
    (h : a ≤ w) (t : w ≤ α.node u) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ α.last ∧ (w-α.node i).natAbs ≤ 10*k := by
  by_cases y : w + 10*k ≥ α.node u
  · exact ⟨u,p,q,by omega⟩
  have e : 0 < u := by
    by_contra! e
    rw [show u = 0 by omega,α.start] at y
    omega
  have g := (α.step (u-1) (by omega) (by omega)).2
  rw [Int.sub_add_cancel] at g
  by_cases b : w ≤ α.node (u-1)
  · exact α.close (u := u-1) (by omega) (by omega) h b
  exact ⟨u-1,by omega,by omega,by omega⟩
termination_by u.toNat
decreasing_by omega

theorem Axis.covers (α : Axis k a b) (h : a ≤ w) (t : w ≤ b) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ α.last ∧ (w-α.node i).natAbs ≤ 10*k :=
  α.close (by have := α.first;omega) le_rfl h (t.trans α.stop.ge)

def rectangle (x y : Site) :=
  Finset.Icc x.1 y.1 ×ˢ Finset.Icc x.2 y.2

theorem square_mem :
    p ∈ rectangle x y ↔ (x.1 ≤ p.1 ∧ p.1 ≤ y.1) ∧ (x.2 ≤ p.2 ∧ p.2 ≤ y.2) := by
  simp only [rectangle,Finset.mem_product,Finset.mem_Icc]

def WideBox (k : ℕ) (D : Finset Site) :=
  ∃ x y : Site, x.1 + 324*k ≤ y.1 ∧ x.2 + 324*k ≤ y.2 ∧ D = rectangle x y

structure Lattice (k : ℕ) (D : Finset Site) where
  pos : 0 < k
  lo : Site
  hi : Site
  shape : D = rectangle lo hi
  col : Axis k lo.1 hi.1
  row : Axis k lo.2 hi.2

theorem WideBox.grid (e : WideBox k D) (h : 0 < k) : Nonempty (Lattice k D) := by
  obtain ⟨x,y,w,m,u⟩ := e
  obtain ⟨c⟩ := axis_exists h w
  obtain ⟨r⟩ := axis_exists h m
  exact ⟨⟨h,x,y,u,c,r⟩⟩

theorem Axis.near (α : Axis k a b) (hu : 0 ≤ u ∧ u ≤ α.last)
    (hv : 0 ≤ v ∧ v ≤ α.last) (pos : 0 < k)
    (d : (α.node u - α.node v).natAbs ≤ 28*k+1) : (u-v).natAbs ≤ 1 := by
  by_contra t
  by_cases x : v < u
  · have := α.far hv.1 (show v+1 < u by omega) hu.2
    omega
  have := α.far hu.1 (show u+1 < v by omega) hv.2
  omega

theorem Axis.equal (α : Axis k a b) (hu : 0 ≤ u ∧ u ≤ α.last)
    (hv : 0 ≤ v ∧ v ≤ α.last)
    (d : (α.node u - α.node v).natAbs < 18*k) : u = v := by
  by_contra t
  rcases lt_or_gt_of_ne t with w|w
  · have := α.gap hu.1 w hv.2
    omega
  have := α.gap hv.1 w hu.2
  omega

namespace Lattice

variable (L : Lattice k D)

def labels := rectangle 0 (L.col.last,L.row.last)

def anchor (p : Site) : Site := (L.col.node p.1,L.row.node p.2)

theorem label :
    p ∈ L.labels ↔ (0 ≤ p.1 ∧ p.1 ≤ L.col.last) ∧ (0 ≤ p.2 ∧ p.2 ≤ L.row.last) :=
  square_mem

theorem domain (p : Site) : p ∈ D ↔
    (L.lo.1 ≤ p.1 ∧ p.1 ≤ L.hi.1) ∧ (L.lo.2 ≤ p.2 ∧ p.2 ≤ L.hi.2) := by
  conv_lhs => rw [L.shape]
  exact square_mem

theorem site (a : p ∈ L.labels) : L.anchor p ∈ D := by
  obtain ⟨x,y⟩ := (L.label).mp a
  exact (L.domain _).mpr ⟨L.col.range x.1 x.2,L.row.range y.1 y.2⟩

theorem cover (h : x ∈ D) : ∃ p ∈ L.labels, rad x (L.anchor p) ≤ 10*k := by
  obtain ⟨e,f⟩ := (L.domain _).mp h
  obtain ⟨a,b,c,d⟩ := L.col.covers e.1 e.2
  obtain ⟨i,j,l,m⟩ := L.row.covers f.1 f.2
  exact ⟨(a,i),L.label.mpr ⟨⟨b,c⟩,⟨j,l⟩⟩,max_le d m⟩

theorem close (a : p ∈ L.labels) (b : q ∈ L.labels)
    (h : rad (L.anchor p) (L.anchor q) ≤ 28*k+1) : rad p q ≤ 1 := by
  obtain ⟨u,v⟩ := L.label.mp a
  obtain ⟨w,t⟩ := L.label.mp b
  exact max_le (L.col.near u w L.pos ((le_max_left ..).trans h))
    (L.row.near v t L.pos ((le_max_right ..).trans h))

theorem same (a : p ∈ L.labels) (b : q ∈ L.labels)
    (h : rad (L.anchor p) (L.anchor q) < 18*k) : p = q := by
  obtain ⟨u,v⟩ := L.label.mp a
  obtain ⟨w,t⟩ := L.label.mp b
  exact Prod.ext (L.col.equal u w ((le_max_left ..).trans_lt h))
    (L.row.equal v t ((le_max_right ..).trans_lt h))

end Lattice

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
