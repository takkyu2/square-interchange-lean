module

public import Toth.Retained

/-! The two explicit pieces of a simple orbit cut by a transposition. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit

namespace Cover

open Cycles

structure Cutting (p : Site → Site) (a x y : Site) (i j n : ℕ) : Prop where
  before : i < j
  stop : j ≤ n
  left : p^[i] a = x
  right : p^[j] a = y
  inj : ∀ u v : ℕ, u ≤ n → v ≤ n → p^[u] a = p^[v] a → u = v

variable {p : Site → Site} {a x y z : Site} {n i j : ℕ} {η : Mask}

namespace Cutting

variable (h : Cutting p a x y i j n)
include h

theorem pre (u : ℕ) (hu : u ≤ i) :
    (switched p x y)^[u] a = p^[u] a := by
  have := h.before
  have := h.stop
  apply not_touched
  intro r hr
  exact ⟨fun e => (show r ≠ i by omega) (h.inj r i (by omega) (by omega) (e.trans h.left.symm)),
    fun e => (show r ≠ j by omega) (h.inj r j (by omega) (by omega) (e.trans h.right.symm))⟩

theorem after (u : ℕ) (hu : u ≤ n-j) :
    (switched p x y)^[i+u+1] a = p^[j+u+1] a := by
  have := h.before
  have := h.stop
  induction u with
  | zero =>
    rw [Nat.add_zero,Nat.add_zero,iterate_succ_apply',h.pre _ le_rfl,h.left,
      iterate_succ_apply' p,h.right]
    exact congrArg p (Equiv.swap_apply_left _ _)
  | succ u ih =>
    rw [show i+(u+1) = i+u+1 by omega,show j+(u+1) = j+u+1 by omega,iterate_succ_apply',
      ih (by omega),iterate_succ_apply' p (j+u+1) a]
    exact congrArg p (Equiv.swap_apply_of_ne_of_ne
      (fun e => (show j+u+1 ≠ i by omega)
        (h.inj _ _ (by omega) (by omega) (e.trans h.left.symm)))
      (fun e => (show j+u+1 ≠ j by omega)
        (h.inj _ _ (by omega) (by omega) (e.trans h.right.symm))))

theorem last : (switched p x y)^[i+(n-j)+1] a = p^[n+1] a := by
  rw [h.after _ le_rfl,Nat.add_sub_of_le h.stop]

theorem round (u : ℕ) (hu : u < j-i) :
    (switched p x y)^[u+1] y = p^[i+u+1] a := by
  have := h.before
  have := h.stop
  induction u with
  | zero =>
    rw [Nat.add_zero,iterate_succ_apply',iterate_zero_apply,iterate_succ_apply' p,h.left]
    exact congrArg p (Equiv.swap_apply_right _ _)
  | succ u ih =>
    rw [show i+(u+1) = i+u+1 by omega,iterate_succ_apply',ih (by omega),
      iterate_succ_apply' p (i+u+1) a]
    exact congrArg p (Equiv.swap_apply_of_ne_of_ne
      (fun e => (show i+u+1 ≠ i by omega)
        (h.inj _ _ (by omega) (by omega) (e.trans h.left.symm)))
      (fun e => (show i+u+1 ≠ j by omega)
        (h.inj _ _ (by omega) (by omega) (e.trans h.right.symm))))

theorem period : minimalPeriod (switched p x y) y = j-i := by
  have := h.before
  have := h.stop
  refine Eq.trans (b := j-i-1+1) (period_iff.mpr ⟨?_,?_⟩) (by omega)
  · intro u hu e
    rw [h.round _ (by omega)] at e
    have := h.inj _ _ (by omega) h.stop (e.trans h.right.symm)
    omega
  rw [h.round _ (by omega),show i+(j-i-1)+1 = j by omega,h.right]

theorem misses : x ∉ loop (switched p x y) y := by
  have := h.before
  have := h.stop
  intro k
  obtain ⟨u,hu,e⟩ := Finset.mem_image.mp k
  rw [Finset.mem_range,h.period] at hu
  cases u with
  | zero =>
    have := h.inj _ _ h.stop (by omega) (h.right.trans (e.trans h.left.symm))
    omega
  | succ u =>
    rw [h.round u (by omega)] at e
    have := h.inj _ _ (by omega) (by omega) (e.trans h.left.symm)
    omega

theorem inner {r : ℕ} (hr : i < r) (hr' : r < j) :
    p^[r] a ∈ loop (switched p x y) y := by
  exact (mem_loop ..).mpr ⟨by rw [h.period];omega, r-i-1+1, by
    rw [h.round _ (by omega),show i+(r-i-1)+1 = r by omega]⟩

theorem remaining (k : p^[n+1] a = a) :
    loop (switched p x y) x = loop (switched p x y) a ∧
    0 < minimalPeriod (switched p x y) x ∧ minimalPeriod (switched p x y) x ≤ n+1 := by
  have m : IsPeriodicPt (switched p x y) (i+(n-j)+1) a := h.last.trans k
  have v := m.minimalPeriod_pos (by omega)
  have u := root_eq ((mem_loop ..).mpr ⟨v,i,(h.pre _ le_rfl).trans h.left⟩)
  refine ⟨u,?_⟩
  rw [← loop_card,u,loop_card]
  have := h.before
  have := h.stop
  exact ⟨v,(m.minimalPeriod_le (by omega)).trans (by omega)⟩

theorem closed {r : ℕ} (k : p^[n+1] a = a) (hr : r ≤ n) (e : r ≤ i ∨ j < r) :
    p^[r] a ∈ loop (switched p x y) x := by
  rw [(h.remaining k).1]
  have u : IsPeriodicPt (switched p x y) (i+(n-j)+1) a := h.last.trans k
  apply (mem_loop ..).mpr
  refine ⟨u.minimalPeriod_pos (by omega),?_⟩
  rcases e with v|v
  · exact ⟨r,h.pre _ v⟩
  exact ⟨i+(r-j-1)+1,by rw [h.after _ (by omega),show j+(r-j-1)+1 = r by omega]⟩

theorem arc (k : Arc p η a n) : Arc (switched p x y) η a (i+(n-j)) := by
  have := h.before
  have := h.stop
  refine ⟨⟨k.1.1,fun u hu => ?_⟩,by rw [h.last,k.2]⟩
  by_cases v : u < i
  · rw [h.pre _ (by omega),k.1.2 _ (by omega)]
  rw [show u = i+(u-i) by omega,h.after _ (by omega),k.1.2 _ (by omega)]

theorem exterior {r : ℕ} (hr : r ≤ n) (hp : 0 < r) (e : r ≤ i ∨ j < r) :
    p^[r] a ∈ Marks.middle (switched p x y) a (i+(n-j)) := by
  rcases e with v|v
  · exact mem_middle.mpr ⟨r-1,by omega,by rw [h.pre _ (by omega),show r-1+1 = r by omega]⟩
  exact mem_middle.mpr ⟨i+(r-j-1),by omega,by
    rw [h.after _ (by omega),show j+(r-j-1)+1 = r by omega]⟩

theorem short {s : ℝ} {ω : Sample} (hi : 0 < i) (e : p = plane s ω) (k : Arc p η a n)
    {b : ℕ} (g : (ω,η) ∉ far s x b) : j-i ≤ b := by
  have := h.before
  have := h.stop
  by_contra t
  apply g
  have u (r : ℕ) : (plane s ω)^[r] x = p^[i+r] a := by
    rw [← e,← h.left,← iterate_add_apply,Nat.add_comm r]
  constructor
  · intro r hr w
    rw [u] at w
    have := h.inj _ _ (by omega) (by omega) (w.trans h.left.symm)
    omega
  intro r hr
  rw [Finset.mem_range] at hr
  change η ((plane s ω)^[r] x) = false
  rw [u]
  rw [show i+r = i+r-1+1 by omega,k.1.2 _ (by omega)]

end Cutting


theorem position_le {i : ℕ} (h : p^[i] a = x) : position p a x ≤ i := by
  have t : Reach p a x := ⟨i,h⟩
  rw [position,dite_eq_left t]
  exact Nat.find_min' t h

theorem pos_loop (h : x ∈ loop p a) :
    position p a x < minimalPeriod p a ∧ p^[position p a x] a = x := by
  obtain ⟨i,j,k⟩ := Finset.mem_image.mp h
  exact ⟨(position_le k).trans_lt (Finset.mem_range.mp j),position_eq ⟨_,k⟩⟩

theorem pos_middle (k : Arc p η a n) (h : x ∈ middle p a n) :
    0 < position p a x ∧ position p a x ≤ n ∧ p^[position p a x] a = x := by
  obtain ⟨i,j,u⟩ := mem_middle.mp h
  have e := position_eq (show Reach p a x from ⟨_,u⟩)
  refine ⟨?_,(position_le u).trans j,e⟩
  by_contra! g
  rw [show position p a x = 0 by omega,iterate_zero_apply] at e
  exact k.1.long i j (u.trans e.symm)

theorem cut_loop (k : minimalPeriod p a = n+1)
    (hx : x ∈ loop p a) (hy : y ∈ loop p a) (h : position p a x < position p a y) :
    Cutting p a x y (position p a x) (position p a y) n := by
  refine ⟨h,by have := (pos_loop hy).1;omega,(pos_loop hx).2,(pos_loop hy).2,?_⟩
  intro u v hu hv w
  exact iterate_injOn_Iio_minimalPeriod
    (by exact show u < minimalPeriod p a by omega)
    (by exact show v < minimalPeriod p a by omega) w

theorem cut_middle (k : Arc p η a n) (hp : Injective p)
    (hx : x ∈ middle p a n) (hy : y ∈ middle p a n) (h : position p a x < position p a y) :
    Cutting p a x y (position p a x) (position p a y) n :=
  ⟨h,(pos_middle k hy).2.1,(pos_middle k hx).2.2,(pos_middle k hy).2.2,fun _ _ => k.1.matching hp⟩

theorem away (ha : a ∈ loop p z) (hx : x ∉ loop p z) (hy : y ∉ loop p z) :
    loop (switched p x y) a = loop p z := by
  have h : 0 < minimalPeriod p a := by
    rw [← loop_card,root_eq ha]
    exact Finset.card_pos.mpr ⟨_,ha⟩
  have e (i : ℕ) : (switched p x y)^[i] a = p^[i] a := by
    apply not_touched
    intro u _
    have t : p^[u] a ∈ loop p z := (root_eq ha) ▸ (mem_loop ..).mpr ⟨h,u,rfl⟩
    exact ⟨fun l => hx (l ▸ t),fun l => hy (l ▸ t)⟩
  have l : IsPeriodicPt (switched p x y) (minimalPeriod p a) a :=
    (e _).trans iterate_minimalPeriod
  rw [← root_eq ha]
  ext v
  simp only [mem_loop,l.minimalPeriod_pos h,h,true_and,Reach,e]


end Cover
end Bands
end Marks
end Toth
