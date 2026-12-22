module

public import Toth.Thinning

/-! Tick and trace coordinates under deletion at a single clock. -/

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
namespace KeyEdit

open Toth.Trace.Pace ProbabilityTheory

variable {s : ℝ} {A D : Finset Site} {C : Set Site} {ω ξ : Sample}
  {p v : Score} {x y : Point} {u : Key} {i m n h j : ℕ} {e : Edge}
  {a b : ℝ≥0∞} {t : Pace.Times} {π : Equiv.Perm ℕ}


variable {z w : Tick} {U : Set Site}

def rename (u : Key) (π : Rename) (i : ℕ) (z : Tick) : Tick :=
  (z.1, if (i,z.1) = u then π z.2 else z.2)

@[simp] theorem rename_fst (u : Key) (π : Rename) (i : ℕ) (z : Tick) :
    (rename u π i z).1 = z.1 := rfl

@[simp] theorem unname (u : Key) (π : Rename) (i : ℕ) (z : Tick) :
    rename u π.symm i (rename u π i z) = z := by
  unfold rename
  dsimp
  split <;> simp

theorem ren_inj (u : Key) (π : Rename) (i : ℕ) : Injective (rename u π i) :=
  LeftInverse.injective (unname u π i)

def move (u : Key) (π : Rename) (x : Point) : Point :=
  (x.1,x.2.1,x.2.2.map (rename u π x.2.1))

@[simp] theorem loc (u : Key) (π : Rename) (x : Point) : (move u π x).1 = x.1 := rfl

@[simp] theorem zero (u : Key) (π : Rename) (x : Point) :
    timeZero (move u π x) ↔ timeZero x := by simp [timeZero,move]

@[simp] theorem undo (u : Key) (π : Rename) (x : Point) :
    move u π.symm (move u π x) = x := by
  rcases x with ⟨_,_,_|_⟩ <;> simp [move]

theorem move_inj (u : Key) (π : Rename) : Injective (move u π) :=
  LeftInverse.injective (undo u π)

@[simp] theorem reflect (u : Key) (π : Rename) (x : Point) :
    move u π (mirror x) = mirror (move u π x) := by
  rcases x with ⟨_,_,_|_⟩ <;> rfl

theorem same_time (ω : Sample) (u : Key) (π : Rename) (m i : ℕ) (z : Tick) :
    Slots.time (reduce ω u m π i) (rename u π i z) = Slots.time (ω i) z := by
  unfold Slots.time rename reduce
  dsimp
  split
  next e => subst u;simp [put]
  next e => rw [show put ω u _ i z.1 = ω i z.1 from put_fixed (w := (i,z.1)) e _]

theorem distinct (g : Distinct ω) (u : Key) (π : Rename) (m : ℕ) :
    Distinct (reduce ω u m π) := by
  intro i z w
  have e (r : Tick) := same_time ω u π m i (rename u π.symm i r)
  have z' (r : Tick) : rename u π i (rename u π.symm i r) = r := unname u π.symm i r
  simp only [z'] at e
  rw [e,e]
  exact fun v => ren_inj u π.symm i (g i v)

theorem order (g : Distinct ω) (u : Key) (π : Rename) (m i : ℕ) (z w : Tick) :
    (tickOrder (reduce ω u m π i)).le (rename u π i z) (rename u π i w) ↔
      (tickOrder (ω i)).le z w := by
  rw [Frame.order_time (distinct g u π m i),Frame.order_time (g i),same_time,same_time]

structure Deletion (ω : Sample) (u : Key) (m : ℕ) (π : Rename) : Prop where
  enough : m ≤ sizeAt ω u
  allowed : π ∈ optionsFor (sizeAt ω u) m

def kept (u : Key) (m : ℕ) (π : Rename) (i : ℕ) (z : Tick) :=
  (i,z.1) = u → π z.2 < m

theorem occurs_iff (k : Deletion ω u m π) (i : ℕ) (z : Tick) :
    occurs (reduce ω u m π i) (rename u π i z) ↔ occurs (ω i) z ∧ kept u m π i z := by
  unfold occurs kept rename reduce
  dsimp
  split
  next e =>
    subst u
    simp only [put,update_self,true_implies]
    refine ⟨fun h => ⟨?_,h⟩,And.right⟩
    simpa [sizeAt] using preimage_lt k.enough k.allowed h
  next e =>
    rw [show put ω u _ i z.1 = ω i z.1 from put_fixed (w := (i,z.1)) e _]
    simp [e]


theorem av (k : Deletion ω u m π) (g : Distinct ω) (x : Point) (z : Tick) :
    available (reduce ω u m π) (move u π x) (rename u π x.2.1 z) ↔
      available ω x z ∧ kept u m π x.2.1 z := by
  have l : later (reduce ω u m π x.2.1) (x.2.2.map (rename u π x.2.1))
      (rename u π x.2.1 z) ↔ later (ω x.2.1) x.2.2 z := by
    cases x.2.2 <;> simp only [later,Option.map,reduceCtorEq,Option.some.injEq,forall_eq',false_implies,forall_const,order g]
  simp only [available,move,rename_fst,occurs_iff k,l]
  tauto

theorem hop (k : Deletion ω u m π) (g : Distinct ω) (l : Hop s ω x y)
    (r : ∀ z, y.2.2 = some z → kept u m π y.2.1 z) :
    Hop s (reduce ω u m π) (move u π x) (move u π y) := by
  refine ⟨l.1,?_⟩
  have b (z : Tick) (a : available (reduce ω u m π) (move u π x) z) :
      ∃ w, available ω x w ∧ z = rename u π x.2.1 w := by
    have e : rename u π x.2.1 (rename u π.symm x.2.1 z) = z := unname u π.symm _ _
    exact ⟨_,((av k g x _).mp (e.symm ▸ a : available _ _ (rename u π x.2.1
      (rename u π.symm x.2.1 z)))).1,e.symm⟩
  rcases l.2 with ⟨ll,rfl⟩|⟨z,ll,rfl⟩
  · refine .inl ⟨?_,rfl⟩
    rintro ⟨t,a⟩
    obtain ⟨w,d,_⟩ := b t a
    exact ll ⟨w,d⟩
  refine .inr ⟨rename u π x.2.1 z,⟨(av k g _ _).mpr ⟨ll.1,r _ rfl⟩,?_⟩,rfl⟩
  intro t a
  obtain ⟨w,d,rfl⟩ := b t a
  exact (order g u π m _ _ _).mpr (ll.2 w d)


def Held (u : Key) (m : ℕ) (π : Rename) (x : Point) :=
  ∀ z, x.2.2 = some z → kept u m π x.2.1 z

theorem free_iff (u : Key) (π : Rename) (x : Point) (U C : Set Site) :
    free U C (move u π x) ↔ free U C x := by simp [free]

theorem doorway (k : Deletion ω u m π) (r : Held u m π x) (l : port s ω U C x) :
    port s (reduce ω u m π) U C (move u π x) := by
  rcases l with l|⟨i,z,a,b,c,rfl⟩
  · exact .inl ⟨l.1,l.2.1,(zero ..).mpr l.2.2⟩
  exact .inr ⟨i,_,a,(occurs_iff k i z).mpr ⟨b,r _ rfl⟩,c,rfl⟩

theorem stays (e : door D u.2) (l : Hop s ω x y) (b : x.1 ∈ D) (c : y.1 ∈ D) :
    Held u m π y := by
  rcases l.2 with ⟨_,rfl⟩|⟨z,w,rfl⟩
  · simp [Held,advance]
  intro t p
  have v : z = t := Option.some.inj p
  subst t
  intro h
  subst u
  change door D z.1 at e
  change Equiv.swap z.1.1 (tip z.1) x.1 ∈ D at c
  exfalso
  apply e.1
  unfold src
  rcases w.1.1 with d|d <;> rw [d] at b c
  · rw [Equiv.swap_apply_left] at c
    split <;> assumption
  rw [Equiv.swap_apply_right] at c
  split <;> assumption

theorem trip (k : Deletion ω u m π) (g : Distinct ω) (e : door D u.2)
    (l : Trip s ω U C x y) (b : x.1 ∈ D) (c : U ⊆ D) (r : Held u m π y) :
    Trip s (reduce ω u m π) U C (move u π x) (move u π y) := by
  induction l with
  | last l => exact .last (hop k g l r)
  | head l f _ ih =>
    exact .head (hop k g l (stays e l b (c f.1)))
      ((free_iff ..).mpr f) (ih (c f.1) r)

end KeyEdit
end Renewal
end Account
end Room
end Trace
end Toth
