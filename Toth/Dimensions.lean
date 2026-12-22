module

public import Toth.Flags

/-! Uniform cell estimates for the two stages of the spacing bound. -/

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

open Real Filter

variable {s : ℝ} {D A B : Finset Site} {ω ζ ξ η : Sample} {X : Finset Edge}
  {C : Set Site} {H W : Group} {p v : Score} {k : ℝ≥0∞} {d b : ℕ}

open Toth.Change Shell

variable {i j h N m n b d : ℕ} {I J : Set U} {q a a' : ℝ} {E : Finset Edge}
  {R B₀ U₀ X₀ : ℝ} {G : Group} {c : Layer} {S : Set Sample}

variable {y : ℝ} {F : Finset Edge} {M : ℕ → Group} {t : ℕ}

variable {L T j₀ : ℕ} {Q P₀ : ℝ} {Y : Group}


structure Dimensions (s : ℝ) (m d : ℕ) (A : Finset Site) : Prop where
  short : Short A d
  diam : 1 ≤ d
  length : d ≤ m
  periods : pieces s ≤ m
  area : 2*A.card ≤ m
  sides : (walls A).card+1 ≤ m
  coreSize : (core A).card ≤ m

def labor (m d n : ℕ) := 2*d*(m+(m+m*m*n))
def ceilingCost (m d n : ℕ) :=
  89*d*m + m*m + m*(m*n+1)*(2*labor m d n)

theorem capped_ticks (k : Capped F n c) : (ticks F c).card ≤ F.card*n := by
  simpa [roster] using Finset.card_le_card k.subset

theorem Dimensions.pos (h : Dimensions s m d A) : 0 < m := h.diam.trans h.length

theorem Dimensions.gates (h : Dimensions s m d A) (b : Bound s (walls A) n ω) :
    (Room.gates s ω A C).card ≤ m+m*m*n := by
  apply (ports_le s ω A C).trans
  refine Nat.add_le_add ((Finset.card_filter_le ..).trans (by have := h.area;omega)) ?_
  unfold Pace.sumRings
  have e : (boundary s A).card ≤ m*m := by
    rw [boundary,Finset.card_product,Finset.card_range]
    exact Nat.mul_le_mul h.periods (by have := h.sides;omega)
  refine le_trans (b := ∑ _ ∈ boundary s A, n) (Finset.sum_le_sum ?_) ?_
  · intro t k
    obtain ⟨p,q⟩ := Finset.mem_product.mp k
    exact b _ (Finset.mem_range.mp p) _ q
  simpa using Nat.mul_le_mul_right n e

theorem Dimensions.work (h : Dimensions s m d A) (b : Bound s (walls A) n ω) :
    effort s A C ω d ≤ labor m d n :=
  Nat.mul_le_mul_left _ (Nat.add_le_add (by have := h.area;omega) (h.gates b))

theorem Dimensions.cost (h : Dimensions s m d A) (b : Bound s (walls A) n ω) :
    exponent s A C ω d ≤ ceilingCost m d n := by
  have t : ticksTotal s A ω ≤ m*(m*n+1) := by
    refine le_trans (b := ∑ _ : Slots.Cuts.Block s, (m*n+1)) (Finset.sum_le_sum ?_) ?_
    · intro i _
      refine Nat.add_le_add_right ((capped_ticks (b i (Finset.mem_range.mp i.property))).trans
        (Nat.mul_le_mul_right _ ?_)) _
      have := h.sides;omega
    simpa [Slots.Cuts.Block] using Nat.mul_le_mul_right (m*n+1) h.periods
  apply max_le
  · exact (Nat.mul_le_mul_left _ (show A.card ≤ m by have := h.area;omega)).trans
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  exact Nat.add_le_add ((Nat.mul_le_mul h.periods h.coreSize).trans (Nat.le_add_left ..))
    (Nat.mul_le_mul t (Nat.mul_le_mul_left _ (h.work b)))

structure Reference (s : ℝ) (m d n T : ℕ) (a R : ℝ) : Prop where
  width : 0 < a
  small : a ≤ 1
  price : 1 ≤ exp R*((rate s:ℝ)*a)
  base : 8 ≤ exp R
  fee : exp 1 ≤ exp R
  size : (m:ℝ) ≤ exp R
  count : (n:ℝ) ≤ exp R
  work : (labor m d n:ℝ) ≤ exp R
  grid : 4*(↑((T*m)*n : ℕ) : ℝ)*a ≤ 1
  mesh : pieces s * (((m:ℝ)*n)^2 * (2*a)) * exp 1 ≤ 1

theorem Dimensions.allowance (h : Dimensions s m d A) (b : Bound s (walls A) n ω)
    (z : Reference s m d n T a R) :
    Allowance s A C ω d R (ceilingCost m d n) :=
  ⟨h.short,h.diam,z.base,(Nat.cast_le.mpr h.length).trans z.size,
    (Nat.cast_le.mpr ((Nat.mul_comm _ _).le.trans h.area)).trans z.size,
    (Nat.cast_le.mpr h.coreSize).trans z.size,(Nat.cast_le.mpr (h.work b)).trans z.work,
    Nat.cast_le.mpr (h.cost b)⟩


theorem barrier_count (f : ∀ A ∈ W, Dimensions s m d A) (t : H ⊆ W) (l : H.card ≤ T) :
    (barriers H).card ≤ T*m := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ => m) ?_).trans ?_)
  · intro A h
    have := (f _ (t h)).sides
    omega
  simpa using Nat.mul_le_mul_right m l

theorem Reference.quota (z : Reference s m d n T a R)
    (f : ∀ A ∈ W, Dimensions s m d A) (u : Padded W G H) (l : H.card ≤ T)
    (h : Bound s (barriers H) n ω) :
    Quota s (barriers G) (barriers H) n (exp R) a ω := by
  refine ⟨barriers_mono u.1,h,le_trans ?_ z.grid,z.fee,z.count,z.price⟩
  have w := barrier_count f u.2.1 l
  have := z.width
  gcongr

def Ordinary (s : ℝ) (C : Set Site) (m : ℕ) (ω : Sample) (A : Finset Site) :=
  (gates s ω A C).card + 1 < A.card ∧ Bound s (walls A) m ω

theorem Safe.ring {W₀ : Group} (k : Safe s W C y X₀ v ω W₀) (sub : G ⊆ W₀) (u : Separate W) (p : Distinct ω)
    (w : Flags s W y ω) (z : Reference s m d n T a R)
    (f : ∀ A ∈ W, Dimensions s m d A) (o : Padded W G H) (l : H.card ≤ T)
    (h : Bound s (barriers H) n ω) (x : (W.card:ℝ)+1 ≤ exp R)
    (e : y = width a L) (x₀ : 0 ≤ X₀) (r : ∀ A ∈ H, A ∉ G → Ordinary s C m ω A) :
    Ring s W G H C (barriers G) (barriers H) d n L a R (ceilingCost m d m)
      (ceilingCost m d n) (T*X₀) v ω := by
  have t : y ≤ a := e.le.trans (mul_le_of_le_one_right z.width.le
    (exp_le_one_iff.mpr (by simp)))
  refine ⟨o.1,o.2.1,fun _ g => walls_le g,z.quota f o l h,z.small,x,
    fun _ i j => Disjoint.mono_right (barriers_le G) (o.2.2 _ i j),fun _ g => walls_le g,
    fun _ g => (f _ (o.2.1 g)).allowance (h.mono (walls_le g) le_rfl) z,
    fun _ g i => Nat.cast_le.mpr ((f _ (o.2.1 g)).cost (r _ g i).2),?_,?_⟩
  · intro A g i
    exact ⟨(r _ g i).1,e ▸ w _ (o.2.1 g)⟩
  intro ζ ξ j η χ b
  have e : Restricted W₀ H ω χ := by
    intro i e he h
    have a : e ∉ barriers G := fun w => he (footprint_mono sub (barriers_le G w))
    simp only [χ,ξ,replace,Finset.mem_coe,ite_eq_right h,ite_eq_right a]
  exact (k H o.2.1 χ ((w.time p t o j).after u o.2.1 η) e b).trans
    (mul_le_mul_of_nonneg_right
      (expFee_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) x₀)) bot_le)



def pressure (s : ℝ) (m d n T L : ℕ) (R X B : ℝ) :=
  (m:ℝ)*((↑((2*n+1)*(pieces s*(T*m)) : ℕ)*R +
    T*((ceilingCost m d n:ℝ)*(R+1)+1) + T*R + T*X) + 1 + (T*log (L+1)+B))

theorem reserve_le (z : Reference s m d n T a R)
    (f : ∀ A ∈ W, Dimensions s m d A) (o : Padded W G H) (l : H.card ≤ T) :
    reserveLimit s G H (barriers G) n m L R (ceilingCost m d n) (T*X₀) B₀ ≤
      pressure s m d n T L R X₀ B₀ := by
  have g := (Finset.card_le_card o.1).trans l
  have e := barrier_count f (o.1.trans o.2.1) g
  have v : 0 ≤ R := zero_le_one.trans (exp_le_exp.mp z.fee)
  have w : 0 ≤ log (L+1) := log_nonneg (by simp)
  unfold reserveLimit basePrice pressure
  gcongr

theorem Reference.window (z : Reference s m d n T a R) (p : 0 < m)
    (u : Separate W) (f : ∀ A ∈ W, Dimensions s m d A) (l : G ⊆ W) :
    Mesh s G m n a :=
  ⟨z.width,p,fun _ e => (f _ (l e)).sides,z.mesh,fun _ h _ k => u (l h) (l k)⟩


end Renewal
end Account
end Room
end Trace
end Toth
