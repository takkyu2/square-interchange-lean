module

public import Toth.Attempts

/-! An averaged lower bound for exits at the far wall or the opposite side, summed over a window of entrances. -/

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

open Finset

theorem down (s : ℝ) (m r : ℕ) (y v : ℤ) :
    mean s (hall m r (y-v)) {(0,(y:ℤ))} (drop m r (y-v)) ≤
      mean s (hall m r 0) {(0,-v)} (raise m r 0) := by
  apply ((slide s (0,y-v)).comp (rotate s Frame.east false)).mean_le
  · intro x hx
    simp [Frame.site,Frame.east,wall] at hx ⊢
    omega
  · rintro _ rfl
    simp [Frame.site,Frame.east,wall];omega
  intro x hx
  simp only [drop,south,front,Set.mem_union,mem_ofPred_eq] at hx
  simp [raise,north,front,Frame.site,Frame.east,wall];omega

theorem up (s : ℝ) (m r : ℕ) (y v : ℤ) :
    mean s (hall m r (y+v)) {(0,(y:ℤ))} (raise m r (y+v)) ≤
      mean s (hall m r 0) {(0,-v)} (raise m r 0) := by
  apply (slide s (0,-(y+v))).mean_le
  · intro x hx
    simp at hx ⊢
    omega
  · rintro _ rfl
    simp [sub_eq_add_neg]
  intro x hx
  simp [raise,north,front] at hx ⊢
  omega

theorem portion_int (s : ℝ) (n w : ℕ) (v : ℤ) (j y : ℕ) :
    Integrable (portion s n w v j y) (law s) :=
  (focus s _ _ _).finite.add (focus s _ _ _).finite

def exitMean (s : ℝ) (n w : ℕ) (v : ℤ) (j : ℕ) :=
  mean s (hall (64*n) (screen n w j) 0) {(0,-v)} (raise (64*n) (screen n w j) 0)

theorem portion_le (s : ℝ) (n w : ℕ) (v : ℤ) (j y : ℕ) :
    (∫ ω, portion s n w v j y ω ∂law s) ≤ 2 * exitMean s n w v j := by
  let m := 64*n
  let r := screen n w j
  change (∫ ω, count s (hall m r (y+v)) {(0,(y:ℤ))} (raise m r (y+v)) ω +
    count s (hall m r (y-v)) {(0,(y:ℤ))} (drop m r (y-v)) ω ∂law s) ≤ _
  rw [integral_add (focus ..).finite (focus ..).finite,two_mul]
  exact add_le_add (up ..) (down ..)

theorem sum_bound (s : ℝ) (r : w*N ≤ n) (hn : 0 < n) (hw : 0 < w)
    (v₀ : 0 ≤ v) (v₁ : v ≤ 3*w) :
    n * flux s (64*n) * N ≤ Grid.factor 64 * conductance s n +
      n * (2 * ∑ j ∈ range N, exitMean s n w v j) := by
  have t := integral_mono
    ((integrable_finsetSum (range n) fun y _ =>
      integrable_count s (0,y) Frame.east (64*n)).mul_const (N:ℝ))
    ((volume_int s 64 hn Set.univ).add
      (integrable_finsetSum (range N) fun j _ =>
        integrable_finsetSum (range n) fun y _ => portion_int s n w v j y))
    (fun ω => screen_count s ω r hn hw v₀ v₁)
  simp only [Pi.add_apply] at t
  rw [integral_mul_const,integral_finsetSum _ (fun _ _ => integrable_count ..),
    integral_add (volume_int s 64 hn Set.univ)
      (integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => portion_int ..),
    integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ => portion_int ..)] at t
  simp only [mean_count,← Frame.flux_eq,Finset.sum_const,card_range,nsmul_eq_mul] at t
  refine t.trans (add_le_add (Grid.mean s 64 hn) ?_)
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [integral_finsetSum _ (fun _ _ => portion_int ..)]
  simpa using (sum_le_sum (s := Finset.range n) (fun y _ => portion_le s n w v j y))


theorem single_sum (s : ℝ) (r : w*N ≤ n) (hn : 0 < n) (hw : 0 < w)
    (v₀ : 0 ≤ v) (v₁ : v ≤ 3*w) (c : 2 * Grid.factor 64 * flux s n ≤ N * flux s (64*n)) :
    N * flux s (64*n) / 4 ≤ ∑ j ∈ range N, exitMean s n w v j := by
  have t := sum_bound s r hn hw v₀ v₁
  rw [conductance] at t
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  linarith only [t,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) n)]

def slit (w : ℕ) := Finset.Icc (2*(w:ℤ)+1) (3*w)

def low (w : ℕ) := (fun v => ((0,-v) : Site)) '' (slit w : Set ℤ)
def high (w : ℕ) := (fun v => ((0,v) : Site)) '' (slit w : Set ℤ)

theorem slit_count (w : ℕ) : (slit w).card = w := by
  rw [slit,Int.card_Icc]
  omega

theorem low_iff : u ∈ low w ↔ u.1 = 0 ∧ -(3*(w:ℤ)) ≤ u.2 ∧ u.2 < -(2*(w:ℤ)) := by
  constructor
  · rintro ⟨v,k,rfl⟩
    simp [slit] at k
    exact ⟨rfl,by simp;omega⟩
  rintro ⟨a,b,d⟩
  exact ⟨-u.2,by simp [slit];omega,by simp [← a]⟩

theorem high_iff : u ∈ high w ↔ u.1 = 0 ∧ 2*(w:ℤ) < u.2 ∧ u.2 ≤ 3*w := by
  constructor
  · rintro ⟨v,k,rfl⟩
    simp [slit] at k
    exact ⟨rfl,by simp;omega⟩
  rintro ⟨a,b,d⟩
  exact ⟨u.2,by simp [slit];omega,by simp [← a]⟩

theorem low_mean (s : ℝ) (D : Finset Site) (B : Set Site) (w : ℕ) :
    mean s D (low w) B = ∑ v ∈ slit w, mean s D {(0,-v)} B := by
  have f : count s D (low w) B = fun ω => ∑ v ∈ slit w, count s D {(0,-v)} B ω := by
    funext ω
    have j : Set.PairwiseDisjoint (slit w : Set ℤ) (fun v => stream s D {(0,-v)} B ω) := by
      intro x _ y _ e
      refine Finset.disjoint_left.mpr fun i a b => e ?_
      have t : (0,-x) = ((0,-y) : Site) :=
        (Set.mem_singleton_iff.mp (member.mp a).2.1).symm.trans
          (Set.mem_singleton_iff.mp (member.mp b).2.1)
      exact neg_injective (Prod.mk.inj t).2
    have k : stream s D (low w) B ω = (slit w).biUnion (fun v => stream s D {(0,-v)} B ω) := by
      ext p
      simp only [Finset.mem_biUnion,member,Channel,low,Set.mem_image,mem_coe,Set.mem_singleton_iff]
      grind
    unfold count
    rw [k,card_biUnion j,Nat.cast_sum]
  unfold mean
  rw [f,integral_finsetSum _ (fun _ _ => (focus ..).finite)]



def firstExit (s : ℝ) (n w j : ℕ) :=
  mean s (hall (64*n) (screen n w j) 0) (low w) (raise (64*n) (screen n w j) 0)

theorem exit_exists (s : ℝ) (r : w*N ≤ n) (hN : 0 < N) (hn : 0 < n) (hw : 0 < w)
    (c : 2 * Grid.factor 64 * flux s n ≤ N * flux s (64*n)) :
    ∃ j < N, w * flux s (64*n) / 4 ≤ firstExit s n w j := by
  have l : ∑ _ ∈ slit w, (N:ℝ) * flux s (64*n) / 4 ≤
      ∑ v ∈ slit w, ∑ j ∈ range N, exitMean s n w v j := by
    apply sum_le_sum
    intro v k
    simp [slit] at k
    exact single_sum s r hn hw (by omega) k.2 c
  rw [Finset.sum_comm,Finset.sum_const,slit_count,nsmul_eq_mul] at l
  by_contra! u
  have j : ∑ i ∈ range N, ∑ v ∈ slit w, exitMean s n w v i <
      ∑ _ ∈ range N, (w:ℝ) * flux s (64*n) / 4 := by
    refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hN.ne') fun i a => ?_
    have t := u i (mem_range.mp a)
    rw [firstExit,low_mean] at t
    exact t
  rw [Finset.sum_const,card_range,nsmul_eq_mul] at j
  linarith only [l,j]


end Fan
end Tube
end Account
end Room
end Trace
end Toth
