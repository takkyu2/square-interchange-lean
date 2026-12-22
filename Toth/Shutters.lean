module

public import Toth.NarrowBand

/-! Uniform dilations of intervals based at either side of the slab. The same estimate works at an endpoint. -/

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

variable {x y w L : ℝ} {o : Bool}


def side (o : Bool) (x : U) : U := if o then unitInterval.symm x else x

def band (o : Bool) (x y : ℝ) : Set U := {t | x < (side o t).val ∧ (side o t).val < x+y}

theorem band_meas (o : Bool) (x y : ℝ) : MeasurableSet (band o x y) := by
  have k : Measurable fun t => (side o t).val := by cases o <;> simp [side] <;> fun_prop
  exact (measurableSet_lt measurable_const k).inter (measurableSet_lt k measurable_const)

theorem band_mono (o : Bool) (x : ℝ) : Monotone (band o x) := by
  intro y z e u h
  exact ⟨h.1,h.2.trans_le (by linarith)⟩

structure Admissible (x : ℝ) : Prop where
  left : 0 ≤ x
  right : x ≤ 1/2

theorem zero_admissible : Admissible 0 := ⟨le_rfl,by norm_num⟩

theorem Admissible.expand (k : Admissible x) (hy : 0 < y) (l : 1 ≤ L) (n : 1 ≤ N)
    (j : 4*L*y*N + y ≤ w) (g : w ≤ 1/2) (o : Bool) :
    ∃ q, ∃ z : Stretch (band o x y) (band o x w) q, 4*q*N ≤ 1 ∧ Bonus z L := by
  have u : 1 ≤ (N:ℝ) := by exact_mod_cast n
  have z₀ : 0 < L := zero_lt_one.trans_le l
  have w₀ : y < w := lt_of_lt_of_le (by linarith [show 0 < 4*L*y*N by positivity]) j
  let a : U := ⟨x,k.left,by linarith [k.right]⟩
  let b : U := ⟨x+y,by linarith [k.left],by linarith [k.right]⟩
  let c : U := ⟨x+w,by linarith [k.left],by linarith [k.right]⟩
  let q := y/(w-y)
  have pos : 0 ≤ q := div_nonneg hy.le (sub_nonneg.mpr w₀.le)
  have p : 4*(L*q)*N ≤ 1 := by
    have t : 4*(L*q)*N = (4*L*y*N)/(w-y) := by unfold q;ring
    rw [t,div_le_iff₀ (sub_pos.mpr w₀)]
    linarith
  have sm : 4*(L*q) ≤ 1 := (le_mul_of_one_le_right (by positivity) u).trans p
  have h : Shape a b c q := by
    refine ⟨show x ≤ x+y by linarith,show x+y ≤ x+w by linarith,pos,?_,?_⟩
    · linarith [le_mul_of_one_le_left pos l]
    change x+y-x = q*(x+w-(x+y))
    rw [show x+w-(x+y) = w-y by ring,div_mul_cancel₀ y (sub_ne_zero.mpr w₀.ne')]
    ring
  cases o
  · exact ⟨_,h.surge l sm,p,h.bonus l sm⟩
  exact ⟨_,(h.surge l sm).flip,p,(h.bonus l sm).flip⟩


def InternalTimes (c : Layer) :=
  ∀ t, 0 < (Slots.time c t).val ∧ (Slots.time c t).val < 1

theorem internal_times (s : ℝ) (i : ℕ) : ∀ᵐ ω ∂law s, InternalTimes (ω i) := by
  refine (measurePreserving_eval_infinitePi (fun _ => layerLaw s) i).quasiMeasurePreserving.ae
    (ae_all_iff.mpr fun t => ?_)
  have l : ∀ᵐ x : U ∂volume, 0 < x.val ∧ x.val < 1 := by
    have a (x : U) : ∀ᵐ t ∂volume, t ≠ x := by
      simpa only [ae_iff,not_not,Set.ofPred_eq_eq_singleton] using
        (measure_singleton (μ := volume) x)
    filter_upwards [a 0,a 1] with x g h
    have g' : (0 : U) < x := lt_of_le_of_ne bot_le g.symm
    have h' : x < (1 : U) := lt_of_le_of_ne le_top h
    exact ⟨g',h'⟩
  exact (measurePreserving_eval_infinitePi (fun _ => clockLaw s) t.1).quasiMeasurePreserving.ae
    ((Slots.clock_stamp s t.2).quasiMeasurePreserving.ae l)

theorem orient {t u : U} (g : 0 < t.val) (h : t.val < 1)
    (p : 0 < u.val) (q : u.val < 1) (k : |t.val-u.val| < a) :
    ∃ o, 0 < (side o t).val ∧ 0 < (side o u).val ∧
      min (side o t).val (side o u).val ≤ 1/2 ∧
      |(side o t).val-(side o u).val| < a := by
  by_cases w : t.val ≤ 1/2
  · exact ⟨false,g,p,(min_le_left ..).trans w,k⟩
  refine ⟨true,show 0 < 1-t.val by linarith,show 0 < 1-u.val by linarith,
    (min_le_left ..).trans (show 1-t.val ≤ 1/2 by linarith),?_⟩
  change |1-t.val-(1-u.val)| < a
  rw [show 1-t.val-(1-u.val) = -(t.val-u.val) by ring,abs_neg]
  exact k

theorem cell_anchor (t u : ℝ) (g : 0 < t) (h : 0 < u)
    (k : min t u ≤ 1/2) (e : |t-u| < a) (z : 1 ≤ (N:ℝ)*a) :
    ∃ j : Fin N, Admissible (j.val*a) ∧ j.val*a < t ∧ t < j.val*a+3*a ∧
      j.val*a < u ∧ u < j.val*a+3*a := by
  have f : 0 < a := (abs_nonneg _).trans_lt e
  let n := ⌊min t u / a⌋₊
  have l := (Nat.floor_le (div_nonneg (le_min g.le h.le) f.le))
  have s : (n:ℝ)*a ≤ min t u := (le_div_iff₀ f).mp l
  have m : min t u < (n+1:ℝ)*a := (div_lt_iff₀ f).mp (Nat.lt_floor_add_one _)
  have i : n < N := Nat.cast_lt (α := ℝ) |>.mp (lt_of_mul_lt_mul_right (by linarith) f.le)
  have b : ((n-1:ℕ):ℝ)*a < min t u ∧ min t u < ((n-1:ℕ):ℝ)*a+2*a := by
    by_cases x : n = 0
    · rw [x] at m ⊢
      simp only [Nat.cast_zero,zero_add,one_mul] at m
      simp only [Nat.zero_sub,Nat.cast_zero,zero_mul,zero_add]
      exact ⟨lt_min g h,by linarith⟩
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    constructor <;> linarith
  refine ⟨⟨n-1,by omega⟩,⟨by positivity,b.1.le.trans k⟩,
    b.1.trans_le (min_le_left ..),?_,b.1.trans_le (min_le_right ..),?_⟩ <;>
    simp only <;> rcases lt_min_iff.mp b.1 with ⟨_,_⟩ <;>
    rcases min_lt_iff.mp b.2 with l|l <;> linarith [abs_lt.mp e]



def crowded (E : Finset Edge) (i n : ℕ) (o : Bool) (x w : ℝ) :=
  {ω : Sample | n ≤ (Change.active (band o x w) E (ω i)).card}

theorem crowded_meas (E : Finset Edge) (i n : ℕ) (o : Bool) (x w : ℝ) :
    MeasurableSet (crowded E i n o x w) :=
  measurableSet_le measurable_const ((measurable_of_countable (fun A : Finset Tick => A.card)).comp
    ((active_meas E (band_meas ..)).comp (measurable_pi_apply i)))

theorem gap_split (k : InternalTimes (ω i)) (z : 1 ≤ (N:ℝ)*a)
    (h : ¬ Gapped E a (ω i)) :
    (∃ o, ω ∈ crowded E i 1 o 0 (3*a)) ∨
    ∃ o, ∃ j : Fin N, Admissible (j.val*a) ∧ ω ∈ crowded E i 2 o (j.val*a) (3*a) := by
  unfold Gapped at h
  rcases not_and_or.mp h with h|h
  · left
    push Not at h
    obtain ⟨t,b,l⟩ := h
    obtain ⟨u,v⟩ := k t
    by_cases x : a ≤ (Slots.time (ω i) t).val
    · have e := l x
      refine ⟨true,Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨b,?_⟩⟩⟩
      change 0 < 1-(Slots.time (ω i) t).val ∧ 1-(Slots.time (ω i) t).val < 0+3*a
      constructor <;> linarith
    refine ⟨false,Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨b,?_⟩⟩⟩
    exact ⟨u,show (Slots.time (ω i) t).val < 0+3*a by linarith⟩
  right
  push Not at h
  obtain ⟨t,b,u,e,j,l⟩ := h
  obtain ⟨o,o₁,o₂,m,f⟩ := orient (k t).1 (k t).2 (k u).1 (k u).2 l
  obtain ⟨n,d,g,p,q,r⟩ := cell_anchor _ _ o₁ o₂ m f z
  refine ⟨o,n,d,?_⟩
  have x : ({t,u} : Finset Tick) ⊆ Change.active (band o (n.val*a) (3*a)) E (ω i) :=
    Finset.insert_subset (Finset.mem_filter.mpr ⟨b,g,p⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨e,q,r⟩))
  exact (show 2 ≤ ({t,u} : Finset Tick).card by simp [j]).trans (Finset.card_le_card x)


end Renewal
end Account
end Room
end Trace
end Toth
