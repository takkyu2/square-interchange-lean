module

public import Toth.Substitution
public import Toth.Reversal

/-! Stretch a prescribed interval while fixing both ends of a slab. Use the CDF of the exact density, including the contracted region. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Change

open Function Real


abbrev U := unitInterval
variable {φ : U → U} {w : U → ℝ≥0∞}

theorem by_mass (h : StrictMono φ) (t : Continuous φ)
    (z : φ 0 = 0) (e : φ 1 = 1) (m : Measurable w)
    (p : ∀ x, (∫⁻ y in Iic x, w y) = ENNReal.ofReal (φ x : ℝ)) :
    Rule volume φ w := by
  have u : (volume.withDensity w) univ = 1 := by
    have q : Iic (1:U) = univ := Iic_top
    rw [← q,withDensity_apply _ measurableSet_Iic,p,e]
    simp
  let : IsProbabilityMeasure (volume.withDensity w) := ⟨u⟩
  have mp : MeasurePreserving φ (volume.withDensity w) volume := by
    refine ⟨t.measurable,Measure.ext_of_Iic _ _ fun y => ?_⟩
    obtain ⟨x,_,rfl⟩ := intermediate_value_Icc (show (0:U) ≤ 1 from zero_le_one)
      t.continuousOn (show y ∈ Icc (φ 0) (φ 1) by rw [z,e]; exact ⟨bot_le,le_top⟩)
    have a : φ ⁻¹' Iic (φ x) = Iic x := Set.ext fun _ => h.le_iff_le
    rw [Measure.map_apply t.measurable measurableSet_Iic,a,withDensity_apply _ measurableSet_Iic,
      p,unitInterval.volume_Iic]
  refine ⟨t.measurable,m,fun f l => ?_⟩
  have k := mp.lintegral_comp l
  exact (lintegral_withDensity_eq_lintegral_mul volume m (l.comp t.measurable)).symm.trans k

def part (a b x : U) : ℝ := max ((min b x:U).val - a.val) 0

variable {a b c x y : U} {q r : ℝ}

theorem part_nonneg (a b x : U) : 0 ≤ part a b x := le_max_right _ _

theorem part_lipschitz (a b : U) (h : x ≤ y) :
    part a b x ≤ part a b y ∧ part a b y ≤ part a b x + (y.val - x.val) := by
  unfold part
  have val (u : U) : (min b u:U).val = min b.val u.val := rfl
  rw [val,val]
  change x.val ≤ y.val at h
  constructor
  · gcongr
  rcases le_total y.val b.val with k|k
  · rw [min_eq_right k,min_eq_right (h.trans k)]
    exact max_le (by linarith [le_max_left (x.val-a.val) 0])
      (by linarith [le_max_right (x.val-a.val) 0])
  rw [min_eq_left k]
  rcases le_total x.val b.val with j|j
  · rw [min_eq_right j]
    exact max_le (by linarith [le_max_left (x.val-a.val) 0])
      (by linarith [le_max_right (x.val-a.val) 0])
  rw [min_eq_left j]
  linarith

structure Shape (a b c : U) (q : ℝ) : Prop where
  first : a ≤ b
  last : b ≤ c
  pos : 0 ≤ q
  small : 4*q ≤ 1
  matchLen : b.val-a.val = q*(c.val-b.val)

def height (a b c : U) (q : ℝ) (x : U) := part a b x - q*part b c x

def shift (a b c : U) (q r : ℝ) (x : U) := x.val + r*height a b c q x

theorem Shape.low (h : Shape a b c q) (j : x ≤ a) : height a b c q x = 0 := by
  simp only [height,part,min_eq_right (j.trans h.first),min_eq_right ((j.trans h.first).trans h.last)]
  rw [max_eq_right (sub_nonpos.mpr (show x.val ≤ a.val from j)),max_eq_right (sub_nonpos.mpr (show x.val ≤ b.val from j.trans h.first))]
  ring

theorem Shape.high (h : Shape a b c q) (j : c ≤ x) : height a b c q x = 0 := by
  rw [height,part,part,min_eq_left (h.last.trans j),min_eq_left j,
    max_eq_left (sub_nonneg.mpr (show a.val ≤ b.val from h.first)),max_eq_left (sub_nonneg.mpr (show b.val ≤ c.val from h.last)),
    h.matchLen,sub_self]

theorem Shape.gap (h : Shape a b c q) (v : 1 ≤ r ∧ 2*r*q ≤ 1) (t : x ≤ y) :
    y.val-x.val ≤ 2*(shift a b c q r y - shift a b c q r x) := by
  obtain ⟨g,k⟩ := part_lipschitz b c t
  have i := (part_lipschitz a b t).1
  have j : 0 ≤ r := by linarith [v.1]
  have e : 2*r*q ≤ 1 := v.2
  have z : 0 ≤ q := h.pos
  have lt : x.val ≤ y.val := t
  unfold shift height
  linarith [mul_le_mul_of_nonneg_left i j,mul_le_mul_of_nonneg_left k (mul_nonneg j z),
    mul_le_mul_of_nonneg_right e (sub_nonneg.mpr lt)]

theorem Shape.rise (h : Shape a b c q) (v : 1 ≤ r ∧ 2*r*q ≤ 1) :
    StrictMono (shift a b c q r) := by
  intro x y i
  linarith [h.gap v i.le,show x.val < y.val from i]

theorem Shape.fixed (h : Shape a b c q) (r : ℝ) :
    shift a b c q r 0 = 0 ∧ shift a b c q r 1 = 1 := by
  simp [shift,h.low (x := 0) bot_le,h.high (x := 1) le_top]

def Shape.warp (h : Shape a b c q) (v : 1 ≤ r ∧ 2*r*q ≤ 1) (x : U) : U :=
  ⟨shift a b c q r x, (h.fixed r).1 ▸ (h.rise v).monotone (show (0:U) ≤ x from bot_le),
    (h.fixed r).2 ▸ (h.rise v).monotone (show x ≤ (1:U) from le_top)⟩

theorem Shape.continuous (h : Shape a b c q) (v : 1 ≤ r ∧ 2*r*q ≤ 1) :
    Continuous (h.warp v) := by
  unfold warp shift height part
  fun_prop



def extra (a b : U) (r : ℝ) : U → ℝ≥0∞ :=
  (Ioc a b).indicator (fun _ => ENNReal.ofReal r)

theorem extra_meas (a b : U) (r : ℝ) : Measurable (extra a b r) :=
  measurable_const.indicator measurableSet_Ioc

theorem extra_sum (a b x : U) (r : ℝ) :
    (∫⁻ y in Iic x, extra a b r y) = ENNReal.ofReal (r * part a b x) := by
  rw [extra,lintegral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    Ioc_inter_Iic, setLIntegral_const,unitInterval.volume_Ioc,
    ENNReal.ofReal_mul' (part_nonneg ..)]
  simp [part]

def slope (a b c : U) (q r : ℝ) (x : U) : ℝ≥0∞ :=
  if x ∈ Ioc a b then ENNReal.ofReal (1+r)
  else if x ∈ Ioc b c then ENNReal.ofReal (1-r*q) else 1

theorem slope_meas (a b c : U) (q r : ℝ) : Measurable (slope a b c q r) :=
  Measurable.ite measurableSet_Ioc measurable_const
    (Measurable.ite measurableSet_Ioc measurable_const measurable_const)

theorem Shape.pay (h : Shape a b c q) (v : 1 ≤ r ∧ 2*r*q ≤ 1) :
    (fun x => slope a b c q r x + extra b c (r*q) x) =
      (fun x => 1 + extra a b r x) := by
  have j : 0 ≤ r := le_trans zero_le_one v.1
  have s : 0 ≤ 1-r*q := by linarith [v.2]
  funext x
  by_cases e : x ∈ Ioc a b
  · have w : x ∉ Ioc b c := fun u => u.1.not_ge e.2
    simp [slope,extra,e,w,ENNReal.ofReal_add zero_le_one j]
  by_cases d : x ∈ Ioc b c
  · simp [slope,extra,e,d,← ENNReal.ofReal_add s (mul_nonneg j h.pos)]
  simp [slope,extra,e,d]

theorem Shape.rule (h : Shape a b c q) (v : 1 ≤ r ∧ 2*r*q ≤ 1) :
    Rule volume (h.warp v) (slope a b c q r) := by
  refine by_mass (fun _ _ i => h.rise v i) (h.continuous v)
    (Subtype.ext (h.fixed r).1) (Subtype.ext (h.fixed r).2) (slope_meas ..) ?_
  intro x
  have j : 0 ≤ r := le_trans zero_le_one v.1
  have w := congrArg (fun f => ∫⁻ y in Iic x, f y) (h.pay v)
  dsimp only at w
  rw [lintegral_add_right _ (extra_meas b c _),lintegral_add_right _ (extra_meas a b _),
    extra_sum,extra_sum,setLIntegral_const,one_mul,unitInterval.volume_Iic] at w
  refine (ENNReal.add_left_inj (ENNReal.ofReal_ne_top (r := r*q*part b c x))).mp ?_
  rw [w,← ENNReal.ofReal_add x.property.1 (mul_nonneg j (part_nonneg ..)),
    ← ENNReal.ofReal_add (h.warp v x).property.1 (mul_nonneg (mul_nonneg j h.pos) (part_nonneg ..))]
  congr 1
  unfold warp shift height
  dsimp
  ring

end Change
end Toth
