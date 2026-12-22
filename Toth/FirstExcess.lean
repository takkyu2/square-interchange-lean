module

public import Toth.Scan

/-! A positive excess rate for consuming many distinct rings before wrapping around the time circle. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Trace
namespace Pace

open Real Function

variable {s a B : ℝ} {p : Point} {l : List Point} {ω : Sample}

def margin (s a : ℝ) := a/2 - 4 * ((boost (rate s) a:ℝ) - rate s)

theorem margin_pos (s : ℝ) (h : 0 < s) : ∃ a : ℝ, 0 < a ∧ 0 < margin s a := by
  let r := (rate s : ℝ)
  have low : 0 ≤ r := NNReal.coe_nonneg _
  have high : 8*r < 1 := by
    rw [show r = s / pieces s from rate_eq s h,← mul_div_assoc,
      div_lt_iff₀ (by unfold pieces; positivity),one_mul,pieces]
    push_cast
    linarith [Nat.le_ceil (8*s)]
  let a := (1 - 8*r)/2
  have ha : 0 < a := by unfold a; linarith
  have ub : a < 1 := by unfold a; linarith
  have e := mul_le_mul_of_nonneg_left
    (sub_le_sub_right (exp_bound_div_one_sub_of_interval ha.le ub) 1) low
  have u : r * (1 / (1-a) - 1) < a/8 := by
    have d : 0 < 1-a := by linarith
    field_simp
    nlinarith [show 8*r < 1 - a by unfold a; linarith]
  refine ⟨a,ha,?_⟩
  change 0 < a/2 - 4*(r*exp a - r)
  linarith [e.trans_lt u]

def Over (s a B : ℝ) (l : List Point) : Prop :=
  l.Nodup ∧ B + (a * pieces s) * (laps l + 1) ≤ margin s a * (l.length + 1)

theorem over_rate (h : ω ∈ along s p l) (ip : p.2.1 < pieces s)
    (ha : 0 < a) (f : Over s a B l) :
    (scan (p::l)).card * ((boost (rate s) a:ℝ) - rate s) -
      a * sumRings (scan (p::l)) ω ≤ -B := by
  have u := pieces_bound h ip
  have v := twice h f.1
  have j : l.length + 1 ≤ 2 * sumRings (scan (p::l)) ω + 2 * (pieces s * (laps l + 1)) := by
    have : 1 ≤ pieces s * (laps l + 1) := Nat.one_le_iff_ne_zero.mpr (by unfold pieces; positivity)
    omega
  have x := scan_le (p::l)
  rw [List.length_cons] at x
  have y : ((scan (p::l)).card:ℝ) ≤ 4 * (l.length + (1:ℝ)) := by exact_mod_cast x
  have z : (l.length:ℝ) + 1 ≤ 2 * sumRings (scan (p::l)) ω +
      2 * ((pieces s:ℝ) * (laps l + 1)) := by exact_mod_cast j
  have k : 0 ≤ (boost (rate s) a:ℝ) - rate s :=
    sub_nonneg.mpr (le_mul_of_one_le_right (NNReal.coe_nonneg _) (one_le_exp_iff.mpr ha.le))
  have g := f.2
  unfold margin at g
  linarith [mul_le_mul_of_nonneg_right y k,mul_le_mul_of_nonneg_left z ha.le]

def FirstOver (s a B : ℝ) (l : List Point) : Prop :=
  Over s a B l ∧ ∀ v, v <+: l → v.length < l.length → ¬ Over s a B v

def exceeds (s a B : ℝ) (p : Point) : Set Sample :=
  {ω | ∃ l, ω ∈ along s p l ∧ Over s a B l}

theorem first_over (h : ω ∈ exceeds s a B p) :
    ∃ l, ω ∈ along s p l ∧ FirstOver s a B l := by
  have t : ∃ n, ∃ l : List Point, l.length = n ∧ ω ∈ along s p l ∧ Over s a B l := by
    obtain ⟨l,i,j⟩ := h
    exact ⟨_,l,rfl,i,j⟩
  obtain ⟨l,el,w,k⟩ := Nat.find_spec t
  refine ⟨l,w,k,?_⟩
  rintro v ⟨u,rfl⟩ hv f
  exact Nat.find_min t (el ▸ hv) ⟨v,rfl,⟨w.1,w.2.prefix ⟨u,rfl⟩⟩,f⟩

theorem first_unique {v : List Point} (h : ω ∈ along s p l) (k : ω ∈ along s p v)
    (f : FirstOver s a B l) (g : FirstOver s a B v) : l = v := by
  rcases lt_trichotomy l.length v.length with m | m | m
  · exact (g.2 _ (comparable h k m.le) m f.1).elim
  · exact (comparable h k m.le).eq_of_length m
  exact (f.2 _ (comparable k h m.le) m g.1).elim

theorem short_read (h : 0 < a) (ip : p.2.1 < pieces s) (B : ℝ) :
    law s (exceeds s a B p) ≤ ENNReal.ofReal (exp (-B)) *
      tilted (boost (rate s) a) {ω | Valid ω p} := by
  let T := {l | FirstOver s a B l}
  let F (l : T) := along s p l.val
  have dj : Pairwise (onFun Disjoint F) := by
    intro l k ne
    exact Set.disjoint_left.mpr fun _ b c => ne (Subtype.ext (first_unique b c l.property k.property))
  have sub : exceeds s a B p ⊆ ⋃ i, F i := by
    intro ω hω
    obtain ⟨l,w,k⟩ := first_over hω
    exact mem_iUnion.mpr ⟨⟨l,k⟩,w⟩
  have sub' : (⋃ i, F i) ⊆ {ω | Valid ω p} :=
    iUnion_subset fun _ _ t => t.1
  refine (measure_mono sub).trans (le_trans ?_ (mul_le_mul_right (measure_mono sub') _))
  rw [measure_iUnion dj (fun _ => measurable_along ..),
    measure_iUnion dj (fun _ => measurable_along ..),← ENNReal.tsum_mul_left]
  exact tsum_le_tsum (fun l => change_rate _ _ _ (measurable_along ..) (local_along s p l.val)
    (fun _ w => over_rate w ip h l.property.1))

end Pace
end Trace
end Toth
