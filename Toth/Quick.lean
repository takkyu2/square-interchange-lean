module

public import Toth.Inlet
public import Toth.Divergence

/-! Fast transversal intensity including the entire transverse line. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Trace

def Quick (s : ℝ) (ω : Sample) (x : Site) (d : Dir) (n l : ℕ) (k : Index) :=
  Active s ω x d k ∧ ∃ y i, Track s ω (above d (coord d x)) (landing x d k) y i ∧
    coord d x + n ≤ coord d y.1 ∧ i ≤ l

def fast (s : ℝ) (ω : Sample) (x : Site) (d : Dir) (n l : ℕ) :=
  (ports s ω x d).filter (Quick s ω x d n l)

def tally (s : ℝ) (x : Site) (d : Dir) (n l : ℕ) (ω : Sample) : ℝ :=
  (fast s ω x d n l).card

def quickMean (s : ℝ) (d : Dir) (n l : ℕ) := ∫ ω, tally s 0 d n l ω ∂law s

def fastFlux (s : ℝ) (n l : ℕ) := (∑ d, quickMean s d n l) / 4

def fastCount (s : ℝ) (i l : ℕ) := (2:ℝ)^i * fastFlux s (2^i) l

variable {s : ℝ} {ω : Sample} {p q r : Point} {k : Index} {x : Site} {d : Dir}
  {m n i l : ℕ} {U : Set Site}

theorem Track.beyond {t : ℤ} (h : Track s ω (above d t) p q l) : Beyond s ω d t p q := by
  induction h with
  | nil => exact .refl
  | snoc _ e f ih => exact .tail ih ⟨e,f⟩

theorem Beyond.track {t : ℤ} (h : Beyond s ω d t p q) :
    ∃ l, Track s ω (above d t) p q l := by
  induction h with
  | refl => exact ⟨_,.nil⟩
  | tail _ e ih =>
    obtain ⟨_,a⟩ := ih
    exact ⟨_,.snoc a e.1 e.2⟩

theorem Quick.through (h : Quick s ω x d n l k) : Through s ω x d n k := by
  obtain ⟨ha,y,_,t,e,_⟩ := h
  exact ⟨ha,y,t.beyond,e⟩

theorem measurable_quick (s : ℝ) (x : Site) (d : Dir) (n l : ℕ) (k : Index) :
    Measurable fun ω => Quick s ω x d n l k := by
  have ma : Measurable fun ω => Active s ω x d k :=
    measurable_const.and (measurableSet_setOfPred.mp (measurableSet_lt measurable_const
      ((measurable_pi_apply (leg x d)).comp (measurable_pi_apply k.1)).fst))
  exact ma.and (Measurable.exists fun y => Measurable.exists fun i =>
    (measurable_track ..).and measurable_const)

@[simp] theorem mem_fast : k ∈ fast s ω x d n l ↔ Quick s ω x d n l k := by
  simp only [fast,Finset.mem_filter,mem_ports]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

theorem tally_eq (s : ℝ) (x : Site) (d : Dir) (n l : ℕ) (ω : Sample) :
    tally s x d n l ω = ∑' k, if Quick s ω x d n l k then (1:ℝ) else 0 := by
  rw [tsum_eq_sum (s := ports s ω x d) (fun k h => ite_eq_right (fun a => h (mem_ports.mpr a.1))),
    Finset.sum_boole]
  rfl

theorem measurable_tally (s : ℝ) (x : Site) (d : Dir) (n l : ℕ) :
    Measurable (tally s x d n l) := by
  simp_rw [funext (tally_eq s x d n l)]
  exact Measurable.tsum fun k => Measurable.ite (measurable_quick s x d n l k).setOf
    measurable_const measurable_const

theorem tally_le (s : ℝ) (x : Site) (d : Dir) (n l : ℕ) (ω : Sample) :
    tally s x d n l ω ≤ count s x d n ω :=
  Nat.cast_le.mpr (Finset.card_le_card fun _ e => mem_passes.mpr (mem_fast.mp e).through)

theorem integrable_tally (s : ℝ) (x : Site) (d : Dir) (n l : ℕ) :
    Integrable (tally s x d n l) (law s) := by
  apply (integrable_count s x d n).mono' (measurable_tally ..).aestronglyMeasurable
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_of_nonneg (show 0 ≤ tally s x d n l ω from Nat.cast_nonneg _)]
  exact tally_le ..

theorem offset_above (v x : Site) (d : Dir) (y : Site) :
    y ∈ above d (coord d x) ↔ y+v ∈ above d (coord d (x+v)) := by
  simp [above,coord_add]

theorem offset_quick (s : ℝ) (v : Site) (ω : Sample) (x : Site) (d : Dir) (n l : ℕ) (k : Index) :
    Quick s (shift v ω) x d n l k ↔ Quick s ω (x+v) d n l k := by
  have e : Active s (shift v ω) x d k ↔ Active s ω (x+v) d k := by
    have he : edgeShift v (leg x d) = leg (x+v) d := by
      change ((if d.1 then x else x - step d.2) + v,d.2) =
        (if d.1 then x + v else x + v - step d.2,d.2)
      split
      · rfl
      rw [sub_add_eq_add_sub]
    simp only [Active,shift,pull,he]
  refine and_congr e ((offset v).exists_congr fun y => exists_congr fun i => ?_)
  rw [offset_track _ _ _ (offset_above v x d),offset_landing]
  apply and_congr Iff.rfl
  change coord d x + n ≤ coord d y.1 ∧ _ ↔ coord d (x+v) + n ≤ coord d (y.1+v) ∧ _
  rw [coord_add,coord_add]
  omega

theorem tally_shift (s : ℝ) (x : Site) (d : Dir) (n l : ℕ) (ω : Sample) :
    tally s 0 d n l (shift x ω) = tally s x d n l ω := by
  have e : fast s (shift x ω) 0 d n l = fast s ω x d n l := by
    ext k
    rw [mem_fast,mem_fast,offset_quick,zero_add]
  simp only [tally,e]

theorem mean_tally (s : ℝ) (x : Site) (d : Dir) (n l : ℕ) :
    (∫ ω, tally s x d n l ω ∂law s) = quickMean s d n l := by
  have mp := measure_shift s x
  unfold quickMean
  conv_rhs => rw [← mp.map_eq,integral_map mp.measurable.aemeasurable
    (measurable_tally ..).aestronglyMeasurable]
  simp_rw [tally_shift]

theorem fastCount_le (s : ℝ) (i l : ℕ) : fastCount s i l ≤ scale s i := by
  unfold fastCount fastFlux scale conductance flux
  push_cast
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by norm_num)) (by positivity)
  exact Finset.sum_le_sum fun d _ => integral_mono (integrable_tally ..) (integrable_count ..)
    (fun _ => tally_le ..)

theorem fastFlux_nonneg (s : ℝ) (n l : ℕ) : 0 ≤ fastFlux s n l :=
  div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg (fun _ => Nat.cast_nonneg _))
    (by norm_num)

theorem Track.depart {t : ℤ} (h : Track s ω U p q l) (hp : p.1 ∈ U)
    (a : coord d p.1 ≤ t) (b : t < coord d q.1) :
    ∃ x ∈ U, coord d x = t ∧ ∃ k : Index, Active s ω x d k ∧
      ∃ i j, Track s ω U p (landing x d k) i ∧
        Track s ω (above d t) (landing x d k) q j ∧ i+j = l := by
  induction h with
  | nil => exact (b.not_ge a).elim
  | @snoc u v i h e f ih =>
    rcases le_or_gt (coord d u.1) t with hy|hy
    · obtain ⟨he,k,hk,rfl⟩ := e.cross hy b
      exact ⟨u.1,h.end_mem hp,he,k,hk,_,0,.snoc h e f,.nil,rfl⟩
    obtain ⟨x,hx,he,k,hk,m,n,hr,ht,eq⟩ := ih hy
    exact ⟨x,hx,he,k,hk,m,_,hr,.snoc ht e b,by omega⟩

end Trace
end Toth
