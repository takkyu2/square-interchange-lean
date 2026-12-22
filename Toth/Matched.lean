module

public import Toth.MarkedPerm
public import Toth.EndFourth

/-! The exact finite-set score change when a local operation realizes the virtual transposition. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

variable {s t : ℝ} {w u : World} {x y a : Site}

structure Matches (s : ℝ) (x y : Site) (w u : World) : Prop where
  free_x : w.2 x = false
  free_y : w.2 y = false
  effect : ∀ a, forward s true a u = point (switched (plane s w.1) x y) w.2 a true

theorem Matches.symm (h : Matches s x y w u) : Matches s y x w u :=
  ⟨h.free_y,h.free_x,fun a => by rw [h.effect a,switched,switched,Equiv.swap_comm x y]⟩

theorem Matches.outer (h : Matches s x y w u) (m : Complete s w)
    (p : ¬starts s a x w) (q : ¬starts s a y w) :
    forward s true a u = forward s true a w := by
  rw [h.effect,forward]
  by_cases e : w.2 a = true
  · obtain ⟨n,k⟩ := m.forward_ok a e
    exact k.unchanged h.free_x h.free_y (fun v => p ((starts_iff m.inv).mpr ⟨n,k,v⟩))
      (fun v => q ((starts_iff m.inv).mpr ⟨n,k,v⟩))
  have b (f : Site → Site) : point f w.2 a true = a := by
    by_contra v
    obtain ⟨_,l⟩ := moved_iff.mp v
    exact e l.2.1
  rw [b,b]

def different (s : ℝ) (x y : Site) (w : World) :=
  active s x w ∧ active s y w ∧ previous s false x w ≠ previous s false y w

theorem different_comm : different s x y w ↔ different s y x w :=
  ⟨fun h => ⟨h.2.1,h.1,h.2.2.symm⟩,fun h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩

theorem Matches.one (h : Matches s x y w u) (m : Complete s w) (k : Complete s u)
    (e : ¬different s x y w) (a : Site) : forward s true a u = forward s true a w := by
  by_contra v
  have hit (z : Site) (l : forward s true z u ≠ forward s true z w) :
      starts s z x w ∨ starts s z y w := or_iff_not_imp_left.mpr
    (fun p => by_contra fun q => l (h.outer m p q))
  obtain ⟨b,hb⟩ := m.bij.2 (forward s true a u)
  change forward s true b w = forward s true a u at hb
  have ne : a ≠ b := by rintro rfl; exact v hb.symm
  have r : forward s true b u ≠ forward s true b w := fun g => ne (k.bij.1 (hb.symm.trans g.symm))
  rcases hit a v with l|l <;> rcases hit b r with f|f
  · exact ne (l.2.symm.trans f.2)
  · exact e ⟨l.1,f.1,by rw [l.2,f.2];exact ne⟩
  · exact e ⟨f.1,l.1,by rw [f.2,l.2];exact ne.symm⟩
  exact ne (l.2.symm.trans f.2)

theorem Matches.inner (h : Matches s x y w u) (m : Complete s w) (d : different s x y w) :
    forward s true (previous s false x w) u = forward s false y w := by
  have p : starts s (previous s false x w) x w := ⟨d.1,rfl⟩
  have q : starts s (previous s false y w) y w := ⟨d.2.1,rfl⟩
  obtain ⟨_,k,f⟩ := (starts_iff m.inv).mp p
  obtain ⟨_,l,g⟩ := (starts_iff m.inv).mp q
  rw [h.effect,end_starts m.inv q]
  exact k.swap_end l m.inv.1.injective d.2.2 f g

def single (s : ℝ) (x y : Site) (w : World) :=
  if different s x y w then
    sqDist (previous s false x w) (forward s false y w) -
    sqDist (previous s false x w) (forward s false x w)
  else 0

theorem single_pair (s : ℝ) (x y : Site) (w : World) :
    single s x y w + single s y x w = 2 * delta s x y w := by
  rw [single,single,different_comm (x := y) (y := x),delta]
  by_cases h : active s x w
  · by_cases k : active s y w
    · by_cases e : previous s false x w = previous s false y w
      · simp [different,e,inner]
      simp only [different,h,k,e,ne_eq,not_false_eq_true,and_self,↓reduceIte,z,difference]
      ring
    simp [different,z,k]
  simp [different,z,h]

theorem Matches.row (h : Matches s x y w u) (m : Complete s w) (k : Complete s u)
    (a : Site) :
    lengthSq s a u - lengthSq s a w =
      (if previous s false x w = a then single s x y w else 0) +
      (if previous s false y w = a then single s y x w else 0) := by
  by_cases e : different s x y w
  · have f := different_comm.mp e
    by_cases ha : previous s false x w = a
    · subst a
      have r := end_starts m.inv (a := previous s false x w) (x := x) ⟨e.1,rfl⟩
      rw [lengthSq,lengthSq,h.inner m e,← r,ite_eq_left rfl,ite_eq_right e.2.2.symm,add_zero,
        single,ite_eq_left e]
    by_cases hb : previous s false y w = a
    · subst a
      have r := end_starts m.inv (a := previous s false y w) (x := y) ⟨e.2.1,rfl⟩
      rw [lengthSq,lengthSq,h.symm.inner m f,← r,ite_eq_left rfl,ite_eq_right ha,zero_add,
        single,ite_eq_left f]
    rw [lengthSq,lengthSq,h.outer m (fun v => ha v.2) (fun v => hb v.2),sub_self,
      ite_eq_right ha,ite_eq_right hb,zero_add]
  have f := mt different_comm.mpr e
  simp [lengthSq,h.one m k e,single,e,f]

theorem Matches.total (h : Matches s x y w u) (m : Complete s w) (k : Complete s u)
    (A : Finset Site) :
    total s A u - total s A w =
      (if previous s false x w ∈ A then single s x y w else 0) +
      (if previous s false y w ∈ A then single s y x w else 0) := by
  simp only [Marks.total,← Finset.sum_sub_distrib,h.row m k,Finset.sum_add_distrib,Finset.sum_ite_eq]

theorem measurable_different (s : ℝ) (x y : Site) : MeasurableSet {w | different s x y w} :=
  (active_meas s x).inter ((active_meas s y).inter
    (measurableSet_eq_fun (measurable_previous s false x) (measurable_previous s false y)).compl)

theorem sqDist_cross (a b : Site) : sqDist a b ≤ 2 * (sqDist 0 a + sqDist 0 b) := by
  simp [sqDist]
  nlinarith [sq_nonneg ((a.1:ℝ)+b.1),sq_nonneg ((a.2:ℝ)+b.2)]

theorem end_integrable (hs : 0 < s) (ht : 1 ≤ t) (p : Bool) (a : Site)
    (k : sqDist 0 a ≤ t) : Integrable (fun w => sqDist 0 (endpt s p a w)) (joint s t) := by
  have m : Measurable (fun w => sqDist 0 (endpt s p a w)) :=
    (measurable_of_countable (sqDist 0)).comp (measurable_endpt s p a)
  exact ((memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr
    (fourth_end hs ht p a k).1).integrable (by norm_num)

theorem cross_integrable (hs : 0 < s) (ht : 1 ≤ t) (x y : Site) (hx : sqDist 0 x ≤ t)
    (hy : sqDist 0 y ≤ t) :
    Integrable (fun w => sqDist (previous s false x w) (forward s false y w)) (joint s t) := by
  have m : Measurable (fun w => sqDist (previous s false x w) (forward s false y w)) := by
    have mb := (measurable_of_countable (fun a : Site × Site => sqDist a.1 a.2)).comp
      ((measurable_previous s false x).prodMk (measurable_forward s false y))
    simpa only [comp_def] using mb
  have u : Integrable (fun w => 2 * (sqDist 0 (previous s false x w) +
      sqDist 0 (forward s false y w))) (joint s t) := by
    have h := ((end_integrable hs ht false x hx).add (end_integrable hs ht true y hy)).const_mul (2:ℝ)
    simpa only [endpt,Bool.false_eq_true,↓reduceIte,Pi.add_apply] using h
  refine u.mono' m.aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (sqDist_nonneg ..)]
  exact sqDist_cross (previous s false x w) (forward s false y w)

theorem single_integrable (hs : 0 < s) (ht : 1 ≤ t) (x y : Site) (hx : sqDist 0 x ≤ t)
    (hy : sqDist 0 y ≤ t) : Integrable (single s x y) (joint s t) := by
  have e := (cross_integrable hs ht x y hx hy).sub (cross_integrable hs ht x x hx hx)
  exact e.indicator (measurable_different s x y)

end Marks
end Toth
