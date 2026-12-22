module

public import Toth.MarkTotal

/-! Assign every active site to its preceding mark, including one-mark finite cycles. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

variable {π ρ : Site → Site} {ξ : Mask} {x y a : Site} {i j n : ℕ} {s t : ℝ}

theorem arc_split (h : LeftInverse ρ π) (x : Site) (i j : ℕ) (ξ : Mask) :
    let y := π^[i+1] x
    Arc π ξ x (i+j+1) ↔ First ρ ξ y false i ∧ First π ξ y false j := by
  intro y
  have past (u : ℕ) (hu : u < i) : ρ^[u+1] y = π^[i-1-u+1] x := by
    unfold y
    rw [past_of_image h x (by omega)]
    congr 2
    omega
  have e : ρ^[i+1] y = x := h.iterate _ _
  have f : π^[j+1] y = π^[i+j+1+1] x := by
    unfold y
    rw [← iterate_add_apply,show j+1+(i+1) = i+j+1+1 by omega]
  have fut (u : ℕ) : π^[u+1] y = π^[i+u+1+1] x := by
    unfold y
    rw [← iterate_add_apply,show u+1+(i+1) = i+u+1+1 by omega]
  constructor
  · rintro ⟨⟨hx,k⟩,m⟩
    have hy : ξ y = false := k i (by omega)
    exact ⟨of_unmarked hy (fun u hu => (congrArg ξ (past u hu)).trans (k _ (by omega)))
      ((congrArg ξ e).trans hx),of_unmarked hy
      (fun u hu => (congrArg ξ (fut u)).trans (k _ (by omega))) ((congrArg ξ f).trans m)⟩
  rintro ⟨a,d⟩
  refine ⟨⟨(congrArg ξ e.symm).trans a.2.2.2,fun u hu => ?_⟩,
    (congrArg ξ f.symm).trans d.2.2.2⟩
  rcases lt_trichotomy u i with l|rfl|l
  · have t := a.2.2.1 (i-1-u) (by omega)
    rw [past _ (by omega),show i-1-(i-1-u) = u by omega] at t
    exact t
  · exact a.2.1
  have t := d.2.2.1 (u-i-1) (by omega)
  rw [fut,show i+(u-i-1)+1 = u by omega] at t
  exact t

theorem Arc.member (k : Arc π ξ a n) (h : LeftInverse ρ π) (hx : x ∈ middle π a n) :
    point ρ ξ x false ≠ x ∧ point π ξ x false ≠ x ∧
    point ρ ξ x false = a ∧ point π ξ x false = point π ξ a true := by
  obtain ⟨i,hi,rfl⟩ := mem_middle.mp hx
  obtain ⟨j,hj⟩ : ∃ j, n = i + j + 1 := ⟨n-i-1,by omega⟩
  subst n
  obtain ⟨u,v⟩ := (arc_split h a i j ξ).mp k
  exact ⟨u.moved,v.moved,u.point_eq.trans (h.iterate _ _),
    v.point_eq.trans (by rw [← iterate_add_apply,show j+1+(i+1) = i+j+1+1 by omega,k.end_eq])⟩

theorem of_live (h : LeftInverse ρ π) (g : LeftInverse π ρ)
    (u : point ρ ξ x false ≠ x) (v : point π ξ x false ≠ x) :
    ∃ n, Arc π ξ (point ρ ξ x false) n ∧ x ∈ middle π (point ρ ξ x false) n := by
  obtain ⟨i,a⟩ := moved_iff.mp u
  obtain ⟨j,b⟩ := moved_iff.mp v
  rw [a.point_eq]
  refine ⟨i+j+1,(arc_split h _ i j ξ).mpr ?_,mem_middle.mpr ⟨i,by omega,g.iterate _ _⟩⟩
  rw [g.iterate (i+1) x]
  exact ⟨a,b⟩

def Proper (s : ℝ) (w : World) :=
  LeftInverse (plane s (flip s w).1) (plane s w.1) ∧
  LeftInverse (plane s w.1) (plane s (flip s w).1)

theorem proper (hs : 0 < s) (t : ℝ) : ∀ᵐ w ∂joint s t, Proper s w := by
  have mf : MeasurePreserving Prod.fst (joint s t) (law s) := measurePreserving_fst
  filter_upwards [mf.quasiMeasurePreserving.ae (Reversal.inverse s hs),
    mf.quasiMeasurePreserving.ae (construction s hs).2.2] with w h k
  exact ⟨h,h.rightInverse_of_surjective k.1.2⟩

def starts (s : ℝ) (a x : Site) (w : World) : Prop :=
  active s x w ∧ previous s false x w = a

theorem starts_iff {w : World} (h : Proper s w) :
    starts s a x w ↔ ∃ n, Arc (plane s w.1) w.2 a n ∧ x ∈ middle (plane s w.1) a n := by
  constructor
  · rintro ⟨⟨u,v⟩,rfl⟩
    exact of_live (ξ := w.2) h.1 h.2 u v
  rintro ⟨n,k,l⟩
  obtain ⟨u,v,r,_⟩ := k.member h.1 l
  exact ⟨⟨u,v⟩,r⟩

theorem end_starts {w : World} (h : Proper s w) (k : starts s a x w) :
    forward s false x w = forward s true a w := by
  obtain ⟨_,m,l⟩ := (starts_iff h).mp k
  exact (m.member h.1 l).2.2.2

theorem measurable_starts (s : ℝ) (a x : Site) : MeasurableSet {w | starts s a x w} :=
  (active_meas s x).inter ((measurable_previous s false x) (measurableSet_singleton a))

def share (s : ℝ) (F : Finset Site) (a : Site) (w : World) :=
  F.expect fun x => if starts s a x w then (1:ℝ) else 0

theorem share_nonneg (s : ℝ) (F : Finset Site) (a : Site) (w : World) :
    0 ≤ share s F a w := Finset.expect_nonneg fun _ _ => by split <;> norm_num

theorem share_le (s : ℝ) (F : Finset Site) (a : Site) (w : World) :
    share s F a w ≤ 1 := by
  rcases F.eq_empty_or_nonempty with e | e
  · simp [share,e]
  exact Finset.expect_le e fun _ _ => by split <;> norm_num

theorem measurable_share (s : ℝ) (F : Finset Site) (a : Site) :
    Measurable (share s F a) := by
  unfold share
  simp only [Finset.expect_eq_sum_div_card]
  exact (Finset.measurable_fun_sum _ fun x _ =>
    Measurable.ite (measurable_starts s a x) measurable_const measurable_const).div_const _

def portion (s : ℝ) (F : Finset Site) (x : Site) (w : World) :=
  if active s x w then share s F (previous s false x w) w ^ 2 else 0

def cubic (s t : ℝ) (F : Finset Site) :=
  ∫ w, avg F (portion s F) w ∂joint s t

theorem measurable_portion (s : ℝ) (F : Finset Site) (x : Site) :
    Measurable (portion s F x) := by
  let g : Site × World → ℝ := fun v => share s F v.1 v.2
  have m : Measurable g :=
    measurable_from_prod_countable_right (f := g) fun a => measurable_share s F a
  exact Measurable.ite (active_meas s x)
    ((m.comp ((measurable_previous s false x).prodMk measurable_id)).pow_const 2) measurable_const

theorem portion_range (s : ℝ) (F : Finset Site) (x : Site) (w : World) :
    portion s F x w ∈ Icc (0:ℝ) 1 := by
  unfold portion
  split
  · exact ⟨sq_nonneg _,pow_le_one₀ (share_nonneg ..) (share_le ..)⟩
  simp

theorem portion_integrable (s t : ℝ) (F : Finset Site) (x : Site) :
    Integrable (portion s F x) (joint s t) :=
  (integrable_const (1:ℝ)).mono' (measurable_portion s F x).aestronglyMeasurable
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (portion_range s F x w).1]
      exact (portion_range s F x w).2)

theorem shares_sum (F A : Finset Site) (s : ℝ) (w : World) (f g : Site → ℝ)
    (e : ∀ a x, starts s a x w → f a = g x) (z : ∀ x, ¬active s x w → g x = 0) :
    ∑ a ∈ A, share s F a w * f a =
      F.expect (fun x => if previous s false x w ∈ A then g x else 0) := by
  simp only [share,Finset.expect_mul]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro x _
  by_cases h : active s x w
  · have u := e (previous s false x w) x ⟨h,rfl⟩
    simp [starts,h,ite_mul,Finset.sum_ite_eq,u]
  simp [starts,h,z x h]

theorem shares_le (F A : Finset Site) (s : ℝ) (w : World) (f g : Site → ℝ)
    (e : ∀ a x, starts s a x w → f a = g x) (z : ∀ x, ¬active s x w → g x = 0)
    (p : ∀ x, 0 ≤ g x) :
    ∑ a ∈ A, share s F a w * f a ≤ F.expect g := by
  rw [shares_sum F A s w f g e z]
  exact Finset.expect_le_expect fun x _ => by split <;> [exact le_rfl; exact p x]

theorem share_cube_le (F A : Finset Site) (s : ℝ) (w : World) :
    ∑ a ∈ A, share s F a w ^ 3 ≤ avg F (portion s F) w := by
  have u := shares_le F A s w (fun a => share s F a w ^ 2) (fun x => portion s F x w)
    (fun _ _ h => by simp [portion,h.1,h.2]) (fun _ h => by simp [portion,h])
    (fun x => (portion_range s F x w).1)
  simpa only [avg,pow_succ' _ 2] using u

end Marks
end Toth
