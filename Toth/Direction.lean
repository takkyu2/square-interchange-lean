module

public import Toth.Selector
public import Toth.Reversal

/-! From uniform exterior estimates to exclusion of finitely many infinite orbits. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Direction

def before (s : ℝ) (f g : Selector) (ω : Sample) :=
  OrderPair (plane s ω) (f.get ω) (g.get ω)

def mistake (s : ℝ) (f g : Selector) (ω : Sample) :=
  ¬ (before s f g ω ∨ before s g f ω)

theorem measurable_before (s : ℝ) (f g : Selector) : Measurable (before s f g) :=
  f.measurable.pred fun A => g.measurable.pred fun B =>
    measurable_orderPair (measurable_plane s) A B

theorem measurable_mistake (s : ℝ) (f g : Selector) : Measurable (mistake s f g) :=
  ((measurable_before s f g).or (measurable_before s g f)).not

def cross (s : ℝ) (J : Set Edge) (A B : Set Sample) : ℝ :=
  (pairLaw s).real {z | z.1 ∈ A ∧ replace J z.1 z.2 ∈ B}

def Outside (s : ℝ) : Prop :=
  ∀ (f g : Selector) (J : Finset Edge), Disjoint (f.J ∪ g.J) J →
    cross s J {ω | before s f g ω} {ω | before s g f ω} ≤
      3 * (law s).real {ω | mistake s f g ω}

variable {s : ℝ} {J : Set Edge} {A B : Set Sample} {c : ℝ}

theorem cross_bound (hb : MeasurableSet B)
    (h : ∀ K : Finset Edge, (K : Set Edge) ⊆ J → cross s K A B ≤ c) :
    cross s J A B ≤ c := by
  by_contra! he
  obtain ⟨K,hK⟩ := coupling_approx s hb (sub_pos.mpr he)
  let H := K.filter (· ∈ J)
  have hH : (H : Set Edge) ⊆ J := fun _ he => (Finset.mem_filter.mp he).2
  have he' := hK (measure_replace s J) (measure_replace s H) (by
    intro z i e hm
    simp [Function.uncurry,replace,H,hm])
  have hl : cross s J A B ≤ cross s H A B +
      (pairLaw s).real {z | replace J z.1 z.2 ∈ B ∧ replace H z.1 z.2 ∉ B} := by
    refine real_split (ae_of_all _ ?_)
    rintro z ⟨ha,hb'⟩
    by_cases hh : replace H z.1 z.2 ∈ B
    · exact .inl ⟨ha,hh⟩
    exact .inr ⟨hb',hh⟩
  change (pairLaw s).real {z | replace J z.1 z.2 ∈ B ∧ replace H z.1 z.2 ∉ B} <
    cross s J A B - c at he'
  linarith only [hl,he',h H hH]

theorem Outside.extend (ho : Outside s) (f g : Selector) (hd : ∀ e ∈ f.J ∪ g.J, e ∉ J) :
    cross s J {ω | before s f g ω} {ω | before s g f ω} ≤
      3 * (law s).real {ω | mistake s f g ω} :=
  cross_bound (measurable_before s g f).setOf fun K hk =>
    ho f g K (Finset.disjoint_left.mpr fun e he he' => hd e he (hk he'))

def forward (s : ℝ) (D E : Finset Site) : Set Sample :=
  {ω | ∃ i ∈ D, ∃ j ∈ E, Reach (plane s ω) i j}

theorem measurable_forward (s : ℝ) (D E : Finset Site) : MeasurableSet (forward s D E) :=
  (Measurable.exists fun i => measurable_const.and (Measurable.exists fun j =>
    measurable_const.and (measurable_reach (measurable_plane s) i j))).setOf

theorem symmetry (s : ℝ) (hs : 0 < s) (D E : Finset Site) :
    (law s).real (forward s D E) = (law s).real (forward s E D) := by
  rw [← (Reversal.measure_backward s).measureReal_preimage
    (measurable_forward s D E).nullMeasurableSet]
  apply measureReal_congr
  filter_upwards [Reversal.reach s hs] with ω h
  exact ⟨fun ⟨i,hi,j,hj,p⟩ => ⟨j,hj,i,hi,(h j i).mp p⟩,
    fun ⟨j,hj,i,hi,p⟩ => ⟨i,hi,j,hj,(h j i).mpr p⟩⟩

def fail (s : ℝ) (f g : Selector) (D E : Finset Site) : Set Sample :=
  {ω | ¬ f.ok s ω} ∪ {ω | ¬ g.ok s ω} ∪ (forward s D E ∩ forward s E D)

theorem measurable_fail (s : ℝ) (f g : Selector) (D E : Finset Site) :
    MeasurableSet (fail s f g D E) :=
  ((f.measurable_ok s).not.setOf.union (g.measurable_ok s).not.setOf).union
    ((measurable_forward s D E).inter (measurable_forward s E D))

variable {f g : Selector} {D E : Finset Site} {ω : Sample}

theorem consistent (hf : f.D ⊆ D) (hg : g.D ⊆ E)
    (ok : ω ∉ fail s f g D E) :
    (ω ∈ forward s D E → before s f g ω) ∧
    (ω ∉ forward s D E → before s g f ω) ∧
    ω ∈ forward s D E ∪ forward s E D := by
  have h₁ : f.ok s ω := by_contra fun hn => ok (.inl (.inl hn))
  have h₂ : g.ok s ω := by_contra fun hn => ok (.inl (.inr hn))
  have fm : f.get ω ⊆ D := (f.bound ω).trans hf
  have gm : g.get ω ⊆ E := (g.bound ω).trans hg
  refine ⟨fun h => ⟨h₁.2,h₂.2,h₁.1,fun b hb a ha e =>
    ok (.inr ⟨h,b,gm hb,a,fm ha,e⟩)⟩,fun h => ⟨h₂.2,h₁.2,h₂.1,fun a ha b hb e =>
      h ⟨a,fm ha,b,gm hb,e⟩⟩,?_⟩
  obtain ⟨a,ha⟩ := h₁.1
  obtain ⟨b,hb,e⟩ := h₂.2.covers _ (h₁.2.live _ ha)
  exact e.imp (fun p => ⟨a,fm ha,b,gm hb,p⟩) (fun p => ⟨b,gm hb,a,fm ha,p⟩)

theorem fail_le :
    (law s).real (fail s f g D E) ≤
      (law s).real {ω | ¬ f.ok s ω} + (law s).real {ω | ¬ g.ok s ω} +
        (law s).real (forward s D E ∩ forward s E D) :=
  (measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)

theorem mistake_le (hf : f.D ⊆ D) (hg : g.D ⊆ E) :
    (law s).real {ω | mistake s f g ω} ≤ (law s).real (fail s f g D E) := by
  refine measureReal_mono ?_
  intro ω he
  by_contra hn
  obtain ⟨a,b,_⟩ := consistent hf hg hn
  exact he ((Classical.em _).imp a b)

theorem both_cross (ho : Outside s) (hf : f.D ⊆ D) (hg : g.D ⊆ E)
    (hd : ∀ e ∈ f.J ∪ g.J, e ∉ J) :
    cross s J (forward s D E) (forward s D E)ᶜ ≤ 5 * (law s).real (fail s f g D E) ∧
    cross s J (forward s D E)ᶜ (forward s D E) ≤ 5 * (law s).real (fail s f g D E) := by
  let R := Function.uncurry (replace J)
  let T := fail s f g D E
  let b := (law s).real T
  have mf : MeasurePreserving Prod.fst (pairLaw s) (law s) := measurePreserving_fst
  have hT : MeasurableSet T := measurable_fail _ _ _ _ _
  have bad : (pairLaw s).real (Prod.fst ⁻¹' T ∪ R ⁻¹' T) ≤ b + b := by
    apply (measureReal_union_le _ _).trans
    rw [mf.measureReal_preimage hT.nullMeasurableSet,
      (measure_replace s J).measureReal_preimage hT.nullMeasurableSet]
  have err := mistake_le (s := s) hf hg
  have plus := ho.extend f g hd
  have minus := ho.extend g f (J := J) (by rwa [Finset.union_comm])
  have eq : {ω | mistake s g f ω} = {ω | mistake s f g ω} := by
    ext ω
    simp only [mem_ofPred_eq,mistake,or_comm]
  rw [eq] at minus
  have cost : 3 * (law s).real {ω | mistake s f g ω} + (b+b) ≤ 5*b := by
    change _ ≤ b at err
    linarith
  constructor
  · refine le_trans (real_split ?_) ((add_le_add plus bad).trans cost)
    refine ae_of_all _ ?_
    rintro z ⟨h₁,h₂⟩
    by_cases hz : z ∈ Prod.fst ⁻¹' T ∪ R ⁻¹' T
    · exact .inr hz
    exact .inl ⟨(consistent hf hg (not_or.mp hz).1).1 h₁,
      (consistent hf hg (not_or.mp hz).2).2.1 h₂⟩
  refine le_trans (real_split ?_) ((add_le_add minus bad).trans cost)
  refine ae_of_all _ ?_
  rintro z ⟨h₁,h₂⟩
  by_cases hz : z ∈ Prod.fst ⁻¹' T ∪ R ⁻¹' T
  · exact .inr hz
  exact .inl ⟨(consistent hf hg (not_or.mp hz).1).2.1 h₁,
    (consistent hf hg (not_or.mp hz).2).1 h₂⟩

theorem independent_split (s : ℝ) (J : Set Edge) (X : Set Sample) (hx : MeasurableSet X) :
    (law s).real X * (1 - (law s).real X) ≤ cross s J X Xᶜ + cross s Jᶜ Xᶜ X := by
  let R := Function.uncurry (replace J)
  have eq (z : Sample × Sample) : replace Jᶜ z.2 z.1 = R z := by
    funext i e
    by_cases he : e ∈ J <;> simp [R,Function.uncurry,replace,he]
  have hm : MeasurableSet {z : Sample × Sample | z.1 ∈ Xᶜ ∧ replace Jᶜ z.1 z.2 ∈ X} :=
    (hx.compl.preimage measurable_fst).inter (hx.preimage (measure_replace s Jᶜ).measurable)
  rw [← probReal_compl_eq_one_sub hx,← measureReal_prod_prod,cross,cross,
    ← Measure.measurePreserving_swap.measureReal_preimage hm.nullMeasurableSet]
  apply real_split
  refine ae_of_all _ ?_
  rintro z ⟨h₁,h₂⟩
  by_cases h : R z ∈ X
  · exact .inr ⟨h₂,(eq z).symm ▸ h⟩
  exact .inl ⟨h₁,h⟩

theorem balanced (s : ℝ) (hs : 0 < s) (hf : f.D ⊆ D) (hg : g.D ⊆ E)
    (err : (law s).real (fail s f g D E) ≤ 1/100) :
    1/5 ≤ (law s).real (forward s D E) * (1 - (law s).real (forward s D E)) := by
  let X := forward s D E
  let Y := forward s E D
  have m : (law s).real (X ∩ Y) ≤ 1/100 :=
    (measureReal_mono (fun _ h => Or.inr h)).trans err
  have p : 1 ≤ (law s).real (X ∪ Y) + (law s).real (fail s f g D E) := by
    rw [← probReal_univ (μ := law s)]
    exact real_split (ae_of_all _ fun _ _ => or_iff_not_imp_right.mpr fun hn =>
      (consistent hf hg hn).2.2)
  have e : (law s).real X = (law s).real Y := symmetry _ hs _ _
  have d : (law s).real (X ∪ Y) + (law s).real (X ∩ Y) =
      (law s).real X + (law s).real Y :=
    measureReal_union_add_inter (measurable_forward s E D)
  have l : 2/5 ≤ (law s).real X := by linarith only [p,e,err,measureReal_union_le X Y (μ := law s)]
  have r : (law s).real X ≤ 3/5 := by
    linarith only [m,d,e,measureReal_le_one (μ := law s) (s := X ∪ Y)]
  change 1/5 ≤ (law s).real X * (1 - (law s).real X)
  linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)]

theorem incompatible (hs : 0 < s) (ho : Outside s)
    (hf : f.D ⊆ D) (hg : g.D ⊆ E)
    (err : (law s).real (fail s f g D E) ≤ 1/100)
    {u w : Selector} (hu : u.D ⊆ D) (hw : w.D ⊆ E)
    (err' : (law s).real (fail s u w D E) ≤ 1/100)
    (hd : Disjoint (f.J ∪ g.J) (u.J ∪ w.J)) : False := by
  let J := (↑(u.J ∪ w.J) : Set Edge)
  have t := independent_split s J _ (measurable_forward s D E)
  have a := (both_cross ho hf hg (J := J)
    (fun _ he => Finset.disjoint_left.mp hd he)).1
  have b := (both_cross ho hu hw (J := Jᶜ) (fun _ he e => e he)).2
  linarith only [balanced _ hs hf hg err,err,err',t,a,b]

theorem escapes : Escapes (fun n => ((n:ℤ),0)) := by
  intro x
  filter_upwards [eventually_gt_atTop x.1.natAbs] with n hn
  intro e
  rw [← e] at hn
  simp at hn

theorem remote_disjoint {v : ℕ → Site} (h : Escapes v) (J K : Finset Edge) :
    ∀ᶠ n in atTop, Disjoint J (edgeMove (v n) K) := by
  filter_upwards [h.avoids ((J ×ˢ K).finite_toSet.image (fun p => p.1.1 - p.2.1))] with n hn
  refine Finset.disjoint_left.mpr ?_
  intro e he h'
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h'
  apply hn
  exact ⟨(edgeShift (v n) a,a),Finset.mem_product.mpr ⟨he,ha⟩,add_sub_cancel_left _ _⟩

theorem remote_pairs {v : ℕ → Site} (h : Escapes v) {J K : Finset Edge}
    (hd : Disjoint J K) :
    ∀ᶠ n in atTop, Disjoint (J ∪ edgeMove (v n) J) (K ∪ edgeMove (v n) K) := by
  filter_upwards [remote_disjoint h J K, remote_disjoint h K J] with n ha hb
  rw [Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_union_right]
  refine ⟨⟨hd,ha⟩,hb.symm,Finset.disjoint_left.mpr ?_⟩
  intro e he h'
  obtain ⟨a,hm,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨b,hb,e⟩ := Finset.mem_image.mp h'
  exact Finset.disjoint_left.mp hd hm ((edgeShift (v n)).injective e ▸ hb)

theorem rare_overlap (hs : 0 < s) {v : ℕ → Site} (h : Escapes v) (D : Finset Site) :
    Tendsto (fun n => (law s).real
      (forward s D (moveSet (v n) D) ∩ forward s (moveSet (v n) D) D)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto _ _ _ from separation hs h D D) (fun _ => measureReal_nonneg) ?_
  intro n
  refine measureReal_mono ?_
  rintro ω ⟨⟨i,hi,x,hx,p⟩,⟨y,hy,j,hj,q⟩⟩
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
  exact ⟨i,hi,j,hj,u,hu,w,hw,p,q⟩


theorem Outside.denies (ho : Outside s) (hs : 0 < s)
    (hall : ∀ᵐ ω ∂law s, ∃ A, Represents s A ω) : False := by
  obtain ⟨f,hf⟩ := select_local s hall (ε := 1/500) (by norm_num)
  obtain ⟨u,hJ⟩ := separate_edges f.J f.J
  let g := f.atSite u
  let D := f.D ∪ g.D
  let v : ℕ → Site := fun n : ℕ => ((n:ℤ),0)
  have hm := (tendsto_order.mp (rare_overlap hs escapes D)).2 (1/500) (by norm_num)
  obtain ⟨n,hn,hd⟩ := (hm.and (remote_pairs escapes hJ)).exists
  let E := moveSet (v n) D
  have fe : (law s).real {ω | ¬ f.ok s ω} ≤ 1/500 := hf.le
  have ge : (law s).real {ω | ¬ g.ok s ω} ≤ 1/500 := (f.error s hs u).trans fe
  have err (r : Selector) (e : (law s).real {ω | ¬ r.ok s ω} ≤ 1/500) :
      (law s).real (fail s r (r.atSite (v n)) D E) ≤ 1/100 := by
    refine fail_le.trans ?_
    change (law s).real (forward s D E ∩ forward s E D) < 1/500 at hn
    linarith only [e,r.error s hs (v n),hn]
  exact incompatible hs ho (show f.D ⊆ D from Finset.subset_union_left)
    (Finset.image_mono (· + v n) Finset.subset_union_left)
    (err f fe) (show g.D ⊆ D from Finset.subset_union_right)
    (Finset.image_mono (· + v n) Finset.subset_union_right) (err g ge) hd


theorem shift_cancel (v : Site) (ω : Sample) : shift (-v) (shift v ω) = ω := by
  funext i e
  rcases e with ⟨a,b⟩
  simp [shift,pull,edgeShift]

theorem Outside.zero (ho : Outside s) (hs : 0 < s) :
    law s {ω | ∃ A, Represents s A ω} = 0 := by
  by_contra he
  have me : MeasurableSet {ω | ∃ A, Represents s A ω} :=
    (Measurable.exists (measurable_represents s)).setOf
  have hp := lt_of_le_of_ne (measureReal_nonneg (μ := law s) (s := {ω | ∃ A, Represents s A ω}))
    (Ne.symm (mt (measureReal_eq_zero_iff (measure_ne_top _ _)).mp he))
  apply ho.denies hs
  apply ergodic_event _ me hp
  intro v
  filter_upwards [ae_regular s hs,
    (measure_shift s v).quasiMeasurePreserving.ae (ae_regular s hs)] with ω h h'
  constructor
  · rintro ⟨A,ha,hr⟩
    exact ⟨moveSet v A,ha.image _,translated_reps s h' hr⟩
  rintro ⟨A,ha,hr⟩
  refine ⟨moveSet (-v) A,ha.image _,?_⟩
  exact translated_reps (v := -v) s (by rwa [shift_cancel]) (by rwa [shift_cancel])

end Direction
end Toth
