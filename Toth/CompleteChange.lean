module

public import Toth.Realization

/-! A coupling localized in space yields a mean-zero bias orthogonal to its distant translates. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

variable {s t B : ℝ} {r : ℕ} {μ : Measure Pair} {g : World → ℝ}
  {q : World → ℝ≥0∞}

def bias (q : World → ℝ≥0∞) (w : World) := (q w).toReal - 1

theorem identity_map {A X : Type*} [MeasurableSpace A] [MeasurableSpace X] {ρ : Measure A}
    {ν : Measure X} {T : A → X} (h : MeasurePreserving T ρ ν)
    {f : X → ℝ} (i : Integrable f ν) :
    ∫ z, f (T z) ∂ρ = ∫ w, f w ∂ν := by
  conv_rhs =>
    rw [← h.map_eq, integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact i.1)]

theorem density_bias (m : Measurable q) (b : 1 ≤ B)
    (hq : ∀ w, q w ≤ ENNReal.ofReal (B+1)) :
    Measurable (bias q) ∧ ∀ w, |bias q w| ≤ B := by
  exact ⟨m.ennreal_toReal.sub measurable_const,fun w =>
    abs_le.mpr ⟨by unfold bias; linarith [ENNReal.toReal_nonneg (a := q w)],
      sub_le_iff_le_add.mpr (ENNReal.toReal_le_of_le_ofReal (by linarith) (hq w))⟩⟩

theorem transfer_of_density (p : MeasurePreserving Prod.fst μ (joint s t))
    (v : μ.map Prod.snd = (joint s t).withDensity q)
    (m : Measurable q) (b : 1 ≤ B) (hq : ∀ w, q w ≤ ENNReal.ofReal (B+1)) :
    Transfer s t μ (bias q) := by
  have y : MeasurePreserving Prod.snd μ ((joint s t).withDensity q) := ⟨measurable_snd,v⟩
  have a : QuasiMeasurePreserving Prod.snd μ (joint s t) :=
    ⟨measurable_snd.aemeasurable,by rw [v];exact withDensity_absolutelyContinuous _ _⟩
  have h : ∀ᵐ w ∂joint s t, q w < ∞ :=
    ae_of_all _ fun w => lt_of_le_of_lt (hq w) ENNReal.ofReal_lt_top
  have l : MemLp (fun w => (q w).toReal) 2 (joint s t) :=
    MemLp.of_bound m.ennreal_toReal.aestronglyMeasurable (B+1) (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal (by linarith) (hq w))
  refine ⟨p,a,fun f i => ?_⟩
  have j := i.integrable (by norm_num)
  have k : Integrable (fun w => (q w).toReal * f w) (joint s t) := l.integrable_mul i
  have u : Integrable f ((joint s t).withDensity q) :=
    (integrable_withDensity_iff_integrable_smul' m h).mpr k
  have j' : Integrable (fun z : Pair => f z.1) μ := p.integrable_comp_of_integrable j
  have u' : Integrable (fun z : Pair => f z.2) μ := y.integrable_comp_of_integrable u
  refine ⟨u'.sub j',?_⟩
  rw [integral_sub u' j',identity_map p j,identity_map y u,
    integral_withDensity_eq_integral_toReal_smul m h]
  simp only [smul_eq_mul]
  rw [← integral_sub k j]
  exact integral_congr_ae (ae_of_all _ fun w => by unfold bias;ring)

theorem Transfer.local_of (a : Transfer s t μ g) (b : 0 ≤ B) (m : Measurable g)
    (k : ∀ w, |g w| ≤ B)
    (fixed : ∀ v ∉ square r, ∀ᵐ z ∂μ, g (translate v z.2) = g (translate v z.1)) :
    Local s t g r B := by
  have u : MemLp g 2 (joint s t) := MemLp.of_bound m.aestronglyMeasurable B
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact k w)
  refine ⟨b,u,?_,?_,?_⟩
  · simpa using (a.density _ (memLp_const (1:ℝ))).2.symm
  · have q := integral_mono u.integrable_sq (integrable_const (B^2)) (fun w =>
      sq_le_sq' (abs_le.mp (k w)).1 (abs_le.mp (k w)).2)
    simpa using q
  intro v hv
  have i : MemLp (near g v) 2 (joint s t) :=
    u.comp_measurePreserving (measure_translate s t v)
  rw [show (fun w => g w * g (translate v w)) = (fun w => near g v w * g w)
    from funext fun w => mul_comm _ _,← (a.density _ i).2]
  exact integral_eq_zero_of_ae (by
    filter_upwards [fixed v hv] with z h
    exact sub_eq_zero.mpr h)

variable {x y : Site}

theorem matches_meas (s : ℝ) (x y : Site) :
    MeasurableSet {z : Pair | Matches s x y z.1 z.2} := by
  let E (z : Pair) (a : Site) :=
    point (switched (plane s z.1.1) x y) z.1.2 a true
  have m (a : Site) : Measurable (fun z => E z a) :=
    point_meas (Ω := Pair) (α := fun z => z.1.2) (f := fun z => switched (plane s z.1.1) x y)
      (fun b => (measurable_plane s (Equiv.swap x y b)).comp (measurable_fst.comp measurable_fst))
      (measurable_snd.comp measurable_fst) a true
  have u : Measurable (fun z : Pair => z.1.2) := measurable_snd.comp measurable_fst
  have k : Measurable (fun z : Pair => z.1.2 x = false ∧ z.1.2 y = false ∧
      ∀ a, forward s true a z.2 = E z a) :=
    (u.eval.eq_const false).and ((u.eval.eq_const false).and (Measurable.forall fun a =>
      measurableSet_setOfPred.mp (measurableSet_eq_fun
        ((measurable_forward s true a).comp measurable_snd) (m a))))
  convert k.setOf using 1
  ext z
  exact ⟨fun h => ⟨h.free_x,h.free_y,h.effect⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem same_world_meas : MeasurableSet {z : Pair | z.1 = z.2} := by
  have e (z : Pair) : z.1 = z.2 ↔
      (∀ n i, z.1.1 n i = z.2.1 n i) ∧ (∀ x, z.1.2 x = z.2.2 x) :=
    ⟨fun h => by simp [h],fun h => Prod.ext (funext fun n => funext (h.1 n)) (funext h.2)⟩
  simp_rw [e]
  apply Measurable.setOf
  apply Measurable.and
  · apply Measurable.forall
    intro n
    apply Measurable.forall
    intro i
    simp only [Prod.ext_iff,funext_iff]
    exact (measurableSet_setOfPred.mp (measurableSet_eq_fun
      (by fun_prop) (by fun_prop))).and (Measurable.forall fun _ =>
      measurableSet_setOfPred.mp (measurableSet_eq_fun (by fun_prop) (by fun_prop)))
  exact Measurable.forall fun _ => measurableSet_setOfPred.mp
    (measurableSet_eq_fun (by fun_prop) (by fun_prop))

def diagonal (w : World) : Pair := (w,w)

theorem measurable_diagonal : Measurable diagonal := measurable_id.prodMk measurable_id

def completed (s t : ℝ) (ρ : Measure Pair) (l : World → ℝ≥0∞) :=
  ρ + ((joint s t).withDensity (1-l)).map diagonal

theorem completed_fst {ρ : Measure Pair} {l : World → ℝ≥0∞}
    (a : ρ.map Prod.fst = (joint s t).withDensity l)
    (ml : Measurable l) (hl : ∀ w, l w ≤ 1) :
    MeasurePreserving Prod.fst (completed s t ρ l) (joint s t) := by
  refine ⟨measurable_fst,?_⟩
  have id : Prod.fst ∘ diagonal = _root_.id := rfl
  rw [completed,Measure.map_add _ _ measurable_fst,a,Measure.map_map measurable_fst
    measurable_diagonal,id,Measure.map_id,← withDensity_add_left ml]
  rw [show l + (1-l) = 1 from funext fun w => add_tsub_cancel_of_le (hl w),withDensity_one]

theorem completed_snd {ρ : Measure Pair} {l u : World → ℝ≥0∞}
    (a : ρ.map Prod.snd = (joint s t).withDensity u) (mu : Measurable u) :
    (completed s t ρ l).map Prod.snd = (joint s t).withDensity (u+(1-l)) := by
  have id : Prod.snd ∘ diagonal = _root_.id := rfl
  rw [completed,Measure.map_add _ _ measurable_snd,a,Measure.map_map measurable_snd
    measurable_diagonal,id,Measure.map_id,withDensity_add_left mu]

structure PartChange (s t : ℝ) (x y : Site) (ρ : Measure Pair)
    (l u : World → ℝ≥0∞) (r : ℕ) (B : ℝ) : Prop where
  mp_in : ρ.map Prod.fst = (joint s t).withDensity l
  mp_out : ρ.map Prod.snd = (joint s t).withDensity u
  ml : Measurable l
  mu : Measurable u
  hl : ∀ w, l w ≤ 1
  hb : 1 ≤ B
  hu : ∀ w, u w ≤ ENNReal.ofReal B
  valid : ∀ᵐ z ∂ρ, Matches s x y z.1 z.2
  fixed : ∀ v ∉ square r, ∀ᵐ z ∂ρ, l (translate v z.1) = l (translate v z.2) ∧
    u (translate v z.1) = u (translate v z.2)

namespace PartChange

variable {ρ : Measure Pair} {l u : World → ℝ≥0∞} (c : PartChange s t x y ρ l u r B)

include c

theorem operation :
    Operation s x y (completed s t ρ l) {z | ¬ Matches s x y z.1 z.2} := by
  refine ⟨(matches_meas s x y).compl,ae_add_measure_iff.mpr ⟨?_,?_⟩⟩
  · filter_upwards [c.valid] with z h
    exact ⟨fun he => (he h).elim,fun _ => h⟩
  have a : ∀ᵐ z ∂((joint s t).withDensity (1-l)).map diagonal, z.1 = z.2 :=
    (ae_map_iff measurable_diagonal.aemeasurable
      same_world_meas).mpr (ae_of_all _ fun _ => rfl)
  filter_upwards [a] with z h
  exact ⟨fun _ => h,fun he => by_contra he⟩

theorem realize {e : ℝ} (err : 1 ≤ ρ Set.univ + ENNReal.ofReal (e^2))
    (cost : (2*r+1 : ℝ)*B*Real.sqrt t⁻¹ ≤ e) :
    Realizes s t x y e := by
  let q := u+(1-l)
  let ν := completed s t ρ l
  have mq : Measurable q := c.mu.add (measurable_const.sub c.ml)
  have hq (w : World) : q w ≤ ENNReal.ofReal (B+1) := by
    rw [ENNReal.ofReal_add (zero_le_one.trans c.hb) zero_le_one,ENNReal.ofReal_one]
    exact add_le_add (c.hu w) (tsub_le_self)
  have p := completed_fst c.mp_in c.ml c.hl
  have a : Transfer s t ν (bias q) := transfer_of_density p (completed_snd c.mp_out c.mu) mq c.hb hq
  obtain ⟨m,k⟩ := density_bias mq c.hb hq
  have b : Local s t (bias q) r B := by
    refine a.local_of (zero_le_one.trans c.hb) m k ?_
    intro v hv
    refine ae_add_measure_iff.mpr ⟨?_,?_⟩
    · filter_upwards [c.fixed v hv] with z h
      simp only [bias,q,Pi.add_apply,Pi.sub_apply,Pi.one_apply,h.1,h.2]
    have h : ∀ᵐ z ∂((joint s t).withDensity (1-l)).map diagonal, z.1 = z.2 :=
      (ae_map_iff measurable_diagonal.aemeasurable
        same_world_meas).mpr (ae_of_all _ fun _ => rfl)
    exact h.mono fun _ he => by rw [he]
  refine ⟨ν,bias q,_,r,B,a,b,c.operation,?_,cost⟩
  let D := {z : Pair | ¬ Matches s x y z.1 z.2}
  have eρ : ρ D = 0 := c.valid
  have hμ : ν Set.univ = 1 := by
    have h := congrArg (fun m : Measure World => m Set.univ) p.map_eq
    simpa [Measure.map_apply p.measurable] using h
  have hD : ρ Set.univ + ν D ≤ 1 := by
    rw [← hμ]
    unfold ν completed
    simp only [add_apply,eρ,zero_add]
    exact add_le_add le_rfl (measure_mono (subset_univ _))
  have fin : ρ Set.univ ≠ ∞ :=
    ne_of_lt ((le_trans le_self_add hD).trans_lt ENNReal.one_lt_top)
  have low := (ENNReal.add_le_add_iff_left fin).mp (hD.trans err)
  exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) low

end PartChange
end Marks
end Toth
