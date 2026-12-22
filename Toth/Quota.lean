module

public import Toth.Reprice

/-! Assign up to n distinct auxiliary choices to each input record and at most N to each output. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Records
namespace Given

open Marks Function

namespace Selection

open ENNReal

namespace Quota

variable {D U : Type*} {p : D → ℝ≥0∞} {C : ℝ≥0∞} {n N : ℕ}

structure Menu (D U : Type*) (n N : ℕ) where
  link : D → U → D → Prop
  entry : D → Finset U
  exit : D → Finset U
  num : ∀ j, (exit j).card ≤ N
  uniq : ∀ {i u j k}, link i u j → link i u k → j = k
  back : ∀ {i u j k}, link i u j → link k u j → i = k

namespace Menu

variable {V : Menu D U n N} {i j : D} {a : U}

def choices (V : Menu D U n N) (i : D) :=
  (V.entry i).filter fun a => ∃ j, V.link i a j ∧ a ∈ V.exit j

def Ready (V : Menu D U n N) (i : D) := n ≤ (V.choices i).card

theorem pick_exists (V : Menu D U n N) (i : D) :
    ∃ F ⊆ V.choices i, F.card = min n (V.choices i).card :=
  Finset.exists_subset_card_eq (min_le_right ..)

def pick (V : Menu D U n N) (i : D) := (V.pick_exists i).choose

theorem picked (V : Menu D U n N) (i : D) :
    V.pick i ⊆ V.choices i ∧ (V.pick i).card = min n (V.choices i).card :=
  (V.pick_exists i).choose_spec

def due (V : Menu D U n N) (p : D → ℝ≥0∞) (C : ℝ≥0∞) (j : D) (a : U) (i : D) :=
  if a ∈ V.pick i ∧ V.link i a j then min (p i) (C * p j) / n else 0

def tab (V : Menu D U n N) (p : D → ℝ≥0∞) (C : ℝ≥0∞) (i j : D) :=
  ∑' a, V.due p C j a i

theorem due_nonzero (h : V.due p C j a i ≠ 0) :
    a ∈ V.pick i ∧ V.link i a j := by
  by_contra e
  exact h (ite_eq_right e)

theorem due_exit (h : V.due p C j a i ≠ 0) : a ∈ V.exit j := by
  obtain ⟨e,t⟩ := due_nonzero h
  obtain ⟨k,u,v⟩ := (Finset.mem_filter.mp ((V.picked i).1 e)).2
  exact (V.uniq u t) ▸ v

theorem singleton (h : a ∈ V.pick i) (k : V.link i a j) :
    (∑' l, V.due p C l a i) = min (p i) (C * p j) / n := by
  rw [tsum_eq_single j,due,ite_eq_left ⟨h,k⟩]
  intro u m
  exact ite_eq_right fun e => m (V.uniq e.2 k)

theorem all (V : Menu D U n N) (p : D → ℝ≥0∞) (C : ℝ≥0∞) (i : D) :
    (∑' j, V.tab p C i j) = ∑ a ∈ V.pick i, ∑' j, V.due p C j a i := by
  unfold tab
  rw [tsum_comm]
  exact tsum_eq_sum fun a h => tsum_eq_zero_iff.mpr fun _ => ite_eq_right fun e => h e.1

theorem cap (V : Menu D U n N) (p : D → ℝ≥0∞) (C : ℝ≥0∞) (i : D) (hn : 0 < n) :
    (∑' j, V.tab p C i j) ≤ p i := by
  rw [V.all]
  apply le_trans (b := ∑ _a ∈ V.pick i, p i / n)
  · refine Finset.sum_le_sum fun a ha => ?_
    obtain ⟨j,k,_⟩ := (Finset.mem_filter.mp ((V.picked i).1 ha)).2
    rw [singleton ha k]
    exact ENNReal.div_le_div_right (min_le_left ..) _
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_left (Nat.cast_le.mpr ((V.picked i).2.le.trans (min_le_left ..))) _).trans
  rw [mul_comm]
  exact (ENNReal.div_mul_cancel (by positivity) (by finiteness)).le

theorem filled (h : V.Ready i) (hn : 0 < n)
    (cost : ∀ a ∈ V.entry i, ∀ j, V.link i a j → a ∈ V.exit j → p i ≤ C*p j) :
    (∑' j, V.tab p C i j) = p i := by
  rw [V.all]
  have q (a) (ha : a ∈ V.pick i) : ∑' j, V.due p C j a i = p i / n := by
    obtain ⟨m,j,k,u⟩ := Finset.mem_filter.mp ((V.picked i).1 ha)
    rw [singleton ha k,min_eq_left (cost a m j k u)]
  rw [Finset.sum_congr rfl q,Finset.sum_const,nsmul_eq_mul,(V.picked i).2,min_eq_left h,mul_comm]
  exact ENNReal.div_mul_cancel (by positivity) (by finiteness)

theorem priced (V : Menu D U n N) (p : D → ℝ≥0∞) (C : ℝ≥0∞) (hn : 0 < n) :
    Table p (V.tab p C) (N * (C / n)) := by
  apply of_recoverable (fun _ => ()) V.exit (V.due p C) p _ (fun i => V.cap p C i hn) V.num
  · exact fun _ _ _ h => ⟨due_exit h,rfl⟩
  · intro i j a k
    rw [due,ite_eq_left (due_nonzero k),div_eq_mul_inv,div_eq_mul_inv,mul_right_comm C]
    exact mul_le_mul_left (min_le_right ..) _
  exact fun _ _ _ _ _ a b => V.back (due_nonzero a).2 (due_nonzero b).2

theorem acts (h : V.tab p C i j ≠ 0) : ∃ a, V.link i a j := by
  by_contra m
  exact h (tsum_eq_zero_iff.mpr fun _ => ite_eq_right fun k => m ⟨_,k.2⟩)

end Menu


variable [MeasurableSpace D] [MeasurableSingletonClass D] {m : Sample → D}
  {s B δ : ℝ} {J A : Finset Edge} {V : Menu D U n N}

def pure (m : Sample → D) : Draw D := fun ω i => if m ω = i then 1 else 0

theorem pureChart (a : J ⊆ A) (l : OnEdges A m) (h : Measurable m) :
    Chart (pure m) A J := by
  refine ⟨a,fun ω ζ e => ?_,fun i => Measurable.ite
    (h (measurableSet_singleton i)) measurable_const measurable_const,?_⟩
  · unfold pure
    rw [l _ _ e]
  intro ω
  simp [pure,eq_comm]

theorem prior_pure (h : Measurable m) (s : ℝ) (J : Finset Edge) (ω : Sample) :
    prior s (pure m) J ω = chance s m J ω := by
  funext i
  let T := read m J ω ⁻¹' {i}
  have e : MeasurableSet T := (measurableSet_singleton _).preimage (given_meas h _ _)
  exact lintegral_indicator_one e

def Menu.bids (V : Menu D U n N) (s : ℝ) (m : Sample → D) (J : Finset Edge)
    (C : ℝ≥0∞) : Mass D :=
  fun ω => V.tab (chance s m J ω) C

omit [MeasurableSpace D] [MeasurableSingletonClass D] in
theorem Menu.localize (l : OnEdges A m) (V : Menu D U n N) (s : ℝ) (J : Finset Edge) (C : ℝ≥0∞) :
    OnEdges (A \ J) (V.bids s m J C) :=
  fun _ _ h => congrArg (fun p => V.tab p C) (chance_local s l _ _ h)

theorem Menu.knows [Countable U] (h : Measurable m) (V : Menu D U n N)
    (s : ℝ) (J : Finset Edge) (C : ℝ≥0∞) (i j) : Measurable fun ω => V.bids s m J C ω i j := by
  unfold bids tab
  refine Measurable.tsum fun a => ?_
  by_cases w : a ∈ V.pick i ∧ V.link i a j
  · simp only [due,w.left,w.right,and_self,ite_true]
    exact ((chance_meas s h J i).min (measurable_const.mul (chance_meas s h J j))).div_const _
  simp only [due,ite_eq_right w]
  exact measurable_const

theorem Menu.balance [Countable U] (V : Menu D U n N) (s : ℝ)
    (hn : 0 < n) (a : J ⊆ A) (l : OnEdges A m) (h : Measurable m)
    (b : N * (C / (n:ℝ≥0∞)) ≤ ENNReal.ofReal B) :
    Balance s (pure m) A J (V.bids s m J C) B := by
  refine ⟨⟨pureChart a l h,V.localize l s J C,V.knows h s J C⟩,fun ω => ?_⟩
  rw [prior_pure h]
  have t := V.priced (chance s m J ω) C hn
  exact ⟨t.input,fun j => (t.output j).trans (mul_le_mul_left b _)⟩

omit [MeasurableSpace D] [MeasurableSingletonClass D] in
theorem pure_iff {ω : Sample} {i : D} : pure m ω i ≠ 0 ↔ m ω = i := by simp [pure]

def Menu.Full (V : Menu D U n N) (s : ℝ) (m : Sample → D) (J : Finset Edge)
    (C : ℝ≥0∞) (ω : Sample) :=
  (∑' j, V.bids s m J C ω (m ω) j) = chance s m J ω (m ω)

theorem Menu.total [Countable D] (h : Measurable m) (l : OnEdges A m)
    {E : Set Sample} (e : MeasurableSet E)
    (b : law s E ≤ ENNReal.ofReal δ)
    (u : ∀ᵐ ω ∂law s, ω ∉ E → V.Full s m J C ω) :
    1 ≤ (∫⁻ ω, ∑' i, ∑' j, V.bids s m J C ω i j ∂law s) + ENNReal.ofReal δ := by
  have p := measure_replace s J
  have a : 1 ≤ law s Eᶜ + ENNReal.ofReal δ := by
    apply le_trans _ (add_le_add (le_refl (law s Eᶜ)) b)
    rw [add_comm,measure_add_measure_compl e,measure_univ]
  refine a.trans (add_le_add ?_ le_rfl)
  rw [← p.measure_preimage e.compl.nullMeasurableSet,pairLaw,
    Measure.prod_apply (e.compl.preimage p.measurable)]
  apply lintegral_mono_ae
  filter_upwards [Measure.ae_ae_of_ae_prod (p.quasiMeasurePreserving.ae u)] with ω hω
  let G (i : D) := (∑' j, V.bids s m J C ω i j) = chance s m J ω i
  let F := ((uncurry (replace J)) ⁻¹' Eᶜ)
  let Y := Prod.mk ω ⁻¹' F
  have my : MeasurableSet Y := (e.compl.preimage p.measurable).preimage measurable_prodMk_left
  rw [← lintegral_indicator_one my]
  let Z (i) : ℝ≥0∞ := if G i then 1 else 0
  apply le_trans (b := ∫⁻ ζ, Z (read m J ω ζ) ∂law s)
  · apply lintegral_mono_ae
    filter_upwards [hω] with ζ hζ
    by_cases k : ζ ∈ Y
    · have t : V.Full s m J C (replace J ω ζ) := hζ k
      unfold Full at t
      rw [body (V.localize l s J C),body (chance_local s l)] at t
      unfold Z
      rw [indicator_of_mem k,ite_eq_left (show G (read m J ω ζ) from t)]
      exact le_rfl
    rw [indicator_of_notMem k]
    exact bot_le
  rw [Records.rows (law s) (given_meas h J ω)]
  refine tsum_le_tsum fun i => ?_
  unfold Z
  split
  · rename_i v
    rw [one_mul];exact Eq.le (Eq.symm v)
  simp


end Quota
end Selection
end Given
end Records
end Toth
