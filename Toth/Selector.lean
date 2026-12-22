module

public import Toth.Resampling

/-! Local selection of one representative of each infinite orbit with arbitrarily small error. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


def Fibers {Ω I : Type*} [MeasurableSpace Ω] (f : Ω → I) :=
  ∀ i, MeasurableSet {ω | f ω = i}

theorem Fibers.pred {Ω I : Type*} [MeasurableSpace Ω] {f : Ω → I} [Countable I]
    (hf : Fibers f) {p : I → Ω → Prop} (h : ∀ i, Measurable (p i)) :
    Measurable fun ω => p (f ω) ω := by
  apply measurableSet_setOfPred.mp
  have eq : {ω | p (f ω) ω} = ⋃ i, {ω | f ω = i} ∩ {ω | p i ω} := by
    ext ω
    simp
  rw [eq]
  exact MeasurableSet.iUnion fun i => (hf i).inter (h i).setOf

theorem Fibers.pre {Ω I Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {f : Ω → I} (hf : Fibers f) {g : Γ → Ω} (hg : Measurable g) : Fibers (f ∘ g) :=
  fun i => (hf i).preimage hg

theorem Fibers.post {Ω I J : Type*} [Countable I] [MeasurableSpace Ω]
    {f : Ω → I} (hf : Fibers f) (g : I → J) : Fibers (g ∘ f) :=
  fun y => (hf.pred (p := fun i _ => g i = y) (fun _ => measurable_const)).setOf

structure Selector where
  get : Sample → Finset Site
  J : Finset Edge
  D : Finset Site
  localInfo : OnEdges J get
  bound : ∀ ω, get ω ⊆ D
  measurable : Fibers get

def Selector.blank : Selector where
  get _ := ∅
  J := ∅
  D := ∅
  localInfo _ _ _ := rfl
  bound _ := Finset.empty_subset _
  measurable _ := measurable_const.setOf

def Selector.branch (f : Selector) (E : Set Sample) (hm : MeasurableSet E)
    (J : Finset Edge) (hJ : OnEdges J (· ∈ E)) (A : Finset Site) : Selector where
  get ω := if ω ∈ E then A else f.get ω
  J := J ∪ f.J
  D := A ∪ f.D
  localInfo ω ζ h := by
    have e : (ω ∈ E) = (ζ ∈ E) := hJ _ _ fun i e he => h i e (Finset.mem_union_left _ he)
    have g := f.localInfo ω ζ fun i e he => h i e (Finset.mem_union_right _ he)
    simp only [e,g]
  bound ω := by
    split
    · exact Finset.subset_union_left
    exact (f.bound _).trans Finset.subset_union_right
  measurable y := by
    have eq : {ω | (if ω ∈ E then A else f.get ω) = y} =
        (E ∩ {ω | A = y}) ∪ (Eᶜ ∩ {ω | f.get ω = y}) := by
      ext ω
      by_cases h : ω ∈ E <;> simp [h]
    rw [eq]
    exact (hm.inter measurable_const.setOf).union (hm.compl.inter (f.measurable y))

variable {s : ℝ}

def Represents (s : ℝ) (A : Finset Site) (ω : Sample) :=
  A.Nonempty ∧ Reps (plane s ω) A

theorem measurable_represents (s : ℝ) (A : Finset Site) :
    Measurable (Represents s A) :=
  measurable_const.and (measurable_reps (measurable_plane s) _)

def Selector.ok (f : Selector) (s : ℝ) (ω : Sample) := Represents s (f.get ω) ω

theorem Selector.measurable_ok (f : Selector) (s : ℝ) : Measurable (f.ok s) :=
  f.measurable.pred (measurable_represents s)

def has_rep (s : ℝ) (L : Finset (Finset Site)) (ω : Sample) :=
  ∃ A ∈ L, Represents s A ω

theorem select_finite (s : ℝ) (L : Finset (Finset Site)) {ε : ℝ} (he : 0 < ε) :
    ∃ f : Selector, (law s).real {ω | has_rep s L ω ∧ ¬ f.ok s ω} < ε := by
  induction L using Finset.induction_on generalizing ε with
  | empty => exact ⟨.blank,by simp [has_rep,he]⟩
  | @insert A L _ ih =>
    obtain ⟨f,hf⟩ := ih (half_pos he)
    obtain ⟨E,⟨hm,J,hJ⟩,hg⟩ := cylinder_approx s (measurable_represents s A).setOf (half_pos he)
    refine ⟨f.branch E hm J hJ A,?_⟩
    refine lt_of_le_of_lt ?_ ((add_lt_add hf hg).trans_eq (add_halves _))
    apply real_split
    refine ae_of_all _ ?_
    rintro ω ⟨⟨B,hB,hb⟩,hn⟩
    by_cases hw : ω ∈ E
    · exact .inr (mem_symmDiff.mpr (.inl ⟨hw,by simpa [Selector.ok,Selector.branch,hw] using hn⟩))
    rcases Finset.mem_insert.mp hB with e|e
    · subst B
      exact .inr (mem_symmDiff.mpr (.inr ⟨hb,hw⟩))
    exact .inl ⟨⟨B,e,hb⟩,by simpa [Selector.ok,Selector.branch,hw] using hn⟩

theorem select_local (s : ℝ) (h : ∀ᵐ ω ∂law s, ∃ A, Represents s A ω)
    {ε : ℝ} (he : 0 < ε) :
    ∃ f : Selector, (law s).real {ω | ¬ f.ok s ω} < ε := by
  obtain ⟨u,hu⟩ := exists_surjective_nat (Finset Site)
  let L := fun n => (Finset.range n).image u
  have t : Tendsto (fun n => (law s).real {ω | ¬ has_rep s (L n) ω}) atTop
      (𝓝 ((law s).real ∅)) := by
    refine tendsto_prob_of_stable (fun n => (Measurable.not (Measurable.exists
      fun A => measurable_const.and (measurable_represents s A))).setOf) MeasurableSet.empty ?_
    filter_upwards [h] with ω hω
    obtain ⟨A,ha⟩ := hω
    obtain ⟨j,rfl⟩ := hu A
    filter_upwards [eventually_gt_atTop j] with n hn
    exact iff_of_false (fun e => e ⟨_,Finset.mem_image_of_mem _
      (Finset.mem_range.mpr hn),ha⟩) (notMem_empty _)
  rw [measureReal_empty] at t
  obtain ⟨n,hn⟩ := ((tendsto_order.mp t).2 _ (half_pos he)).exists
  obtain ⟨f,hf⟩ := select_finite s (L n) (half_pos he)
  refine ⟨f,lt_of_le_of_lt (real_split ?_) ((add_lt_add hn hf).trans_eq (add_halves _))⟩
  exact ae_of_all _ fun ω hh => or_iff_not_imp_left.mpr fun h' => ⟨not_not.mp h',hh⟩

def Selector.atSite (f : Selector) (v : Site) : Selector where
  get ω := moveSet v (f.get (shift v ω))
  D := moveSet v f.D
  J := edgeMove v f.J
  localInfo ω ζ h := congrArg _ (f.localInfo (shift v ω) (shift v ζ)
    (fun i _ he => h i _ (Finset.mem_image_of_mem _ he)))
  bound _ := Finset.image_mono (· + v) (f.bound _)
  measurable := (f.measurable.pre (measure_shift 1 v).measurable).post _

theorem Selector.error (f : Selector) (s : ℝ) (hs : 0 < s) (v : Site) :
    (law s).real {ω | ¬ (f.atSite v).ok s ω} ≤ (law s).real {ω | ¬ f.ok s ω} := by
  rw [← (measure_shift s v).measureReal_preimage (f.measurable_ok s).not.setOf.nullMeasurableSet]
  apply real_mono_ae
  filter_upwards [(measure_shift s v).quasiMeasurePreserving.ae (ae_regular s hs)] with ω h
  exact fun hn he => hn ⟨he.1.image (· + v),translated_reps s h he.2⟩

end Toth
