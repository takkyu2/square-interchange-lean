module

public import Toth.MeshPlane
public import Toth.Direction

/-! Transfer the exterior orientation bound through the mesh and product measure. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Direction

open Function Slots Readers

variable {s : ℝ} {J : Finset Edge}

def chance (s : ℝ) (J : Finset Edge) (ω : Sample) (A : Set Sample) :=
  (law s).real {ζ | replace J ω ζ ∈ A}

theorem measurable_replace (s : ℝ) (J : Finset Edge) (ω : Sample) :
    Measurable (replace J ω) :=
  (measure_replace s J).measurable.comp (measurable_const.prodMk measurable_id)

theorem conditional_convergence {ω : Sample}
    {P : (n : ℕ) → Assign s J n → Site → Site}
    (h : ∀ᵐ ζ ∂law s, ∀ᶠ n in atTop, P n (input s J (bin n) ζ) = plane s (replace J ω ζ))
    (T : (Site → Site) → Prop)
    (ht : Measurable (fun ζ => T (plane s ζ))) :
    Tendsto (fun n => (joint (prior s J (bin n))).prob (fun b => T (P n b))) atTop
      (𝓝 (chance s J ω {ζ | T (plane s ζ)})) := by
  let E (n : ℕ) := {ζ | T (P n (input s J (bin n) ζ))}
  have me (n) : MeasurableSet (E n) :=
    (MeasurableSet.of_discrete (s := {b | T (P n b)})).preimage
      (measurable_input s J (measurable_bin n))
  have ff (n : ℕ) : (joint (prior s J (bin n))).prob (fun b => T (P n b)) =
      (law s).real (E n) := by
    rw [Law.prob,← input_integral s J (measurable_bin n),← integral_indicator_one (me n)]
    rfl
  simp_rw [ff]
  refine tendsto_prob_of_stable me (ht.setOf.preimage (measurable_replace s J ω)) ?_
  filter_upwards [h] with ζ hζ
  filter_upwards [hζ] with n hn
  exact iff_of_eq (congrArg T hn)

theorem conditional_permutation (s : ℝ) (hs : 0 < s) (J : Finset Edge) :
    ∀ᵐ ω ∂law s, ∀ A B : Finset Site,
      chance s J ω {ζ | OrderPair (plane s ζ) A B} *
      chance s J ω {ζ | OrderPair (plane s ζ) B A} ≤
      3 * chance s J ω {ζ | ¬ (OrderPair (plane s ζ) A B ∨ OrderPair (plane s ζ) B A)} := by
  filter_upwards [routed_approximation s hs J] with ω hω
  intro A B
  obtain ⟨P,d,h⟩ := hω
  let a (π : Site → Site) := OrderPair π A B
  let b (π : Site → Site) := OrderPair π B A
  have ma := measurable_orderPair (measurable_plane s) A B
  have mb := measurable_orderPair (measurable_plane s) B A
  have hp := conditional_convergence h a ma
  have hm := conditional_convergence h b mb
  have hz := conditional_convergence h (fun π => ¬ (a π ∨ b π)) (ma.or mb).not
  apply le_of_tendsto_of_tendsto (hp.mul hm) (hz.const_mul 3)
  apply Eventually.of_forall
  intro n
  obtain ⟨F,⟨r⟩⟩ := d n
  have hl := r.opposite (prior s J (bin n)) A B
  have h0 := (joint (prior s J (bin n))).prob_nonneg
    (fun x => ¬ (OrderPair (P n x) A B ∨ OrderPair (P n x) B A))
  unfold a b
  linarith only [hl,h0]

theorem conditional_before (s : ℝ) (hs : 0 < s) (f g : Selector) (J : Finset Edge)
    (hd : Disjoint (f.J ∪ g.J) J) :
    ∀ᵐ ω ∂law s,
      chance s J ω {ζ | before s f g ζ} * chance s J ω {ζ | before s g f ζ} ≤
      3 * chance s J ω {ζ | mistake s f g ζ} := by
  filter_upwards [conditional_permutation s hs J] with ω h
  have eq (ζ : Sample) (i : ℕ) (e : Edge) (he : e ∈ f.J ∪ g.J) :
      replace J ω ζ i e = ω i e := by
    simp [replace,Finset.disjoint_left.mp hd he]
  have a (ζ : Sample) : f.get (replace J ω ζ) = f.get ω :=
    f.localInfo _ _ fun i e he => eq _ i e (Finset.mem_union_left _ he)
  have b (ζ : Sample) : g.get (replace J ω ζ) = g.get ω :=
    g.localInfo _ _ fun i e he => eq _ i e (Finset.mem_union_right _ he)
  simp only [chance,mem_ofPred_eq,mistake,before,a,b]
  exact h (f.get ω) (g.get ω)

theorem blend (s : ℝ) (J : Set Edge) :
    MeasurePreserving (fun z : Sample × Sample × Sample => (replace J z.1 z.2.1,z.2.2))
      ((law s).prod (pairLaw s)) (pairLaw s) :=
  ((measure_replace s J).prod (MeasurePreserving.id _)).comp
    (measurePreserving_prodAssoc _ _ _).symm

theorem integrate_bound {A B C : Set Sample} (ha : MeasurableSet A)
    (hb : MeasurableSet B) (hc : MeasurableSet C)
    (h : ∀ᵐ ω ∂law s, chance s J ω A * chance s J ω B ≤ 3 * chance s J ω C) :
    cross s J A B ≤ 3 * (law s).real C := by
  let T := {z : Sample × Sample × Sample | replace J z.1 z.2.1 ∈ A ∧ replace J z.1 z.2.2 ∈ B}
  let E := {z : Sample × Sample | z.1 ∈ A ∧ replace J z.1 z.2 ∈ B}
  have me : MeasurableSet E := (ha.preimage measurable_fst).inter
    (hb.preimage (measure_replace s J).measurable)
  have eq : (fun z : Sample × Sample × Sample => (replace J z.1 z.2.1,z.2.2)) ⁻¹' E = T := by
    have ez (a b c : Sample) :
        replace J (replace J a b) c = replace J a c := by
      funext i e; by_cases h : e ∈ J <;> simp [replace,h]
    ext z
    simp only [mem_preimage,E,T,mem_ofPred_eq,ez]
  have mt : MeasurableSet T := eq ▸ me.preimage (blend s J).measurable
  have hle : ((law s).prod (pairLaw s)) T ≤ 3 * law s C := by
    rw [Measure.prod_apply mt,← (measure_replace s J).measure_preimage hc.nullMeasurableSet,
      Measure.prod_apply (hc.preimage (measure_replace s J).measurable),
      ← lintegral_const_mul' _ _ (by norm_num)]
    apply lintegral_mono_ae
    filter_upwards [h] with ω hω
    have eq : Prod.mk ω ⁻¹' T = {ζ | replace J ω ζ ∈ A} ×ˢ {ζ | replace J ω ζ ∈ B} := rfl
    rw [eq,Measure.prod_prod]
    have e := ENNReal.ofReal_le_ofReal hω
    unfold chance at e
    rw [ENNReal.ofReal_mul measureReal_nonneg,ENNReal.ofReal_mul (by norm_num),
      ofReal_measureReal,ofReal_measureReal,ofReal_measureReal] at e
    rw [ENNReal.ofReal_ofNat] at e
    exact e
  unfold cross
  rw [← (blend s J).measureReal_preimage me.nullMeasurableSet,eq]
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofNat] using
    ENNReal.toReal_mono (by finiteness) hle

theorem outside (s : ℝ) (hs : 0 < s) : Outside s :=
  fun f g J hd => integrate_bound (measurable_before s f g).setOf
    (measurable_before s g f).setOf (measurable_mistake s f g).setOf
    (conditional_before s hs f g J hd)

end Direction

theorem no_finite_positive (s : ℝ) (hs : 0 < s) :
    law s {ω | ∃ A, Represents s A ω} = 0 :=
  (Direction.outside s hs).zero hs

end Toth
