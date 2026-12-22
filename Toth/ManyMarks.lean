module

public import Toth.Solo
public import Toth.Arms

/-! Product lower bound for selected full cycles, allowing the selection to depend on the clocks. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Cycles


open Real

def picked (I C : Finset Site) : Set Mask := {ξ | ∃ x ∈ C ∩ I, solo I C x ξ}

theorem picked_meas (I C : Finset Site) : MeasurableSet (picked I C) :=
  (Measurable.exists fun x => measurable_const.and (solo_meas I C x)).setOf

theorem picked_eq (I C : Finset Site) (ξ : Mask) :
    perLoop I C (fun _ => 1) ξ = (picked I C).indicator (1 : Mask → ℝ) ξ := by
  unfold perLoop
  by_cases h : ξ ∈ picked I C
  · rw [Set.indicator_of_mem h]
    obtain ⟨x,hx,k⟩ := h
    rw [Finset.sum_eq_single_of_mem x hx,ite_eq_left k]
    · rfl
    intro y _ hne
    exact ite_eq_right fun q => hne (solo_unique hx k q)
  rw [Set.indicator_of_notMem h]
  exact Finset.sum_eq_zero fun x hx => ite_eq_right (fun q => h ⟨x,hx,q⟩)

theorem picked_prob {t : ℝ} (ht : 1 ≤ t) (I C : Finset Site) :
    (fieldLaw t).real (picked I C) = chance t I C := by
  have h := (perLoop_mean ht (fun _ => 1) I C).2
  rw [funext (picked_eq I C),integral_indicator_one (picked_meas ..),mul_one] at h
  exact h

def depends (S : Finset Site) (A : Set Mask) : Prop :=
  ∀ ξ η : Mask, (∀ x ∈ S, ξ x = η x) → ξ ∈ A → η ∈ A

theorem depends.restrict {S : Finset Site} {A : Set Mask} (h : depends S A) :
    ∃ E : Set (↥S → Bool), A = (fun (ξ : Mask) (x : ↥S) => ξ x) ⁻¹' E := by
  let r := fun (ξ : Mask) (x : ↥S) => ξ x
  refine ⟨r '' A,Set.Subset.antisymm (fun _ he => mem_image_of_mem r he) ?_⟩
  rintro ξ ⟨η,he,e⟩
  exact h η ξ (fun x hx => congrFun e ⟨x,hx⟩) he

theorem depends.independent {S T : Finset Site} {A B : Set Mask} (h : depends S A)
    (k : depends T B) (d : Disjoint S T) (t : ℝ) :
    (fieldLaw t).real (A ∩ B) = (fieldLaw t).real A * (fieldLaw t).real B := by
  have hp : iIndepFun (fun x : Site => fun ξ : Mask => ξ x) (fieldLaw t) :=
    iIndepFun_infinitePi (P := fun _ : Site => coin t) (X := fun _ => id) (fun _ => measurable_id)
  have he := hp.indepFun_finset S T d measurable_pi_apply
  obtain ⟨U,rfl⟩ := h.restrict
  obtain ⟨V,rfl⟩ := k.restrict
  simp only [measureReal_def,he.measure_inter_preimage_eq_mul U V
    (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet,ENNReal.toReal_mul]

theorem depends_picked (I C : Finset Site) : depends (C ∩ I) (picked I C) := by
  rintro ξ η h ⟨x,hx,h1,h2⟩
  exact ⟨x,hx,(h _ hx).symm.trans h1,fun y hy hyx => (h _ hy).symm.trans (h2 _ hy hyx)⟩

def winners (I : Finset Site) (L : Finset Loop) : Set Mask :=
  {ξ | ∀ C ∈ L, ξ ∈ picked I C}

theorem depends_winners (I : Finset Site) (L : Finset Loop) :
    depends (L.biUnion fun C => C ∩ I) (winners I L) := by
  intro ξ η h a C hc
  exact depends_picked I C ξ η (fun x hx => h x (Finset.mem_biUnion.mpr ⟨C,hc,hx⟩)) (a C hc)

theorem winners_prob {t : ℝ} (ht : 1 ≤ t) (I : Finset Site) (L : Finset Loop)
    (hd : (↑L : Set Loop).PairwiseDisjoint (fun C => C ∩ I)) :
    (fieldLaw t).real (winners I L) = ∏ C ∈ L, chance t I C := by
  induction L using Finset.induction_on with
  | empty => simp [winners]
  | @insert C L hc ih =>
    have d : Disjoint (C ∩ I) (L.biUnion fun D => D ∩ I) := by
      apply Finset.disjoint_left.mpr
      intro x hx he
      obtain ⟨D,hD,hx'⟩ := Finset.mem_biUnion.mp he
      exact Finset.disjoint_left.mp (hd (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hD) (fun e => hc (e.symm ▸ hD))) hx hx'
    have sub : (↑L : Set Loop) ⊆ ↑(insert C L : Finset Loop) := fun _ h => Finset.mem_insert_of_mem h
    rw [show winners I (insert C L) = picked I C ∩ winners I L by ext; simp [winners],
      (depends_picked I C).independent (depends_winners I L) d t,picked_prob ht,ih (fun _ ha _ hb ne => hd (sub ha) (sub hb) ne),
      Finset.prod_insert hc]

theorem win_gains {s : ℝ} {ω : Sample} {ξ : Mask} {I : Finset Site} {b : ℕ}
    {E : Set Loop} {L : Finset Loop} (h : L ⊆ loops (plane s ω) I b E)
    (hw : ξ ∈ winners I L) : (L.card:ℝ) ≤ wins s I b E (fun _ => 1) (ω,ξ) := by
  rw [wins_eq]
  simp only [picked_eq]
  have eq : (L.card:ℝ) = ∑ C ∈ L, (picked I C).indicator (1 : Mask → ℝ) ξ := by
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) (fun C hC =>
      Set.indicator_of_mem (hw C hC) _)]
    simp
  rw [eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun C _ _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem chance_le {t : ℝ} (ht : 1 ≤ t) (I C : Finset Site) :
    chance t I C ≤ count I C * t⁻¹ := by
  have h0 : 0 ≤ 1-t⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ ht)
  have h1 : 1-t⁻¹ ≤ 1 := sub_le_self _ (inv_nonneg.mpr (zero_le_one.trans ht))
  exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr
    (zero_le_one.trans ht))) (pow_le_one₀ h0 h1)

theorem chance_ge {t : ℝ} (ht : 2 ≤ t) {I C : Finset Site} (h : count I C ≤ t) :
    count I C * t⁻¹ * exp (-2) ≤ chance t I C := by
  have h0 : (((C ∩ I).card-1:ℕ):ℝ) ≤ 1*t :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (by rw [one_mul]; exact h)
  have hp : 0 < t := by linarith
  exact mul_le_mul_of_nonneg_left (by simpa using Arms.no_cut_prob ht h0)
    (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hp.le))

theorem enough_given {s t r H : ℝ} {I : Finset Site} {b : ℕ}
    {E : Set Loop} {ω : Sample} {L : Finset Loop}
    (ht : 2 ≤ t) (hr : 0 ≤ r) (h : L ⊆ loops (plane s ω) I b E)
    (hc : ∀ C ∈ L, r ≤ count I C ∧ count I C ≤ t)
    (hL : L.card = 64) (he : r*t⁻¹*exp (-2) = H) :
    H^64 ≤ (fieldLaw t).real {ξ | 64 ≤ wins s I b E (fun _ => 1) (ω,ξ)} := by
  subst H
  refine le_trans (b := (fieldLaw t).real (winners I L)) ?_
    (measureReal_mono (fun ξ k => ?_) (measure_ne_top _ _))
  · have hd := separate_inside (plane s ω) I b E
    rw [winners_prob (by linarith : 1 ≤ t) I L (fun _ ha _ hb ne => hd (h ha) (h hb) ne),
      ← hL,← Finset.prod_const]
    have hp : 0 < t := by linarith
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity)
      fun C hC => le_trans ?_ (chance_ge ht (hc C hC).2)
    gcongr
    exact (hc C hC).1
  change 64 ≤ wins _ _ _ _ _ _
  simpa only [hL,Nat.cast_ofNat] using win_gains h k


end Cycles
end Marks
end Toth
