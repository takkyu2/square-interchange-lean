module

public import Toth.Edit

/-! Uniform lower mass of every gap in a well-separated boundary, including the two endpoint gaps. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Slots
namespace Cuts

open Real Function

variable {F : Finset Edge} {s a b : ℝ} {ω ξ : Sample} {c : Layer}
  {t u : Tick} {m n : ℕ}

def roster (F : Finset Edge) (n : ℕ) := F ×ˢ Finset.range n

def Spaced (F : Finset Edge) (n : ℕ) (a : ℝ) (c : Layer) :=
  (∀ t ∈ roster F n, a ≤ (time c t : ℝ) ∧ (time c t : ℝ) + a ≤ 1) ∧
  ∀ t ∈ roster F n, ∀ u ∈ roster F n, t ≠ u → a ≤ |(time c t : ℝ) - time c u|

def Capped (F : Finset Edge) (n : ℕ) (c : Layer) := ∀ e ∈ F, (c e).1 ≤ n

theorem Capped.subset (k : Capped F n c) : ticks F c ⊆ roster F n := by
  intro t h
  obtain ⟨a,b⟩ := mem_ticks.mp h
  exact Finset.mem_product.mpr ⟨a,Finset.mem_range.mpr (b.trans_le (k _ a))⟩

def Gapped (F : Finset Edge) (a : ℝ) (c : Layer) :=
  (∀ t ∈ ticks F c, a ≤ (time c t : ℝ) ∧ (time c t : ℝ) + a ≤ 1) ∧
  ∀ t ∈ ticks F c, ∀ u ∈ ticks F c, t ≠ u → a ≤ |(time c t : ℝ) - time c u|

theorem Gapped.left (k : Gapped F a c) (ha : 0 < a) (le : a ≤ 1) (j : Gap F c) :
    ∃ x : unitInterval, (x:ℝ)+a ≤ 1 ∧ number F c x = j ∧
      (x = 0 ∨ ∃ t ∈ ticks F c, x = time c t) := by
  let f (t : Tick) := number F c (time c t)
  have h : MapsTo f (↑(ticks F c)) (↑(Finset.univ.erase (0 : Gap F c))) := by
    intro t g
    exact Finset.mem_erase.mpr ⟨(number_pos (mem_word.mpr (mem_ticks.mp g))).ne',Finset.mem_univ _⟩
  have l : InjOn f (↑(ticks F c)) := by
    intro t m u v e
    by_contra d
    have o : time c t ≠ time c u := by
      intro y
      have z := k.2 _ m _ v d
      rw [y,sub_self,abs_zero] at z
      exact ha.not_ge z
    rcases lt_or_gt_of_ne o with w|w
    · exact (number_lt (mem_word.mpr (mem_ticks.mp v)) w).ne e
    exact (number_lt (mem_word.mpr (mem_ticks.mp m)) w).ne e.symm
  by_cases y : j = 0
  · subst j
    have e : preceding F c 0 = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro t u
      obtain ⟨m,r⟩ := Finset.mem_filter.mp u
      exact ha.not_ge ((k.1 t m).1.trans r)
    exact ⟨0,by simpa,Fin.ext (by simp [number,e]),.inl rfl⟩
  obtain ⟨t,m,q⟩ := Finset.surjOn_of_injOn_of_card_le f h l
    (by simp [Gap]) (show j ∈ (↑(Finset.univ.erase (0 : Gap F c)) : Set _) from
      Finset.mem_erase.mpr ⟨y,Finset.mem_univ _⟩)
  exact ⟨_,(k.1 _ m).2,q,.inr ⟨t,m,rfl⟩⟩

theorem Gapped.width (k : Gapped F a c) (ha : 0 < a) (le : a ≤ 1)
    (j : Gap F c) : a ≤ volume.real (region F c j) := by
  obtain ⟨x,l,h,w⟩ := k.left ha le j
  let y : unitInterval := ⟨x.val+a,add_nonneg x.property.1 ha.le,l⟩
  have e : Ico x y ⊆ region F c j := by
    intro z hz
    rw [region,mem_ofPred_eq,← h]
    have v : preceding F c z = preceding F c x := by
      ext t
      simp only [preceding,Finset.mem_filter]
      refine and_congr_right fun m => ⟨fun mt => ?_,fun r => r.trans hz.1⟩
      by_contra! d
      have a₁ : (x:ℝ) < time c t := d
      have a₂ : (time c t:ℝ) < x.val+a := mt.trans_lt hz.2
      rcases w with rfl|⟨u,p,rfl⟩
      · simpa using (not_lt_of_ge (k.1 _ m).1 (by simpa using a₂))
      have e : t ≠ u := by rintro rfl;exact lt_irrefl _ d
      have q := k.2 t m u p e
      rw [abs_of_pos (sub_pos.mpr a₁)] at q
      linarith
    exact Fin.ext (by simp only [number,v])
  apply le_trans _ (measureReal_mono e)
  rw [measureReal_def,unitInterval.volume_Ico]
  change a ≤ (ENNReal.ofReal (x.val+a-x.val)).toReal
  rw [add_sub_cancel_left,ENNReal.toReal_ofReal ha.le]

theorem Spaced.live (k : Spaced F n a c) (b : Capped F n c) : Gapped F a c :=
  ⟨fun _ m => k.1 _ (b.subset m),fun _ i _ j => k.2 _ (b.subset i) _ (b.subset j)⟩

theorem Spaced.left (k : Spaced F n a c) (b : Capped F n c) (ha : 0 < a) (le : a ≤ 1) (j : Gap F c) :
    ∃ x : unitInterval, (x:ℝ)+a ≤ 1 ∧ number F c x = j ∧
      (x = 0 ∨ ∃ t ∈ ticks F c, x = time c t) := (k.live b).left ha le j

theorem Spaced.width (k : Spaced F n a c) (b : Capped F n c) (ha : 0 < a) (le : a ≤ 1)
    (j : Gap F c) : a ≤ volume.real (region F c j) := (k.live b).width ha le j

theorem Capped.size (k : Capped F n c) : (word F c).length ≤ F.card * n := by
  have q := Finset.card_le_card k.subset
  simpa [word,roster] using q

theorem Capped.fixed {v : Layer} (k : Capped F n c) (e : Fixed F c v) : Capped F n v :=
  fun t m => by rw [← e _ m];exact k _ m

theorem Spaced.fixed {v : Layer} (k : Spaced F n a c) (e : Fixed F c v) : Spaced F n a v := by
  have t (u) (m : u ∈ roster F n) : time v u = time c u := by
    unfold time;rw [e _ (Finset.mem_product.mp m).1]
  refine ⟨fun u m => by rw [t u m];exact k.1 _ m,?_⟩
  intro x h y m d
  rw [t x h,t y m]
  exact k.2 _ h _ m d

end Cuts
end Slots
end Toth
