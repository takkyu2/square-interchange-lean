module

public import Toth.Exterior

/-! When the probability at the origin is positive, large windows see many distinct infinite orbits. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


def Separated (π : Site → Site) (A : Finset Site) : Prop :=
  (∀ x ∈ A, InfiniteAt π x) ∧ ∀ x ∈ A, ∀ y ∈ A, Reach π x y → x = y

def Many (s : ℝ) (k : ℕ) (D : Finset Site) (ω : Sample) :=
  ∃ A : Finset Site, A ⊆ D ∧ A.card = k ∧ Separated (plane s ω) A

theorem measurable_many (s : ℝ) (k : ℕ) (D : Finset Site) : Measurable (Many s k D) :=
  Measurable.exists fun _ => measurable_const.and (measurable_const.and
    ((Measurable.forall fun x => measurable_const.imp (measurable_inf (measurable_plane s) x)).and
      (Measurable.forall fun x => measurable_const.imp (Measurable.forall fun y =>
        measurable_const.imp ((measurable_reach (measurable_plane s) x y).imp measurable_const)))))

theorem extend_separated {π : Site → Site} (empty : ∃ x, InfiniteAt π x)
    (no : ¬ ∃ A : Finset Site, A.Nonempty ∧ Reps π A) {A : Finset Site} (h : Separated π A) :
    ∃ x ∉ A, Separated π (insert x A) := by
  have hn : ¬ ∀ x, InfiniteAt π x → ∃ y ∈ A, Reach π x y ∨ Reach π y x := by
    intro e
    obtain ⟨x,hx⟩ := empty
    obtain ⟨y,hy,_⟩ := e x hx
    exact no ⟨A,⟨y,hy⟩,h.1,h.2,e⟩
  push Not at hn
  obtain ⟨x,hx,he⟩ := hn
  refine ⟨x,fun hm => (he _ hm).1 (.refl ..),?_,?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl|e
    · exact hx
    exact h.1 _ e
  intro y hy z hz hr
  rcases Finset.mem_insert.mp hy with rfl|e <;> rcases Finset.mem_insert.mp hz with rfl|f
  · rfl
  · exact ((he _ f).1 hr).elim
  · exact ((he _ e).2 hr).elim
  exact h.2 _ e _ f hr

theorem infinitely_many (s : ℝ) (hs : 0 < s) (ht : 0 < theta s) :
    ∀ᵐ ω ∂law s, ∀ k : ℕ, ∃ A : Finset Site, A.card = k ∧ Separated (plane s ω) A := by
  filter_upwards [somewhere s hs ht,
    measure_eq_zero_iff_ae_notMem.mp (no_finite_positive s hs)] with ω h hn
  intro k
  induction k with
  | zero => exact ⟨∅,by simp [Separated]⟩
  | succ k ih =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨x,hx,hx'⟩ := extend_separated h hn ha
    exact ⟨insert x A,by rw [Finset.card_insert_of_notMem hx,hA],hx'⟩

theorem many_limit (s : ℝ) (hs : 0 < s) (ht : 0 < theta s) (k : ℕ)
    {D : ℕ → Finset Site} (hd : ∀ x, ∀ᶠ n in atTop, x ∈ D n) :
    Tendsto (fun n => (law s).real {ω | Many s k (D n) ω}) atTop (𝓝 1) := by
  rw [← probReal_univ (μ := law s)]
  refine tendsto_prob_of_stable (fun n => (measurable_many _ _ _).setOf) MeasurableSet.univ ?_
  filter_upwards [infinitely_many s hs ht] with ω h
  obtain ⟨A,ha,he⟩ := h k
  filter_upwards [(eventually_all_finset A).mpr (fun x _ => hd x)] with n hn
  exact iff_of_true ⟨A,fun x hx => hn x hx,ha,he⟩ (mem_univ _)

end Toth
