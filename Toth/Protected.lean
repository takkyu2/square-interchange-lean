module

public import Toth.Stages

/-! A restricted input weight suffices for the chosen auxiliary tickets, including the early-return branch. -/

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


namespace Menu

variable {D U : Type*} {p : D → ℝ≥0∞} {C r : ℝ≥0∞} {n N : ℕ}
  {V : Menu D U n N} {i : D} {F : D → Prop}

theorem protects (h : V.Ready i) (hn : 0 < n) (small : r ≤ p i)
    (cost : ∀ a ∈ V.entry i, ∀ j, V.link i a j → a ∈ V.exit j → r ≤ C*p j) :
    r ≤ ∑' j, V.tab p C i j := by
  rw [V.all]
  apply le_trans (b := ∑ _a ∈ V.pick i, r / n)
  · rw [Finset.sum_const,nsmul_eq_mul,(V.picked i).2,min_eq_left h,mul_comm,
      ENNReal.div_mul_cancel (by positivity) (by finiteness)]
  apply Finset.sum_le_sum
  intro a ha
  obtain ⟨m,j,k,u⟩ := Finset.mem_filter.mp ((V.picked i).1 ha)
  rw [singleton ha k]
  exact ENNReal.div_le_div_right (le_min small (cost a m j k u)) _

theorem pause_protects (hn : 0 < n) (hc : 1 ≤ C) (small : r ≤ p i)
    (h : ¬F i → V.Ready i ∧ ∀ a ∈ V.entry i, ∀ j, V.link i a j → a ∈ V.exit j → r ≤ C*p j) :
    r ≤ ∑' j, (V.pause F).tab p C i j := by
  refine protects (pause_ready fun hi => (h hi).1) hn small ?_
  intro a ha j k u
  cases a with
  | inl z => exact (h k.1).2 _ (by simpa [pause] using ha) _ k.2 (by simpa [pause] using u)
  | inr z =>
    rw [← k.2]
    exact small.trans (le_mul_of_one_le_left bot_le hc)

end Menu
end Quota
end Selection
end Given
end Records
end Toth
