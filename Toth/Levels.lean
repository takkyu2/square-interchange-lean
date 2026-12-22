module

public import Toth.Deficit

/-! Measurable integer deficits. Use only clocks that are actually present, even when testing every candidate table. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

namespace Account

open Slots Slots.Cuts MeasureTheory Wiring Records Records.Given
open scoped ENNReal

namespace Renewal

open Real Filter

variable {s : ℝ} {D A B : Finset Site} {ω ζ ξ η : Sample} {X : Finset Edge}
  {C : Set Site} {H W : Group} {p v : Score} {k : ℝ≥0∞} {d b : ℕ}

open Toth.Change
variable {c e : Layer} {F V : Finset Edge} {u t : Tick}
  {T : Finset U} {n N : ℕ} {a r : ℝ}

open Shell
variable {m L j : ℕ} {Y : Finset Site → ℕ}


theorem gap_meas (F : Finset Edge) (a : ℝ) : Measurable fun c : Layer => Gapped F a c := by
  have k (t : Tick) : Measurable fun c => t ∈ ticks F c := by
    simp only [mem_ticks]
    exact measurable_const.and (measurableSet_setOfPred.mp
      (measurableSet_lt measurable_const (measurable_pi_apply t.1).fst))
  have m (t : Tick) : Measurable fun c : Layer => (Slots.time c t:ℝ) := by
    unfold Slots.time
    fun_prop
  exact (Measurable.forall fun t => (k t).imp
    ((measurableSet_setOfPred.mp (measurableSet_le measurable_const (m t))).and
      (measurableSet_setOfPred.mp (measurableSet_le ((m t).add measurable_const) measurable_const)))).and
    (Measurable.forall fun t => (k t).imp (Measurable.forall fun u => (k u).imp
      (measurable_const.imp (measurableSet_setOfPred.mp (measurableSet_le
        measurable_const (continuous_abs.measurable.comp ((m t).sub (m u))))))))

theorem separated_meas (s : ℝ) (A : Finset Site) (a : ℝ) :
    Measurable fun ω => Separated s A ω a :=
  Measurable.forall fun i => Measurable.forall fun _ =>
    (gap_meas _ _).comp (measurable_pi_apply i)

def deficit (s : ℝ) (A : Finset Site) (a : ℝ) (L : ℕ) (ω : Sample) :=
  Nat.find (show ∃ j, j = L ∨ Separated s A ω (width a j) from ⟨L,.inl rfl⟩)

theorem deficit_best (g : Separated s A ω (width a L)) :
    Separated s A ω (width a (deficit s A a L ω)) := by
  have h : deficit s A a L ω = L ∨ Separated s A ω (width a (deficit s A a L ω)) :=
    Nat.find_spec (show ∃ j, j = L ∨ Separated s A ω (width a j) from ⟨L,.inl rfl⟩)
  exact h.elim (fun e => by rwa [e]) id

theorem deficit_le : deficit s A a L ω ≤ j ↔
    ∃ i ≤ j, i = L ∨ Separated s A ω (width a i) := by
  unfold deficit
  rw [Nat.find_le_iff]

theorem deficit_cap (s : ℝ) (A : Finset Site) (a : ℝ) (L : ℕ) (ω : Sample) :
    deficit s A a L ω ≤ L := deficit_le.mpr ⟨_,le_rfl,.inl rfl⟩

theorem deficit_meas (s : ℝ) (A : Finset Site) (a : ℝ) (L : ℕ) :
    Measurable (deficit s A a L) := by
  apply measurable_to_countable'
  intro j
  have h (i) : Measurable fun ω => deficit s A a L ω ≤ i := by
    simp only [deficit_le]
    exact Measurable.exists fun k => measurable_const.and
      (measurable_const.or (separated_meas s A (width a k)))
  change MeasurableSet {ω | deficit s A a L ω = j}
  have g (ω) : deficit s A a L ω = j ↔
      deficit s A a L ω ≤ j ∧ ∀ i, i < j → ¬ deficit s A a L ω ≤ i := by
    constructor
    · intro t;subst j;exact ⟨le_rfl,fun _ e => e.not_ge⟩
    rintro ⟨b,c⟩
    exact le_antisymm b (le_of_not_gt fun l => c _ l le_rfl)
  simp_rw [g]
  exact ((h j).and (Measurable.forall fun i => measurable_const.imp (h i).not)).setOf

theorem deficit_notice (w : Bound s (walls A) n ω) (a : ℝ) (L : ℕ) :
    ω ∈ significant s A n a (deficit s A a L ω) := by
  rw [significant]
  split
  · exact mem_univ _
  intro t
  have h : deficit s A a L ω ≤ deficit s A a L ω - 1 :=
    deficit_le.mpr ⟨_,le_rfl,.inr fun i h => (t i h).live (w i h)⟩
  omega

abbrev Labels (W : Group) (L : ℕ) := W → Fin (L+1)
def label (s : ℝ) (W : Group) (a : ℝ) (L : ℕ) (ω : Sample) : Labels W L :=
  fun A => ⟨_,Nat.lt_succ_of_le (deficit_cap s A a L ω)⟩

theorem label_meas (s : ℝ) (W : Group) (a : ℝ) (L : ℕ) :
    Measurable (label s W a L) :=
  Measurable.of_eval fun A => by
    apply measurable_to_countable'
    intro x
    change MeasurableSet {ω | label s W a L ω A = x}
    simp only [Fin.ext_iff,label]
    exact ((deficit_meas s A a L).eq measurable_const).setOf

def load (s : ℝ) (W : Group) (a : ℝ) (L : ℕ) (ω : Sample) :=
  ∑ A ∈ W, (deficit s A a L ω:ℝ)

def readLabel (y : Labels W L) (A : Finset Site) := if h : A ∈ W then (y ⟨A,h⟩).val else 0

theorem label_value {Y₀ : Labels W L} (e : label s W a L ω = Y₀) (i : A ∈ W) :
    readLabel Y₀ A = deficit s A a L ω := by rw [← e,readLabel,dite_eq_left i];rfl

theorem load_meas (s : ℝ) (W : Group) (a : ℝ) (L : ℕ) :
    Measurable (load s W a L) :=
  Finset.measurable_fun_sum _ fun _ _ => (measurable_of_countable _).comp (deficit_meas ..)

end Renewal
end Account
end Room
end Trace
end Toth
