module

public import Toth.Rack

/-! Reserve positions for every active wall clock at an explicit Poisson cost. -/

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

open ProbabilityTheory

def reserved (m : ℕ) (Z : ℕ → Set U) : Set Clock :=
  {m} ×ˢ ((↑(Finset.range m) : Set ℕ).pi Z)

variable {Z : ℕ → Set U} {m : ℕ}

theorem reserved_iff {t : Clock} :
    t ∈ reserved m Z ↔ t.1 = m ∧ ∀ j < m, t.2 j ∈ Z j := by
  simp [reserved,Set.mem_pi]

theorem reserved_meas (h : ∀ i < m, MeasurableSet (Z i)) : MeasurableSet (reserved m Z) :=
  (measurableSet_singleton _).prod (MeasurableSet.pi (Finset.countable_toSet _) (fun _ t =>
    h _ (Finset.mem_range.mp t)))

theorem reserved_law (h : ∀ i < m, MeasurableSet (Z i))
    (b : ∀ i < m, volume.real (Z i) = a) (s : ℝ) :
    (clockLaw s).real (reserved m Z) =
      exp (-(rate s:ℝ)) * atom ((rate s:ℝ)*a) m := by
  rw [reserved,clockLaw,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,
    Measure.infinitePi_pi _ (fun i t => h _ (Finset.mem_range.mp t)),ENNReal.toReal_prod]
  change (poissonMeasure (rate s)).real {m} * (∏ i ∈ Finset.range m, volume.real (Z i)) = _
  rw [Finset.prod_congr rfl (g := fun _ => a) (fun _ t => b _ (Finset.mem_range.mp t)),
    Finset.prod_const,Finset.card_range,poissonMeasure_real_singleton,atom,mul_pow]
  ring

theorem reserved_le (hs : 0 < s) (h : ∀ i < m, MeasurableSet (Z i))
    (b : ∀ i < m, volume.real (Z i) = a) (e : exp 1 ≤ r)
    (u : m ≤ n) (p : (n:ℝ) ≤ r) (j : 1 ≤ r*((rate s:ℝ)*a)) :
    1 ≤ ENNReal.ofReal (r^(2*n+1)) * clockLaw s (reserved m Z) := by
  have l : 1 ≤ r := (one_le_exp_iff.mpr zero_le_one).trans e
  have g := prescribed (w := List.replicate m (⟨(0,true),
    Finset.mem_singleton_self _⟩ : ↥({(0,true)} : Finset Edge))) l p j (by simpa using u)
  rw [price,List.length_replicate] at g
  have x : 1 ≤ r*exp (-(rate s:ℝ)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right e (exp_pos _).le)
    rw [← exp_add,one_le_exp_iff]
    linarith [rate_small s hs]
  have t := ENNReal.one_le_ofReal.mpr x
  have z : 0 ≤ r := zero_le_one.trans l
  rw [ENNReal.ofReal_mul z] at t
  rw [← ofReal_measureReal (μ := clockLaw s),reserved_law h b,pow_succ',
    ENNReal.ofReal_mul z,ENNReal.ofReal_mul (exp_pos _).le,mul_mul_mul_comm]
  exact one_le_mul_of_one_le_of_one_le t g

def chart (Z : ℕ → Edge → Set Clock) (F : Finset Edge) (s : ℝ) :=
  (↑(Finset.range (pieces s)) : Set ℕ).pi fun i => (↑F : Set Edge).pi (Z i)

variable {D₀ : ℕ → Edge → Set Clock}

theorem chart_meas (h : ∀ i < pieces s, ∀ x ∈ F, MeasurableSet (D₀ i x)) :
    MeasurableSet (chart D₀ F s) :=
  MeasurableSet.pi (Finset.countable_toSet _) fun _ t =>
    MeasurableSet.pi (Finset.countable_toSet _) (h _ (Finset.mem_range.mp t))

theorem chart_lower {b : ℝ≥0∞} (h : ∀ i < pieces s, ∀ x ∈ F, MeasurableSet (D₀ i x))
    (k : ∀ i < pieces s, ∀ x ∈ F, 1 ≤ b * clockLaw s (D₀ i x)) :
    1 ≤ (b:ℝ≥0∞)^(pieces s * F.card) * law s (chart D₀ F s) := by
  rw [law,chart,Measure.infinitePi_pi _ (fun _ t =>
    MeasurableSet.pi (Finset.countable_toSet _) (h _ (Finset.mem_range.mp t)))]
  have y (i) (w : i ∈ Finset.range (pieces s)) :
      1 ≤ (b:ℝ≥0∞)^F.card * layerLaw s ((↑F : Set Edge).pi (D₀ i)) := by
    rw [layerLaw,Measure.infinitePi_pi _ (h i (Finset.mem_range.mp w))]
    have r := Finset.prod_le_prod (s := F) (k i (Finset.mem_range.mp w))
    rwa [Finset.prod_const,one_pow,Finset.prod_mul_distrib,Finset.prod_const] at r
  have f := Finset.prod_le_prod y
  rw [Finset.prod_const,one_pow,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,
    ← pow_mul,Nat.mul_comm F.card] at f
  exact f

def post (ω : Sample) (Z : ℕ → U → Set U) (i : ℕ) (x : Edge) :=
  reserved (ω i x).1 (fun j => Z i ((ω i x).2 j))

def names (c : Layer) (F : Finset Edge) := (ticks F c).image (Slots.time c)

def reserveFee (s : ℝ) (F : Finset Edge) (n : ℕ) (r : ℝ) :=
  ENNReal.ofReal (r^((2*n+1)*(pieces s*F.card)))

theorem reserve_all {Z : ℕ → U → Set U} {T : ℕ → Finset U}
    (hs : 0 < s) (e : exp 1 ≤ r) (p : (n:ℝ) ≤ r) (j : 1 ≤ r*((rate s:ℝ)*a))
    (c : ∀ i < pieces s, Capped F n (ω i))
    (z : ∀ i < pieces s, Rack a (T i) (names (ω i) F) (Z i)) :
    1 ≤ reserveFee s F n r * law s (chart (post ω Z) F s) := by
  have t : 0 < r := lt_of_lt_of_le (exp_pos _) e
  rw [reserveFee,pow_mul,ENNReal.ofReal_pow (by positivity)]
  apply chart_lower
  · intro i l x _
    exact reserved_meas fun _ _ => (z i l).measurable _
  intro i l x w
  refine reserved_le hs (fun _ _ => (z i l).measurable _) ?_ e (c i l _ w) p j
  intro k u
  exact (z i l).size _ (Finset.mem_image.mpr ⟨(x,k),mem_ticks.mpr ⟨w,u⟩,rfl⟩)

end Renewal
end Account
end Room
end Trace
end Toth
