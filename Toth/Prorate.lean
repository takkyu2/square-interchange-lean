module

public import Toth.RingLoss

/-! Geometric growth on any selection of inexpensive shells. An expensive cell never needs to be crossed one layer at a time. -/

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

variable {R Q P₀ X₀ B₀ U₀ : ℝ} {G : Group} {S : Set Sample}


theorem load_le (s : ℝ) (W : Group) (a : ℝ) (L : ℕ) (ω : Sample) :
    load s W a L ω ≤ W.card * (L:ℝ) := by
  simpa only [load,Finset.sum_const,nsmul_eq_mul] using
    Finset.sum_le_sum (s := W) (fun A _ =>
      Nat.cast_le (α := ℝ) |>.mpr (deficit_cap s A a L ω))

theorem load_mono (s : ℝ) (a : ℝ) (L : ℕ) (ω : Sample) (t : G ⊆ H) :
    load s G a L ω ≤ load s H a L ω :=
  Finset.sum_le_sum_of_subset_of_nonneg t fun _ _ _ => by positivity

theorem exponential_step {x y z u : ℝ} (p : 1 ≤ z) (k : u ≤ x)
    (q : x ≤ u + z*(y-x)) :
    exp (1/(2*z))*(x-u) ≤ y-u := by
  have g : 0 < z := by linarith
  have a : 1/(2*z) ≤ log (1+1/z) := by
    have j := Real.log_le_sub_one_of_pos (show 0 < (1+1/z)⁻¹ by positivity)
    rw [log_inv] at j
    have l : 1/(2*z) ≤ 1-(1+1/z)⁻¹ := by
      field_simp
      linarith
    linarith
  have m : exp (1/(2*z)) ≤ 1+1/z := (le_log_iff_exp_le (by positivity)).mp a
  refine (mul_le_mul_of_nonneg_right m (sub_nonneg.mpr k)).trans ?_
  rw [add_mul,one_mul,one_div,← div_eq_inv_mul,← le_sub_iff_add_le']
  rw [div_le_iff₀ g]
  linarith

theorem sparse_growth {x : ℕ → ℝ} {z u : ℝ} {D : ℕ} {J : Finset ℕ}
    (h : Monotone x) (p : 1 ≤ z) (k : u+1 ≤ x 0)
    (g : ∀ j ∈ J, x j ≤ u + z*(x (j+1)-x j)) :
    exp (((J ∩ Finset.range D).card:ℝ)/(2*z)) ≤ x D - u := by
  induction D with
  | zero => simp;linarith
  | succ D ih =>
    rw [Finset.range_add_one]
    by_cases w : D ∈ J
    · have i : J ∩ insert D (Finset.range D) = insert D (J ∩ Finset.range D) := by
        ext j;by_cases b : j = D <;> simp [b,w]
      rw [i,Finset.card_insert_of_notMem (by simp),Nat.cast_add_one,add_comm,add_div,exp_add]
      exact (mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans
        (exponential_step p (by linarith [h (Nat.zero_le D)]) (g _ w))
    have i : J ∩ insert D (Finset.range D) = J ∩ Finset.range D := by
      ext j;by_cases b : j = D <;> simp [b,w]
    rw [i]
    exact ih.trans (sub_le_sub_right (h (Nat.le_succ D)) _)


variable {M : ℕ → Group} {J : Finset ℕ} {D₀ : ℕ}

structure Shells (M : ℕ → Group) (J : Finset ℕ) (D m L : ℕ) (Q U : ℝ) : Prop where
  up : Monotone M
  inside : J ⊆ Finset.range D
  rate : 1 ≤ m*Q
  floor : 0 ≤ U
  enough : ((M D).card:ℝ)*L < exp (J.card/(2*(m*Q)))

theorem Shells.spills (h : Shells M J D₀ m L Q U₀)
    (e : U₀+1 ≤ load s (M 0) a L ω) :
    ∃ i ∈ J, ω ∈ burst s (M i) (M (i+1)) m L a Q U₀ := by
  by_contra! k
  have g := sparse_growth (D := D₀) (J := J) (x := fun i => load s (M i) a L ω)
    (fun _ _ t => load_mono _ _ _ _ (h.up t)) h.rate e
    (fun i w => le_of_not_ge (k i w))
  rw [Finset.inter_eq_left.mpr h.inside] at g
  exact h.enough.not_ge (g.trans ((sub_le_self _ h.floor).trans (load_le ..)))

def high (s : ℝ) (W : Group) (a : ℝ) (L : ℕ) (U : ℝ) :=
  {ω | U+1 ≤ load s W a L ω}

theorem high_meas (s : ℝ) (W : Group) (a : ℝ) (L : ℕ) (U : ℝ) :
    MeasurableSet (high s W a L U) := measurableSet_le measurable_const (load_meas ..)

theorem Shells.upper {β : ℝ≥0∞} (h : Shells M J D₀ m L Q U₀)
    (z : Measurable v) (q : MeasurableSet S)
    (step : ∀ i ∈ J,
      (∫⁻ ω, (S ∩ burst s (M i) (M (i+1)) m L a Q U₀).indicator v ω ∂law s) ≤ β) :
    (∫⁻ ω, (S ∩ high s (M 0) a L U₀).indicator v ω ∂law s) ≤ J.card * β := by
  let E := fun i : J => burst s (M i.val) (M (i.val+1)) m L a Q U₀
  rw [← Fintype.card_coe J]
  apply cover_cost E (z.indicator (q.inter (high_meas ..))) (fun _ => burst_meas ..)
  · filter_upwards with ω j
    obtain ⟨i,e,w⟩ := h.spills (Set.mem_of_indicator_ne_zero j).2
    exact ⟨⟨i,e⟩,w⟩
  intro i
  rw [← lintegral_indicator (show MeasurableSet (E i) from burst_meas ..)]
  refine (lintegral_mono ?_).trans (step i.val i.property)
  intro ω
  by_cases t : ω ∈ E i
  · rw [Set.indicator_of_mem t]
    by_cases l : ω ∈ S ∩ high s (M 0) a L U₀
    · rw [Set.indicator_of_mem l,Set.indicator_of_mem (show ω ∈ S ∩ _ from ⟨l.1,t⟩)]
    rw [Set.indicator_of_notMem l]
    exact bot_le
  rw [Set.indicator_of_notMem t]
  exact bot_le



theorem Shells.renew (hs : 0 < s) (u : Separate W) (z : Measurable v)
    (q : MeasurableSet S) (h : Shells M J D₀ m L Q U₀)
    (pm : 0 < m)
    (step : ∀ j ∈ J, ∃ F V n d,
      Mesh s (M j) m n a ∧ (∀ A ∈ M j, walls A ⊆ F) ∧
      reserveLimit s (M j) (M (j+1)) F n m L R P₀ X₀ B₀ ≤ U₀ ∧
      ∀ᵐ ω ∂law s, ω ∈ S → v ω ≠ 0 →
        Ring s W (M j) (M (j+1)) C F V d n L a R Q P₀ X₀ v ω) :
    (∫⁻ ω, (S ∩ high s (M 0) a L U₀).indicator v ω ∂law s) ≤
      J.card * (expFee (-B₀) * ∫⁻ ω, v ω ∂law s) := by
  apply h.upper z q
  intro j l
  obtain ⟨F,V,n,d,e,g,f,k⟩ := step j l
  exact e.burst_cost hs u z q pm g f k


end Renewal
end Account
end Room
end Trace
end Toth
