module

public import Toth.ReaderVariance

/-! Chernoff bounds in both directions, including a zero count. -/

@[expose] public section

namespace Toth

namespace Readers

open Finset Function Real

noncomputable section

variable {G V : Type*} [Fintype G] [Fintype V] [DecidableEq G]
  {p : G → Law V} {i j : G} {f g : (G → V) → ℝ}

open Classical Filter Topology

variable {I : Type*} [Fintype I]
  {T : I → (G → V) → Finset G} {X : I → (G → V) → ℝ}

def Law.prob {Ω : Type*} [Fintype Ω] (P : Law Ω) (A : Ω → Prop) :=
  P.E fun x => if A x then (1:ℝ) else 0

theorem Law.tail_exp {Ω : Type*} [Fintype Ω] (P : Law Ω) (Y : Ω → ℝ) (A : Ω → Prop)
    (t : ℝ) (ha : ∀ x, A x → t ≤ Y x) : P.prob A ≤ exp (mgfLog P Y - t) := by
  rw [mgfLog,exp_sub,exp_log (P.pos fun _ => exp_pos _),le_div_iff₀ (exp_pos _),
    prob,← Law.mul_const]
  apply P.mono
  intro x
  by_cases h : A x
  · simp [h,ha x h]
  simp [h,(exp_pos (Y x)).le]

def count (X : I → (G → V) → ℝ) (x : G → V) := ∑ i, X i x

def Binary (X : I → (G → V) → ℝ) : Prop := ∀ i x, X i x = 0 ∨ X i x = 1

theorem binary_log (p : G → Law V) (hr : ∀ i, Reads (T i) (X i)) (h : ReadTwo T)
    (hb : Binary X) (z : ℝ) :
    16 * mgfLog (joint p) (fun x => (z/16) * count X x) ≤
      (exp z - 1) * (joint p).E (count X) := by
  have he := log_exp_sub_one p (fun i => (hr i).post (fun v => (z/16) * v)) h
  have eq (i : I) (x : G → V) : exp (16 * (z/16 * X i x)) - 1 = (exp z - 1) * X i x := by
    rcases hb i x with ht|ht <;> rw [ht] <;> ring_nf
    simp
  simp only [eq,← mul_sum,Law.const_mul] at he
  exact he

theorem binary_event (p : G → Law V) (hr : ∀ i, Reads (T i) (X i)) (h : ReadTwo T)
    (hb : Binary X) (A : (G → V) → Prop) (z t : ℝ)
    (ha : ∀ x, A x → z * t ≤ z * count X x) :
    (joint p).prob A ≤ exp (((exp z - 1) * (joint p).E (count X) - z * t) / 16) := by
  apply ((joint p).tail_exp (fun x => z / 16 * count X x) A (z/16*t) (fun x hx =>
    by linarith only [ha x hx])).trans
  apply exp_le_exp.mpr
  linarith only [binary_log p hr h hb z]

theorem binary_upper (p : G → Law V) (hr : ∀ i, Reads (T i) (X i)) (h : ReadTwo T)
    (hb : Binary X) {y : ℝ} (hy : 1 ≤ y) :
    (joint p).prob (fun x => y * (joint p).E (count X) ≤ count X x) ≤
      exp (-(joint p).E (count X) * entropy y / 16) := by
  apply (binary_event p hr h hb _ (log y) _ (fun x hx =>
    mul_le_mul_of_nonneg_left hx (log_nonneg hy))).trans
  rw [exp_log (one_pos.trans_le hy),entropy]
  exact le_of_eq (by ring_nf)

theorem binary_lower (p : G → Law V) (hr : ∀ i, Reads (T i) (X i)) (h : ReadTwo T)
    (hb : Binary X) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (joint p).prob (fun x => count X x ≤ y * (joint p).E (count X)) ≤
      exp (-(joint p).E (count X) * entropy y / 16) := by
  rcases hy.eq_or_lt with he|hp
  · subst y
    let m := (joint p).E (count X)
    have ht : Tendsto (fun z : ℝ => exp (((exp z - 1) * m - z * (0*m)) / 16)) atBot
        (𝓝 (exp (-m * entropy 0 / 16))) := by
      simpa [entropy] using (((tendsto_exp_atBot.sub_const 1).mul_const m).div_const 16).rexp
    exact ge_of_tendsto' ht (fun z => binary_event p hr h hb _ z (0*m)
      fun x hx => by
        have hn : 0 ≤ count X x := sum_nonneg fun i _ => by
          rcases hb i x with hz|hz <;> simp [hz]
        simp only [zero_mul] at hx ⊢
        rw [le_antisymm hx hn])
  apply (binary_event p hr h hb _ (log y) _ (fun x hx =>
    mul_le_mul_of_nonpos_left hx (log_nonpos hy hy'))).trans
  rw [exp_log hp,entropy]
  exact le_of_eq (by ring_nf)

end

end Readers
end Toth
