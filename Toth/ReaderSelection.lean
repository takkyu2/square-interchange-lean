module

public import Toth.ReaderGibbs

/-! Randomly selecting readers. For multiplicity two the interpolation formula is exact. -/

@[expose] public section

namespace Toth

namespace Readers

open Finset Function Real

noncomputable section

variable {G V : Type*} [Fintype G] [Fintype V] [DecidableEq G]
  {p : G → Law V} {i j : G} {f g : (G → V) → ℝ}

variable {I : Type*} [Fintype I] [DecidableEq I]

def coin : Law Bool where
  mass _ := 1 / 2
  nonneg _ := by norm_num
  norm := by norm_num [Fintype.sum_bool]

def sampleHalf (I : Type*) [Fintype I] [DecidableEq I] := joint fun _ : I => coin

def hit (s : Finset I) (b : I → Bool) : ℝ := if ∃ i ∈ s, b i = true then 1 else 0

theorem two_hits {s : Finset I} (hs : s.card ≤ 2) :
    (s.card : ℝ) = 4 * (sampleHalf I).E (hit s) - hit s (fun _ => true) := by
  have h : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases h with he | he | he
  · obtain rfl := card_eq_zero.mp he
    unfold hit
    simp
  · obtain ⟨a,rfl⟩ := card_eq_one.mp he
    unfold sampleHalf
    rw [← joint_refresh _ a (hit {a})]
    have hz : refresh (fun _ : I => coin) a (hit {a}) = fun _ => 1 / 2 := by
      funext x
      norm_num [refresh,coin,Law.E,hit,Fintype.sum_bool]
    rw [hz,Law.const]
    norm_num [hit]
  · obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp he
    unfold sampleHalf
    rw [← joint_refresh _ a (hit {a,b}),← joint_refresh _ b]
    have hz : refresh (fun _ : I => coin) b (refresh (fun _ => coin) a (hit {a,b})) =
        fun _ => 3 / 4 := by
      funext x
      norm_num [refresh,coin,Law.E,hit,Fintype.sum_bool,update_of_ne hab.symm,hab]
    rw [hz, Law.const]
    norm_num [hit,hab]

def users (T : I → (G → V) → Finset G) (x : G → V) (j : G) :=
  univ.filter fun i => j ∈ T i x

def together (T : I → (G → V) → Finset G) (b : I → Bool) (x : G → V) :=
  (univ.filter fun i => b i = true).biUnion fun i => T i x

def ReadTwo (T : I → (G → V) → Finset G) : Prop :=
  ∀ x j, (users T x j).card ≤ 2

variable {T : I → (G → V) → Finset G} {X : I → (G → V) → ℝ}

omit [Fintype G] [Fintype V] [DecidableEq I] in
theorem together_reads (h : ∀ i, Reads (T i) (X i)) (b : I → Bool) :
    Reads (together T b) (fun _ => 0) := by
  refine ⟨?_,fun _ _ _ _ => rfl⟩
  intro x j hj a
  apply Finset.biUnion_congr rfl
  intro i hi
  exact (h i).same x j (fun h' => hj (mem_biUnion.mpr ⟨i,hi,h'⟩)) a

omit [Fintype G] [Fintype V] [DecidableEq I] in
theorem together_hit (T : I → (G → V) → Finset G) (b : I → Bool) (x : G → V) (j : G) :
    (if j ∈ together T b x then (1:ℝ) else 0) = hit (users T x j) b := by
  simp [together, hit, users, and_comm]

omit [Fintype V] [DecidableEq I] in
theorem total_count (T : I → (G → V) → Finset G) (x : G → V) (U : G → ℝ) :
    (∑ i, ∑ j ∈ T i x, U j) = ∑ j, ((users T x j).card : ℝ) * U j := by
  calc
    _ = ∑ i, ∑ j, (if j ∈ T i x then (1:ℝ) else 0) * U j := by
      simp [ite_mul,Finset.sum_ite_mem]
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_mul,sum_boole,users]

omit [Fintype V] [DecidableEq I] in
theorem half_count (T : I → (G → V) → Finset G) (b : I → Bool) (x : G → V) (U : G → ℝ) :
    (∑ j ∈ together T b x, U j) = ∑ j, hit (users T x j) b * U j := by
  simp [← together_hit,ite_mul,Finset.sum_ite_mem]

omit [Fintype V] in
theorem count_exact (h : ReadTwo T) (x : G → V) (U : G → ℝ) :
    (∑ i, ∑ j ∈ T i x, U j) =
      4 * (sampleHalf I).E (fun b => ∑ j ∈ together T b x, U j) -
      ∑ j ∈ together T (fun _ => true) x, U j := by
  rw [total_count]
  simp only [half_count]
  rw [Law.sum _ _ (fun j b => hit (users T x j) b * U j),mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [two_hits (h x j),Law.mul_const]
  ring

theorem Law.flip {Ω A : Type*} [Fintype Ω] [Fintype A]
    (P : Law Ω) (Q : Law A) (Z : Ω → A → ℝ) :
    P.E (fun x => Q.E (Z x)) = Q.E (fun y => P.E fun x => Z x y) := by
  simp only [Law.E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem bills_exact (h : ReadTwo T) (p : G → Law V) (f : (G → V) → ℝ)
    (U : (G → V) → G → ℝ) :
    (∑ i, bill p f U (T i)) =
      4 * (sampleHalf I).E (fun b => bill p f U (together T b)) -
      bill p f U (together T (fun _ => true)) := by
  let Y (x : G → V) (b : I → Bool) := f x * ∑ j ∈ together T b x, U x j
  have he (x : G → V) : (∑ i, f x * ∑ j ∈ T i x, U x j) =
      4 * (sampleHalf I).E (Y x) - Y x (fun _ => true) := by
    unfold Y
    rw [← mul_sum, count_exact h x (U x), Law.const_mul]
    ring
  unfold bill
  rw [← Law.sum _ _ (fun i x => f x * ∑ j ∈ T i x, U x j)]
  simp_rw [he]
  rw [Law.sub,Law.const_mul, Law.flip _ _ Y]

theorem bills_le {s : Finset G} {U W : (G → V) → G → ℝ} {C : (G → V) → ℝ}
    (l : Ledger p s f U W C) (hf : ∀ x, 0 < f x) (hn : (joint p).E f = 1)
    (hr : ∀ i, Reads (T i) (X i)) (h : ReadTwo T) :
    (∑ i, bill p f U (T i)) ≤ 16 * KL (joint p) f := by
  rw [bills_exact h]
  have ha := (sampleHalf I).mono fun b => l.upper hf hn (together_reads hr b)
  rw [Law.const] at ha
  have hb := l.nonneg hf hn (together_reads hr (fun _ => true))
  linarith only [ha,hb]

end

end Readers
end Toth
