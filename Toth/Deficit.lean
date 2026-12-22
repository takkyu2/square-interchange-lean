module

public import Toth.Extract

/-! A simultaneous exponential bound for a prescribed list of deficient gaps on the resampled walls. -/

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
variable {m L : ℕ} {Y : Finset Site → ℕ}

def width (a : ℝ) (j : ℕ) := a * exp (-(j:ℝ))

def significant (s : ℝ) (A : Finset Site) (n : ℕ) (a : ℝ) (j : ℕ) :=
  if j = 0 then (univ : Set Sample) else failed s n (width a (j-1)) A

def noticeable (s : ℝ) (W : Group) (n : ℕ) (a : ℝ) (Y : Finset Site → ℕ) :=
  ⋂ A ∈ W, significant s A n a (Y A)

structure Mesh (s : ℝ) (W : Group) (m n : ℕ) (a : ℝ) : Prop where
  pos : 0 < a
  mpos : 1 ≤ m
  size : ∀ A ∈ W, (walls A).card + 1 ≤ m
  value : pieces s * (((m:ℝ) * n)^2 * (2*a)) * exp 1 ≤ 1
  apart : Separate W

theorem sig_meas (s : ℝ) (A : Finset Site) (n : ℕ) (a : ℝ) (j : ℕ) :
    MeasurableSet (significant s A n a j) := by
  unfold significant
  split
  · exact .univ
  exact (clean_meas ..).compl

theorem sig_local (s : ℝ) (A : Finset Site) (n : ℕ) (a : ℝ) (j : ℕ) :
    OnEdges (walls A) (fun ω => ω ∈ significant s A n a j) := by
  unfold significant
  split
  · intro _ _ _;rfl
  exact failed_local s _ _ A

theorem Mesh.rare (h : Mesh s W m n a) (l : A ∈ W) (j : ℕ) :
    (law s).real (significant s A n a j) ≤ exp (-(j:ℝ)) := by
  rcases j with _|j
  · simp [significant]
  rw [significant,ite_eq_right (by omega),Nat.succ_sub_one]
  have v := h.pos
  refine (failed_bound (by unfold width;positivity) s n A).trans ?_
  have u := h.size A l
  calc
    _ ≤ pieces s * (((m:ℝ)*n)^2 * (2*width a j)) := by
      have x : 0 ≤ width a j := by unfold width;positivity
      gcongr;omega
    _ = (pieces s * (((m:ℝ)*n)^2 * (2*a)) * exp 1)*exp (-((j+1:ℕ):ℝ)) := by
      rw [mul_assoc _ (exp 1),← exp_add,Nat.cast_add,Nat.cast_one,
        show (1:ℝ) + -((j:ℝ)+1) = -j by ring]
      unfold width
      ring
    _ ≤ _ := mul_le_of_le_one_left (exp_pos _).le h.value

theorem Mesh.profile (h : Mesh s W m n a) (Y : Finset Site → ℕ) :
    (law s).real (noticeable s W n a Y) ≤ exp (-(∑ A ∈ W, (Y A : ℝ))/m) := by
  obtain ⟨H,z,t,w⟩ := thinner h.apart h.size Y
  have e : noticeable s W n a Y ⊆ noticeable s H n a Y := by
    intro ω u
    exact mem_iInter₂.mpr fun A k => mem_iInter₂.mp u A (z k)
  refine (measureReal_mono e (measure_ne_top _ _)).trans ?_
  rw [noticeable,simultaneous s t (fun _ _ => sig_meas ..) (fun A _ => sig_local s A n a _)]
  refine (Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg)
    (fun A l => h.rare (z l) (Y A))).trans ?_
  have k : 0 < (m:ℝ) := by exact_mod_cast h.mpos
  rw [← Real.exp_sum,Finset.sum_neg_distrib,exp_le_exp,le_div_iff₀ k,neg_mul,neg_le_neg_iff,mul_comm]
  exact_mod_cast w

theorem Mesh.conditional (h : Mesh s W m n a) (i : ∀ A ∈ W, walls A ⊆ F)
    (ω : Sample) (Y : Finset Site → ℕ) :
    law s {ζ | replace F ω ζ ∈ noticeable s W n a Y} ≤
      ENNReal.ofReal (exp (-(∑ A ∈ W, (Y A : ℝ))/m)) := by
  refine le_trans (measure_mono ?_) ((ofReal_measureReal (μ := law s) (s := noticeable s W n a Y)).symm.le.trans
    (ENNReal.ofReal_le_ofReal (h.profile Y)))
  intro ζ p
  apply mem_iInter₂.mpr
  intro A u
  have e := sig_local s A n a (Y A) (replace F ω ζ) ζ
    (fun _ _ d => by simp [replace,i A u d])
  exact Eq.mp e (mem_iInter₂.mp p A u)
end Renewal
end Account
end Room
end Trace
end Toth
