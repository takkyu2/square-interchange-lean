module

public import Toth.Screens

/-! Charge all failed height tests at once, for all incoming heights of the strip. -/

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

namespace Tube

open Planar Grid

namespace Fan

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

  {r a b : Point} {U W : Set Site} {V : Point → ℕ → Set Site}
  {i j k l m h : ℕ}

  {y z v t : ℤ} {w N : ℕ} {u : Site}

open Finset

def entries (s : ℝ) (n : ℕ) (ω : Sample) :=
  (range n).biUnion fun y => source s (64*n) y ω

theorem entries_iff : p ∈ entries s n ω ↔ ∃ y < n, p ∈ source s (64*n) y ω := by
  simp [entries]

theorem entry_sum (s : ℝ) (n : ℕ) (ω : Sample) :
    ((entries s n ω).card:ℝ) = ∑ y ∈ range n, Trace.count s (0,y) Frame.east (64*n) ω := by
  have l : Set.PairwiseDisjoint (Finset.range n : Set ℕ) (fun y => source s (64*n) y ω) := by
    intro i _ j _ e
    exact Finset.disjoint_left.mpr fun _ a b => e
      (Int.ofNat_inj.mp (Prod.mk.inj ((source_in a).1.symm.trans (source_in b).1)).2)
  rw [entries,Finset.card_biUnion l,Nat.cast_sum]
  simp_rw [amount]

def attempts (s : ℝ) (n w : ℕ) (v : ℤ) (ω : Sample) (j y : ℕ) :=
  (upwards s (64*n) (screen n w j) y v ω ∪
    downwards s (64*n) (screen n w j) y v ω).image fun p => (p,j)

def portion (s : ℝ) (n w : ℕ) (v : ℤ) (j y : ℕ) (ω : Sample) :=
  ((upwards s (64*n) (screen n w j) y v ω).card:ℝ) +
  ((downwards s (64*n) (screen n w j) y v ω).card:ℝ)

theorem attempts_le (s : ℝ) (n w : ℕ) (v : ℤ) (j y : ℕ) (ω : Sample) :
    ((attempts s n w v ω j y).card:ℝ) ≤ portion s n w v j y ω := by
  unfold attempts portion
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr (card_image_le.trans (card_union_le ..))

theorem screen_count (s : ℝ) (ω : Sample) (r : w*N ≤ n) (hn : 0 < n) (hw : 0 < w)
    (v₀ : 0 ≤ v) (v₁ : v ≤ 3*w) :
    (∑ y ∈ range n, Trace.count s (0,y) Frame.east (64*n) ω) * N ≤
      Grid.volume s 64 n Set.univ ω +
        ∑ j ∈ range N, ∑ y ∈ range n, portion s n w v j y ω := by
  let F := entries s n ω ×ˢ range N
  let G := (range N).biUnion fun j => (range n).biUnion (attempts s n w v ω j)
  have h : ((F \ G).card:ℝ) ≤ Grid.volume s 64 n Set.univ ω := by
    apply episode_bound (W := halfPlane) (V := band n w) hn
    rintro ⟨p,j⟩ l
    obtain ⟨a,b⟩ := mem_sdiff.mp l
    obtain ⟨a,k⟩ := mem_product.mp a
    obtain ⟨y,d,u⟩ := entries_iff.mp a
    have e := source_in u
    apply double (v := v) e (by omega) (by omega) r (mem_range.mp k) hw v₀ v₁
    intro t
    apply b
    rw [Qualifies,e.2.1] at t
    exact mem_biUnion.mpr ⟨j,k,mem_biUnion.mpr ⟨y,mem_range.mpr d,
      mem_image.mpr ⟨p,mem_union.mpr t,rfl⟩⟩⟩
  have l : (G.card:ℝ) ≤ ∑ j ∈ range N, ∑ y ∈ range n, portion s n w v j y ω := by
    have t : G.card ≤ ∑ j ∈ range N, ∑ y ∈ range n, (attempts s n w v ω j y).card :=
      card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)
    have e := (Nat.cast_le (α := ℝ)).mpr t
    simp only [Nat.cast_sum] at e
    exact e.trans (sum_le_sum fun _ _ => sum_le_sum fun _ _ => attempts_le ..)
  have f : F ⊆ (F \ G) ∪ G := by
    intro i a
    rw [Finset.mem_union,Finset.mem_sdiff]
    tauto
  have t := (Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card f).trans (card_union_le ..))
  rw [Nat.cast_add] at t
  rw [← entry_sum,← Nat.cast_mul]
  rw [show F.card = (entries s n ω).card * N by simp [F]] at t
  exact t.trans (add_le_add h l)

end Fan
end Tube
end Account
end Room
end Trace
end Toth
