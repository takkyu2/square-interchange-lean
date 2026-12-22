module

public import Toth.Payment
public import Toth.Escape
public import Toth.Speed
import Mathlib.Tactic.FieldSimp

/-! Counting all ordered pairs by the receiver on the plane. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Trace

variable {s : ℝ} {ω : Sample} {d : Dir} {k j : Index} {r l N : ℕ} {x y : Site}

theorem coord_neg (d : Dir) (x : Site) : coord d (-x) = -coord d x :=
  neg_eq_of_add_eq_zero_right (by rw [← coord_add,add_neg_cancel,coord_zero]) |>.symm

theorem Active.from_offset (h : Active s (shift (-x) ω) 0 d k) :
    Active s ω (-x) d k := by
  have e : Through s (shift (-x) ω) 0 d 1 k :=
    ⟨h,_,.refl,by simp [landing,coord_move]⟩
  rw [offset_through,zero_add] at e
  exact e.1

theorem Seen.at_origin (h : Seen s (shift (-x) ω) d r k x) :
    ∃ m, Track s ω (above d (coord d (-x))) (landing (-x) d k) (base 0) m := by
  obtain ⟨_,_,i,hi⟩ := h
  have ht := (offset_track s (-x) ω (offset_above (-x) 0 d) (landing 0 d k) (base x) i).mp
    (by rw [coord_zero];exact hi)
  rw [offset_landing,zero_add,show offset (-x) (base x) = base 0 by
    change base (x + -x) = _; rw [add_neg_cancel]] at ht
  exact ⟨i,ht⟩

theorem Late.at_origin (h : Late s (shift (-x) ω) d r l k x j) :
    ∃ m, Track s ω (above d (coord d (-x))) (landing (-x) d k) (landing 0 d j) m := by
  obtain ⟨_,_,_,i,hi⟩ := h
  have ht := (offset_track s (-x) ω (offset_above (-x) 0 d) (landing 0 d k) (landing x d j) i).mp
    (by rw [coord_zero];exact hi)
  rw [offset_landing,offset_landing,zero_add,add_neg_cancel] at ht
  exact ⟨i,ht⟩

theorem uniq_recipients {p : Point} {a b : ℕ} (hx : Active s (shift (-x) ω) 0 d k)
    (hy : Active s (shift (-y) ω) 0 d j) (hxy : coord d x = coord d y)
    (h : Track s ω (above d (coord d (-x))) (landing (-x) d k) p a)
    (g : Track s ω (above d (coord d (-y))) (landing (-y) d j) p b) :
    x = y ∧ k = j := by
  have eq : coord d (-y) = coord d (-x) := by rw [coord_neg,coord_neg,hxy]
  have hm := hy.from_offset.inlet
  rw [eq] at hm g
  obtain ⟨he,hk⟩ := landing_injective (h.recover hx.from_offset.inlet g hm).1
  exact ⟨neg_injective he,hk⟩

theorem base_capacity (s : ℝ) (d : Dir) (r l N : ℕ) (ω : Sample) (D : Finset (Index × Site)) :
    (∑ a ∈ D, amount s d r l N (.inl a) (shift (-a.2) ω)) ≤ 4*r * bill s r l N ω := by
  let f (a : Index × Site) := coord d a.2
  let S := Finset.Icc (1:ℤ) (4*r)
  let P (a : Index × Site) := Seen s (shift (-a.2) ω) d r a.1 a.2
  have mem : ∀ a, P a → f a ∈ S := by
    intro a ha
    have h := ha.2.1
    simp only [f,S,Finset.mem_Icc]
    simp only [slabSites,mem_ofPred_eq] at h
    omega
  have uni : ∀ a, P a → ∀ b, P b → f a = f b → a = b := by
    rintro ⟨k,x⟩ (ha : Seen ..) ⟨j,y⟩ (hb : Seen ..) e
    obtain ⟨i,hi⟩ := ha.at_origin
    obtain ⟨m,hm⟩ := hb.at_origin
    obtain ⟨rfl,rfl⟩ := uniq_recipients ha.1 hb.1 e hi hm
    rfl
  have card : S.card = 4*r := by rw [Int.card_Icc]; omega
  have inv (z : Site) : shift z (shift (-z) ω) = ω := by
    simpa using Direction.shift_cancel (-z) ω
  have lim := capacity (D := D) f P (bill_nonneg s r l N ω) mem uni
  rw [card] at lim
  simpa only [P,amount,inv,Nat.cast_mul,Nat.cast_ofNat] using lim

theorem late_capacity (s : ℝ) (d : Dir) (r l N : ℕ) (ω : Sample) (D : Finset (Index × Site × Index)) :
    (∑ a ∈ D, amount s d r l N (.inr a) (shift (-a.2.1) ω)) ≤ tally s 0 d r l ω := by
  let f (a : Index × Site × Index) := a.2.2
  let P (a : Index × Site × Index) := Late s (shift (-a.2.1) ω) d r l a.1 a.2.1 a.2.2
  have mem : ∀ a, P a → f a ∈ fast s ω 0 d r l := by
    intro a ha
    have e := ha.2.2.1
    rw [offset_quick,add_neg_cancel] at e
    exact mem_fast.mpr e
  have uni : ∀ a, P a → ∀ b, P b → f a = f b → a = b := by
    rintro ⟨k,x,t⟩ (ha : Late ..) ⟨j,y,u⟩ (hb : Late ..) (e : t = u)
    subst u
    obtain ⟨i,hi⟩ := ha.at_origin
    obtain ⟨m,hm⟩ := hb.at_origin
    obtain ⟨rfl,rfl⟩ := uniq_recipients ha.1 hb.1 (ha.2.1.trans hb.2.1.symm) hi hm
    rfl
  simpa only [P,amount,tally,mul_one] using capacity (D := D) f P (one_pos.le : (0:ℝ) ≤ 1) mem uni

theorem origin_capacity (s : ℝ) (d : Dir) (r l N : ℕ) (ω : Sample) (D : Finset Note) :
    (∑ a ∈ D, amount s d r l N a (shift (sender a) ω)) ≤
      4*r * bill s r l N ω + tally s 0 d r l ω := by
  rw [← Finset.toLeft_disjSum_toRight (u := D),Finset.sum_disjSum]
  exact add_le_add (base_capacity ..) (late_capacity ..)

theorem count_pairs_dir (s : ℝ) (hs : 0 < s) (d : Dir) (hr : 1 ≤ r) (hl : 1 ≤ l) (N : ℕ) :
    intensity s d (4*r) ≤ quickMean s d r l + (4*r * (∫ ω, bill s r l N ω ∂law s) +
      quickMean s d r l) := by
  have hi := (integrable_bill s hs r l N).const_mul ((4:ℝ)*r)
  have ht := integrable_tally s 0 d r l
  have h := transport s sender (amount s d r l N) (integrable_amount s hs d r l N)
    (amount_nonneg s d r l N) (integrable_count s 0 d (4*r)) (count_nonneg s 0 d (4*r))
    ht (fun _ => Nat.cast_nonneg _) (hi.add ht)
    ((ae_clean s hs).mono fun _ hw => cover_origin hw hr hl N s d)
    (ae_of_all _ fun _ _ => origin_capacity ..)
  simp only [Pi.add_apply] at h
  rw [integral_add hi ht,integral_const_mul] at h
  exact h

theorem count_pairs_flux (s : ℝ) (hs : 0 < s) (hr : 1 ≤ r) (hl : 1 ≤ l) (N : ℕ) :
    flux s (4*r) ≤ 2 * fastFlux s r l + 4*r * (∫ ω, bill s r l N ω ∂law s) := by
  have e := Finset.sum_le_sum (s := Finset.univ) fun d _ => count_pairs_dir s hs d hr hl N
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    show Fintype.card Dir = 4 by decide,nsmul_eq_mul,Nat.cast_ofNat] at e
  unfold flux fastFlux
  linarith

theorem count_pairs (s : ℝ) (hs : 0 < s) : Transit.CountsPairs s (fastCount s) := by
  intro i l N hl
  have hr : 1 ≤ (2:ℕ)^i := one_le_pow₀ (by decide)
  have h := count_pairs_flux s hs hr hl N
  rw [mean_bill _ hs] at h
  rw [Transit.scale_eq,show (2:ℕ)^(i+2) = 4*2^i by ring,fastCount]
  push_cast at h
  apply (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^(i+2))).trans_eq
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  field_simp
  ring

end Trace
end Toth
