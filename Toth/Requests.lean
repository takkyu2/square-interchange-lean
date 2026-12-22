module

public import Toth.PairAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Selecting one ordered pair inside a specific loop or active marked interval, before any local comparison. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit


open Cycles

def position (p : Site → Site) (z x : Site) :=
  if h : Reach p z x then Nat.find h else 0

theorem position_eq {p : Site → Site} {z x : Site} (h : Reach p z x) :
    p^[position p z x] z = x := by
  rw [position,dite_eq_left h]
  exact Nat.find_spec h

theorem position_inj {p : Site → Site} {z : Site} {J : Finset Site}
    (h : ∀ x ∈ J, Reach p z x) : InjOn (position p z) J := by
  intro x hx y hy e
  exact (position_eq (h x hx)).symm.trans (e.symm ▸ position_eq (h y hy))

def RankRequest (s : ℝ) (m i b k : ℕ) (x y : Site) (ω : Sample) :=
  let I := cell (m+i)
  let p := plane s ω
  ∃ L ⊆ loops p I b Set.univ, L.card = k ∧
    (∀ C ∈ L, Spread m i (C ∩ I) ∧ rankShare s (m+i) b k ω ≤ weightC I C) ∧
    ∃ C ∈ L, ∃ z ∈ C, splitAt (C ∩ I) m i (position p z) x y

def ArcRequest (s : ℝ) (m i : ℕ) (x y : Site) (w : World) :=
  ∃ a : Site, Spread m i (crew s a (cell (m+i)) w) ∧
    splitAt (crew s a (cell (m+i)) w) m i (position (plane s w.1) a) x y

variable {s : ℝ} {m i b k : ℕ} {ω : Sample} {w : World} {a x y : Site}

theorem RankRequest.near (h : RankRequest s m i b k x y ω) :
    x ∈ cell (m+i) ∧ y ∈ cell (m+i) ∧ x ≠ y ∧ nearby m i x y := by
  obtain ⟨_,_,_,_,_,_,_,_,hx,hy,hn,he,_⟩ := h
  exact ⟨(Finset.mem_inter.mp hx).2,(Finset.mem_inter.mp hy).2,fun h => by
    subst y; exact (lt_irrefl _ he),hn⟩

theorem ArcRequest.near (h : ArcRequest s m i x y w) :
    x ∈ cell (m+i) ∧ y ∈ cell (m+i) ∧ x ≠ y ∧ nearby m i x y := by
  obtain ⟨_,e,hx,hy,hn,he,_⟩ := h
  exact ⟨e.member hx,e.member hy,fun h => by subst y; exact (lt_irrefl _ he),hn⟩

theorem rank_pay (hi : 2 ≤ i) (hk : 1 ≤ k) (Z : Site → Site → ℝ)
    (h : ∀ x y, 0 ≤ Z x y ∧ (RankRequest s m i b k x y ω →
      rankShare s (m+i) b k ω ≤ Z x y)) :
    rankShare s (m+i) b k ω ^ 3 ≤ 2*vol i * gainS s m i b ω +
      mult i * pairAvg (cell (m+i)) Z := by
  let I := cell (m+i)
  let p := plane s ω
  let L := loops p I b Set.univ
  let r := place I L k
  have nn := pair_nonneg (I := I) (f := Z) (fun x _ y _ => (h x y).1)
  have vp := vol_pos (m+i)
  have e := mul_nonneg (mult_pos i).le nn
  have f := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (vol_pos i).le)
    (gainS_nn s m i b ω)
  change (r/vol (m+i))^3 ≤ _
  rcases (show 0 ≤ r from place_nn ..).eq_or_lt with z|z
  · rw [← z,zero_div,zero_pow (by decide : 3 ≠ 0)]
    exact add_nonneg f e
  obtain ⟨G,hG,ng,rc⟩ := place_extract z le_rfl
  have nc (C) (hc : C ∈ G) : r/vol (m+i) ≤ weightC I C := by
    rw [weight_eq,show (I.card:ℝ) = vol (m+i) from cell_vol _]
    exact div_le_div_of_nonneg_right (rc _ hc) vp.le
  by_cases g : ∀ C ∈ G, balanced i (fun u => weightC (box m u) C)
  · have hg (C) (hC : C ∈ G) := cycle_spread (g _ hC)
    obtain ⟨C,hC⟩ := card_pos.mp (show 0 < G.card from ng.symm ▸ hk)
    obtain ⟨o,hz⟩ := (mem_loops.mp (hG hC)).2.1
    have inj : InjOn (position p o) (↑(C ∩ I) : Set Site) :=
      position_inj (fun x hx => ((mem_loop o x p).mp (by
        rw [(about (hG hC) hz).1]; exact (Finset.mem_inter.mp hx).1)).2)
    have u := (nc C hC)
    rw [weight_eq,show (I.card:ℝ) = vol (m+i) from cell_vol _] at u
    have kpos : 0 < ((C ∩ I).card:ℝ)/vol (m+i) := (div_pos z vp).trans_le u
    let c := ((C ∩ I).card:ℝ)/vol (m+i)
    let R := r/vol (m+i)
    let Y := offer m i (C ∩ I) (position p o)
    have upper : R/c * pairAvg I Y ≤ pairAvg I Z := by
      unfold pairAvg
      simp only [mul_expect]
      apply Finset.expect_le_expect
      intro x _
      apply Finset.expect_le_expect
      intro y _
      unfold Y offer
      split
      · rename_i hx
        rw [show ((C ∩ I).card:ℝ)/vol (m+i) = c from rfl,div_mul_cancel₀ _ kpos.ne']
        exact (h x y).2 ⟨G,hG,ng,fun D hd => ⟨hg _ hd,nc _ hd⟩,C,hC,o,hz,hx⟩
      rw [mul_zero]
      exact (h x y).1
    have m1 : 0 ≤ R := div_nonneg (place_nn ..) vp.le
    have m2 : R ≤ c := u
    have m3 := pair_cube (hg C hC) hi inj
    have m4 := mul_le_mul_of_nonneg_left m3 (div_nonneg m1 kpos.le)
    change R/c * c^3 ≤ R/c * (mult i * pairAvg I Y) at m4
    refine le_add_of_nonneg_of_le f ?_
    calc
      R^3 = R*R^2 := pow_succ' R 2
      _ ≤ R*c^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m1 m2 _) m1
      _ = R/c*c^3 := by have : 0 < c := kpos; field_simp
      _ ≤ _ := m4.trans (by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left upper (mult_pos _).le)
  push Not at g
  obtain ⟨C,hC,he⟩ := g
  exact le_add_of_le_of_nonneg ((pow_le_pow_left₀ (div_nonneg z.le vp.le) (nc C hC) 3).trans
    (unbalancedS (hG hC) he)) e


theorem crew_order (hw : Proper s w) (I : Finset Site) (a : Site) :
    InjOn (position (plane s w.1) a) (↑(crew s a I w) : Set Site) := by
  apply position_inj
  intro x hx
  obtain ⟨n,_,hm⟩ := (starts_iff hw).mp (mem_filter.mp hx).2
  obtain ⟨j,_,e⟩ := mem_middle.mp hm
  exact ⟨j+1,e⟩

theorem arc_pay (hi : 2 ≤ i) (hw : Proper s w) (Z : Site → Site → ℝ)
    (h : ∀ x y, 0 ≤ Z x y ∧ (ArcRequest s m i x y w →
      percentage s (cell (m+i)) x w ≤ Z x y)) :
    avg (cell (m+i)) (portion s (cell (m+i))) w ≤
      2*vol i * gainT s m i w + mult i * pairAvg (cell (m+i)) Z := by
  let I := cell (m+i)
  let U := roots s I w
  let B := fun a => balanced i (fun u => share s (box m u) a w)
  let G := U.filter B
  let Y := fun a => offer m i (crew s a I w) (position (plane s w.1) a)
  have z (x y) : (∑ a ∈ G, Y a x y) ≤ Z x y := by
    let p := previous s false x w
    by_cases hp : p ∈ G
    · rw [Finset.sum_eq_single_of_mem p hp]
      · unfold Y offer
        split
        · rename_i e
          have k : active s x w := (mem_filter.mp e.1).2.1
          have g := (h x y).2 ⟨p,arc_spread (mem_filter.mp hp).2,e⟩
          rw [percentage,ite_eq_left k,crew_card,cell_vol] at g
          exact g
        exact (h x y).1
      intro a _ he
      exact ite_eq_right fun e => he ((mem_filter.mp e.1).2.2).symm
    have hn : ∀ a ∈ G, Y a x y = 0 := by
      intro a ha
      refine ite_eq_right fun e => hp ?_
      have t : p = a := (mem_filter.mp e.1).2.2
      rwa [t]
    rw [Finset.sum_eq_zero hn]
    exact (h x y).1
  have k : (∑ a ∈ G, pairAvg I (Y a)) ≤ pairAvg I Z := by
    unfold pairAvg
    rw [← expect_sum_comm]
    refine expect_le_expect fun x _ => ?_
    rw [← expect_sum_comm]
    exact expect_le_expect fun y _ => z x y
  rw [share_sum_eq s (Finset.Subset.refl (cell (m+i))) w]
  have e := Finset.sum_filter_add_sum_filter_not (s := U) B (fun a => share s I a w ^ 3)
  change (∑ a ∈ U, share s I a w ^ 3) ≤ _
  rw [← e,add_comm]
  refine add_le_add (unbalancedT ..) (le_trans ?_ (mul_le_mul_of_nonneg_left k (mult_pos i).le))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  have hsp := arc_spread (mem_filter.mp ha).2
  rw [crew_card,show (I.card:ℝ) = vol (m+i) from cell_vol _]
  exact pair_cube hsp hi (crew_order hw _ _)

end Bands
end Marks
end Toth
