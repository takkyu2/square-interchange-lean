module

public import Toth.Dormant

/-! A request to split requires two active cut strands. Both sides have to leave every covered region. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit

namespace Cover


open Cycles

variable {s : ℝ} {x y : Site} {ω ξ : Sample} {W J A : Finset Site} {m i b k H : ℕ}
  {η : Mask} {v : ℝ}

theorem witness (h : enough J i A) (hx : x ∈ J) : A.Nonempty := by
  apply Finset.card_pos.mp
  have e := Finset.card_pos.mpr (show J.Nonempty from ⟨x,hx⟩)
  by_contra! l
  rw [enough,show A.card = 0 by omega,mul_zero] at h
  omega

theorem Dormant.no_rank (d : Dormant W x y (plane s ω)) (small : covered m i W)
    (hx : x ∈ W) (hy : y ∈ W) (ne : x ≠ y) : ¬RankRequest s m i b k x y ω := by
  rintro ⟨L,u,_,w,C,fC,a,ha,g₁,g₂,_,o,both⟩
  let p := plane s ω
  have xC := (Finset.mem_inter.mp g₁).1
  have yC := (Finset.mem_inter.mp g₂).1
  obtain ⟨hb,hp,_⟩ := about (u fC) ha
  obtain ⟨N,mN⟩ : ∃ N : ℕ, minimalPeriod p a = N+1 := ⟨minimalPeriod p a-1,by
    change 0 < minimalPeriod p a at hp;omega⟩
  have z : C ⊆ loop p a := hb.ge
  have c := cut_loop mN (z xC) (z yC) o
  obtain ⟨t₁,t₂⟩ := both W ((w _ fC).1.small small)
  rcases d with d|d|d|d
  · exact (d.blocks hx ne).2.2 (by rw [(about (u fC) xC).1]; exact yC)
  · exact (d.blocks hy ne.symm).2.2 (by rw [(about (u fC) yC).1];exact xC)
  · obtain ⟨b,hb⟩ := witness t₂ g₁
    obtain ⟨e,k⟩ := out_right hy c (fun _ h => (pos_loop (z (Finset.mem_inter.mp h).1)).2) hb
    obtain ⟨j,l⟩ := pos_loop (z (Finset.mem_inter.mp e).1)
    exact (Finset.mem_sdiff.mp hb).2 ((d.blocks hx ne).2.1
      (l ▸ c.closed (period_iff.mp mN).2 (by omega) k))
  obtain ⟨b,hb⟩ := witness t₁ g₁
  exact (Finset.mem_sdiff.mp hb).2 ((d.blocks hy ne.symm).2.1
    (within hx c (fun _ h => (pos_loop (z (Finset.mem_inter.mp h).1)).2) hb).2)

theorem Dormant.no_arc (d : Dormant W x y (plane s ω)) (small : covered m i W)
    (hx : x ∈ W) (hy : y ∈ W) (ne : x ≠ y) (p : Proper s (ω,η)) (darkW : η ∈ dark W) :
    ¬ArcRequest s m i x y (ω,η) := by
  rintro ⟨a,t,g₁,g₂,_,o,both⟩
  obtain ⟨n,ha,hx'⟩ := (starts_iff p).mp (Finset.mem_filter.mp g₁).2
  have u : crew s a (cell (m+i)) (ω,η) ⊆ Marks.middle (plane s ω) a n := crew_in p ha
  have c := cut_middle ha p.1.injective hx' (u g₂) o
  rcases d with d|d|d|d
  · exact d.not_middle hx ne darkW ha hx'
  · exact d.not_middle hy ne.symm darkW ha (u g₂)
  · have j := pos_middle ha hx'
    have e := c.exterior j.2.1 j.1 (.inl le_rfl)
    rw [j.2.2] at e
    exact d.not_middle hx ne darkW (c.arc ha) e
  obtain ⟨b,hb⟩ := witness (both W (t.small small)).1 g₁
  exact (Finset.mem_sdiff.mp hb).2 ((d.blocks hy ne.symm).2.1
    (within hx c (fun _ h => (pos_middle ha (u h)).2.2) hb).2)

theorem Dormant.vacuous (d : Dormant W x y (plane s ω)) (small : covered m i W)
    (hx : x ∈ W) (hy : y ∈ W) (ne : x ≠ y) : Outcome s m i H W x y ω ξ v where
  rank _ _ _ _ _ _ _ r := (d.no_rank small hx hy ne r).elim
  arc _ _ _ _ _ p _ h r := (d.no_arc small hx hy ne p (by
    by_contra u;exact h (.inl u)) r).elim

end Cover
end Bands
end Marks
end Toth
