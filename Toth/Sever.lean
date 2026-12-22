module

public import Toth.Visible

/-! How many exterior visits survive each side of an ordered cut. -/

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

variable {p : Site → Site} {a x y z : Site} {W I C D J : Finset Site}
  {b l m i n N : ℕ} {v d : ℝ}

def rest (J : Finset Site) (p : Site → Site) (a x y : Site) :=
  J \ front J (position p a) x y

theorem out_right (hy : y ∈ W)
    (c : Cutting p a x y (position p a x) (position p a y) N)
    (t : ∀ z ∈ J, p^[position p a z] a = z)
    (k : z ∈ rest J p a x y \ W) :
    z ∈ J ∧ (position p a z ≤ position p a x ∨ position p a y < position p a z) := by
  obtain ⟨r,w⟩ := Finset.mem_sdiff.mp k
  obtain ⟨h,g⟩ := Finset.mem_sdiff.mp r
  have e : position p a y ≠ position p a z := by
    intro v
    have s := c.right
    rw [v,t _ h] at s
    exact w (s.symm ▸ hy)
  refine ⟨h,?_⟩
  by_contra q
  exact g (Finset.mem_filter.mpr ⟨h,by omega⟩)

theorem within (hx : x ∈ W)
    (c : Cutting p a x y (position p a x) (position p a y) N)
    (t : ∀ z ∈ J, p^[position p a z] a = z)
    (k : z ∈ front J (position p a) x y \ W) :
    z ∈ J ∧ z ∈ loop (switched p x y) y := by
  obtain ⟨r,w⟩ := Finset.mem_sdiff.mp k
  obtain ⟨h,g,u⟩ := Finset.mem_filter.mp r
  have e : position p a x ≠ position p a z := by
    intro v
    have s := c.left
    rw [v,t _ h] at s
    exact w (s.symm ▸ hx)
  refine ⟨h,?_⟩
  exact (t z h) ▸ c.inner (lt_of_le_of_ne g e) u

theorem inside_count (hx : x ∈ W)
    (c : Cutting p a x y (position p a x) (position p a y) N)
    (t : ∀ z ∈ J, p^[position p a z] a = z)
    (k : enough J i (front J (position p a) x y \ W))
    (hi : J ⊆ cell n) (r : d ≤ J.card/vol n) :
    visible W (cell n) (d/penalty i * vol n) (loop (switched p x y) y) := by
  refine split_bound k r fun z hz => ?_
  obtain ⟨m,b⟩ := within hx c t hz
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨b,hi m⟩,(Finset.mem_sdiff.mp hz).2⟩

theorem outside_count (hy : y ∈ W) (k : minimalPeriod p a = N+1)
    (c : Cutting p a x y (position p a x) (position p a y) N)
    (t : J ⊆ loop p a)
    (h : enough J i (rest J p a x y \ W))
    (hi : J ⊆ cell n) (r : d ≤ J.card/vol n) :
    visible W (cell n) (d/penalty i * vol n) (loop (switched p x y) x) := by
  refine split_bound h r fun z hz => ?_
  obtain ⟨m,e⟩ := out_right hy c (fun _ h => (pos_loop (t h)).2) hz
  obtain ⟨u,v⟩ := pos_loop (t m)
  have l : p^[N+1] a = a := (period_iff.mp k).2
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨v ▸ c.closed l (by omega) e,hi m⟩,
    (Finset.mem_sdiff.mp hz).2⟩

theorem preserved (hx : x ∉ C) (hy : y ∉ C)
    (f : C ∈ loops p (cell (m+i)) b Set.univ)
    (h : Spread m i (C ∩ cell (m+i))) (k : covered m i W)
    (r : d ≤ weightC (cell (m+i)) C) :
    C ∈ pool (switched p x y) (cell (m+i)) W b (d/penalty i * vol (m+i)) := by
  rw [weight_eq,cell_vol] at r
  obtain ⟨⟨a,ha,g⟩,e,l,v⟩ := mem_loops.mp f
  have y' : a ∈ C := by
    rw [← g]
    exact mem_self (by rw [← loop_card,g];exact Finset.card_pos.mpr e)
  refine Finset.mem_filter.mpr ⟨mem_loops.mpr ⟨⟨a,ha,?_⟩,e,l,v⟩,
    enough.dilute (survived (h.small k)) r⟩
  rw [← g] at y' hx hy
  exact (away y' hx hy).trans g

theorem pair_extra {L P : Finset Loop} (k : C ∈ L) (hx : x ∈ C) (hy : y ∈ C)
    (U : L ⊆ loops p I b Set.univ) (m : ∀ D ∈ L, D ≠ C → D ∈ P)
    (e : x ∈ loop (switched p x y) x) (u : y ∈ loop (switched p x y) y)
    (t : x ∉ loop (switched p x y) y) (g : loop (switched p x y) x ∈ P)
    (j : loop (switched p x y) y ∈ P) :
    L.card + 1 ≤ P.card := by
  let A := loop (switched p x y) x
  let B := loop (switched p x y) y
  have v : A ≠ B := fun w => t (show x ∈ B from w ▸ (show x ∈ A from e))
  have absent {D : Loop} {z : Site} (hz : z ∈ C) (h : z ∈ D) : D ∉ L.erase C := by
    intro w
    obtain ⟨n,e⟩ := Finset.mem_erase.mp w
    exact n ((about (U e) h).1.symm.trans (about (U k) hz).1)
  have w : insert A (insert B (L.erase C)) ⊆ P := by
    refine Finset.insert_subset g (Finset.insert_subset j fun D h => ?_)
    exact m _ (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1
  have l := Finset.card_le_card w
  rw [Finset.card_insert_of_notMem (by simp [v,show A ∉ L.erase C from absent hx e]),
    Finset.card_insert_of_notMem (show B ∉ L.erase C from absent hy u),
    Finset.card_erase_of_mem k] at l
  omega


variable {s : ℝ} {ω : Sample} {k : ℕ} {q : Site → Site}

theorem rank_pos {L : Finset Loop}
    (h : L ⊆ loops (plane s ω) (cell n) b Set.univ) (hk : L.card = k) (hp : 1 ≤ k) :
    0 < rankShare s n b k ω := by
  refine div_pos (lt_of_lt_of_le zero_lt_one
    (place_ge h (Finset.card_pos.mp (by omega)) hk.ge ?_)) (vol_pos n)
  intro C hc
  unfold count
  exact_mod_cast Finset.card_pos.mpr (overlap (h hc))

theorem rank_preserved (kW : covered m i W) (hx : x ∈ W) (hy : y ∈ W)
    (h : Keeps W x y (plane s ω) q) (hk : 1 ≤ k) (hl : b+W.card ≤ l)
    (r : RankRequest s m i b k x y ω) :
    Raises q x y (rankShare s (m+i) b k ω/penalty i) (m+i) l k := by
  let p := plane s ω
  let f := switched p x y
  let d := rankShare s (m+i) b k ω
  let v := d/penalty i * vol (m+i)
  obtain ⟨L,u,e,w,C,fC,a,ha,g⟩ := r
  obtain ⟨g₁,g₂,_,o,both⟩ := g
  obtain ⟨xC,xi⟩ := Finset.mem_inter.mp g₁
  obtain ⟨yC,yi⟩ := Finset.mem_inter.mp g₂
  obtain ⟨hb,hp,ht⟩ := about (u fC) ha
  obtain ⟨N,mN⟩ : ∃ N : ℕ, minimalPeriod p a = N+1 := ⟨minimalPeriod p a-1,by
    change 0 < minimalPeriod p a at hp;omega⟩
  have z : C ⊆ loop p a := hb.ge
  have c := cut_loop mN (z xC) (z yC) o
  have S := (w _ fC).1
  have t := (w _ fC).2
  rw [weight_eq,cell_vol] at t
  obtain ⟨t₁,t₂⟩ := both W (S.small kW)
  have py := inside_count hx c
    (fun _ hz => (pos_loop (z (Finset.mem_inter.mp hz).1)).2) t₁ S.member t
  have px := outside_count hy mN c (fun _ hz => z (Finset.mem_inter.mp hz).1) t₂ S.member t
  obtain ⟨_,x₀,x₁⟩ := c.remaining (period_iff.mp mN).2
  have xb : minimalPeriod f x ≤ b := x₁.trans (mN.ge.trans ht)
  have y₀ : 0 < minimalPeriod f y := by unfold f;rw [c.period];exact Nat.sub_pos_of_lt o
  have yb : minimalPeriod f y ≤ b := by
    unfold f
    rw [c.period]
    exact (Nat.sub_le _ _).trans (c.stop.trans ((Nat.le_succ _).trans (mN.ge.trans ht)))
  have a₀ (z : Site) (h : z ∉ W) : z ∉ W ∨ z = x ∨ z = y := .inl h
  refine ⟨transfer_loop h.retain a₀ (.inr (.inl rfl)) x₀ xb hl px,
    transfer_loop h.retain a₀ (.inr (.inr rfl)) y₀ yb hl py,?_⟩
  have v₀ : 0 < v := mul_pos (div_pos (rank_pos u e hk) (penalty_pos _)) (vol_pos _)
  obtain ⟨G,hG,kG,nG⟩ := transfer_pool h.retain a₀ v₀ hl
  refine ⟨G,hG,?_,nG⟩
  rw [← e]
  refine (pair_extra fC xC yC u ?_ (mem_self x₀) (mem_self y₀) c.misses
    (Finset.mem_filter.mpr ⟨(present xi).mpr ⟨x₀,xb,Set.mem_univ _⟩,px⟩)
    (Finset.mem_filter.mpr ⟨(present yi).mpr ⟨y₀,yb,Set.mem_univ _⟩,py⟩)).trans kG
  intro D hD kD
  have v' {z : Site} (k : z ∈ C) (l : z ∈ D) : False :=
    kD ((about (u hD) l).1.symm.trans (about (u fC) k).1)
  exact preserved (v' xC) (v' yC) (u hD) (w _ hD).1 kW (w _ hD).2


end Cover
end Bands
end Marks
end Toth
