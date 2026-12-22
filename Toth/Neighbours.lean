module

public import Toth.Partition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! Near pairs on the square grid. A point of low degree has a common close neighbour with every adjacent low degree point. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit


def adjacent (u v : Site) := |u.1-v.1| + |u.2-v.2| ≤ 1
def nearby (m i : ℕ) (x y : Site) :=
  ∃ u ∈ cell i, ∃ v ∈ cell i, x ∈ box m u ∧ y ∈ box m v ∧ adjacent u v

def dense (J : Finset Site) (m i : ℕ) :=
  ∀ u ∈ cell i, J.card < 2*(cell i).card*(J ∩ box m u).card

def distant (m i N : ℕ) (f : Site → ℤ) (x y : Site) :=
  nearby m i x y ∧ (N:ℤ) ≤ |f x - f y|

def contacts (m i : ℕ) (J : Finset Site) (f : Site → ℤ) (x : Site) :=
  J.filter (distant m i J.card f x)

def low (m i : ℕ) (J : Finset Site) (f : Site → ℤ) :=
  J.filter (fun x => 8*(cell i).card*(contacts m i J f x).card < J.card)

variable {m i : ℕ} {J : Finset Site} {u v x y : Site} {f : Site → ℤ}

theorem cover (h : x ∈ cell (m+i)) : ∃ u ∈ cell i, x ∈ box m u :=
  mem_biUnion.mp (show x ∈ (cell i).biUnion (box m) by rwa [tiling])

theorem dense.size (h : dense J m i) : (cell i).card ≤ J.card := by
  let W := fun u => J ∩ box m u
  have k (u) (hu : u ∈ cell i) : 1 ≤ (W u).card := by
    by_contra! e
    have a := h _ hu
    have z : (J ∩ box m u).card = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ e)
    simp [z] at a
  have hd : (↑(cell i) : Set Site).PairwiseDisjoint W := fun u _ v _ ne =>
    (box_disjoint m u v ne).mono Finset.inter_subset_right Finset.inter_subset_right
  have sub : (cell i).biUnion W ⊆ J := by
    intro x hx
    obtain ⟨u,_,h⟩ := mem_biUnion.mp hx
    exact (Finset.mem_inter.mp h).1
  have a := Finset.card_le_card sub
  rw [card_biUnion hd] at a
  simpa only [sum_const,smul_eq_mul,mul_one] using (Finset.sum_le_sum k).trans a

theorem dense.join (h : dense J m i)
    (hx : x ∈ low m i J f) (hy : y ∈ low m i J f) (hv : nearby m i x y) :
    |f x-f y| ≤ 2*(J.card:ℤ) := by
  obtain ⟨u,hu,v,hv,ax,ay,he⟩ := hv
  have a := (mem_filter.mp hx).2
  have b := (mem_filter.mp hy).2
  have k := h v hv
  obtain ⟨z,hz,hc⟩ := Finset.not_subset.mp (show ¬ J ∩ box m v ⊆
      contacts m i J f x ∪ contacts m i J f y by
    intro hs
    have l := (Finset.card_le_card hs).trans (Finset.card_union_le ..)
    have g := Nat.mul_le_mul_left (8*(cell i).card) l
    rw [Nat.mul_add] at g
    linarith)
  obtain ⟨hz,hz'⟩ := Finset.mem_inter.mp hz
  have d : |f x-f z| < (J.card:ℤ) := lt_of_not_ge fun l =>
    hc (mem_union.mpr (.inl (mem_filter.mpr ⟨hz,⟨u,hu,v,hv,ax,hz',he⟩,l⟩)))
  have e : |f y-f z| < (J.card:ℤ) := lt_of_not_ge fun l =>
    hc (mem_union.mpr (.inr (mem_filter.mpr ⟨hz,⟨v,hv,v,hv,ay,hz',by simp [adjacent]⟩,l⟩)))
  rw [abs_lt] at d e
  rw [abs_le]
  omega

theorem walk_grid {d : Site → ℤ} {N : ℤ} (_hn : 0 ≤ N)
    (h : ∀ u ∈ cell i, ∀ v ∈ cell i, adjacent u v → |d u-d v| ≤ N)
    (hu : u ∈ cell i) : |d u-d 0| ≤ (u.1+u.2)*N := by
  have k (a b : ℕ) (ha : (a:ℤ) < 2^i) (hb : (b:ℤ) < 2^i) :
      |d (a,b)-d 0| ≤ ((a:ℤ)+b)*N := by
    have step {p q : Site} (hp : p ∈ cell i) (hq : q ∈ cell i) (e : adjacent p q)
        (g : |d p-d 0| ≤ (p.1+p.2)*N) (l : q.1+q.2 = p.1+p.2+1) :
        |d q-d 0| ≤ (q.1+q.2)*N := by
      rw [l,add_mul,one_mul,abs_le]
      have t := h _ hp _ hq e
      rw [abs_le] at t g
      omega
    induction a with
    | zero =>
      induction b with
      | zero => change |d 0-d 0| ≤ ((0:ℤ)+0)*N; simp
      | succ b ih =>
        have v : (b:ℤ) < 2^i := by omega
        exact step (cell_mem.mpr ⟨by simp,ha,by simp,v⟩)
          (cell_mem.mpr ⟨by omega,ha,by omega,hb⟩) (by simp [adjacent])
          (ih v) (by simp)
    | succ a ih =>
      have v : (a:ℤ) < 2^i := by omega
      exact step (cell_mem.mpr ⟨by simp,v,by simp,hb⟩)
        (cell_mem.mpr ⟨by omega,ha,by omega,hb⟩) (by simp [adjacent])
        (ih v) (by simp; ring)
  obtain ⟨a,b,c,d⟩ := cell_mem.mp hu
  simpa only [Int.toNat_of_nonneg a,Int.toNat_of_nonneg c] using
    k u.1.toNat u.2.toNat (by rwa [Int.toNat_of_nonneg a]) (by rwa [Int.toNat_of_nonneg c])


def totalPairs (m i : ℕ) (J : Finset Site) (f : Site → ℤ) :=
  ∑ x ∈ J, (contacts m i J f x).card

theorem scarce (h : (8*(cell i).card)^2*totalPairs m i J f < J.card^2) :
    8*(cell i).card*(J \ low m i J f).card < J.card := by
  let V := 8*(cell i).card
  let K := J \ low m i J f
  have a (x) (hx : x ∈ K) : J.card ≤ V*(contacts m i J f x).card := by
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact le_of_not_gt fun e => hn (mem_filter.mpr ⟨hx,e⟩)
  have b := Finset.sum_le_sum a
  rw [sum_const,smul_eq_mul,← Finset.mul_sum] at b
  have e : K.card*J.card ≤ V*totalPairs m i J f :=
    b.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (sdiff_subset ..)))
  by_contra! he
  have v := Nat.mul_le_mul_right J.card he
  change V^2*totalPairs m i J f < J.card^2 at h
  change J.card*J.card ≤ V*K.card*J.card at v
  linarith only [v,h,Nat.mul_le_mul_left V e]

theorem choose_low (h : dense J m i) (hf : 8*(cell i).card*(J \ low m i J f).card < J.card)
    (u) (hu : u ∈ cell i) : ∃ x ∈ low m i J f, x ∈ box m u := by
  by_contra! hn
  have e : J ∩ box m u ⊆ J \ low m i J f := fun x hx => by
    obtain ⟨hx,he⟩ := Finset.mem_inter.mp hx
    exact mem_sdiff.mpr ⟨hx,fun ex => hn x ex he⟩
  have le := Nat.mul_le_mul_left (8*(cell i).card) (Finset.card_le_card e)
  linarith only [h u hu,hf,le]

theorem cluster (h : dense J m i) (hj : J ⊆ cell (m+i))
    (hf : 8*(cell i).card*(J \ low m i J f).card < J.card) :
    ∃ z : ℤ, ∀ x ∈ low m i J f, |f x-z| ≤ 6*2^i*J.card := by
  choose! k hk ha using choose_low h hf
  have e := fun u hu v hv p => h.join (hk u hu) (hk v hv) ⟨u,hu,v,hv,ha u hu,ha v hv,p⟩
  refine ⟨f (k 0),fun x hx => ?_⟩
  obtain ⟨u,hu,hx'⟩ := cover (hj (mem_filter.mp hx).1)
  have b := walk_grid (d := fun u => f (k u)) (by positivity : (0:ℤ) ≤ 2*J.card) e hu
  have c := h.join hx (hk u hu) ⟨u,hu,u,hu,hx',ha u hu,by simp [adjacent]⟩
  have v : u.1+u.2 + 1 ≤ 3*2^i := by
    obtain ⟨_,a,_,b⟩ := cell_mem.mp hu
    omega
  have g := mul_le_mul_of_nonneg_right v (show (0:ℤ) ≤ 2*J.card by positivity)
  rw [abs_le] at b c ⊢
  constructor <;> linarith only [b,c,g]


def thin (J : Finset Site) (f : Site → ℤ) :=
  ∀ G ⊆ J, G.card ≤ 2*(G.image f).card

def magnify (i : ℕ) (f : Site → ℤ) (x : Site) := 64*2^i*f x

theorem dense.many_pairs (h : dense J m i) (hj : J ⊆ cell (m+i)) (hi : 2 ≤ i)
    (ht : thin J f) :
    J.card^2 ≤ (8*(cell i).card)^2*totalPairs m i J (magnify i f) := by
  by_contra! e
  have hn : 16 ≤ J.card := by
    refine le_trans ?_ h.size
    rw [cell_card]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 2*i by omega)
  let G := low m i J (magnify i f)
  have sub : G ⊆ J := filter_subset ..
  have l := scarce e
  have v : 8*(J \ G).card < J.card := by
    have a : 8 ≤ 8*(cell i).card := Nat.le_mul_of_pos_right _ (card_pos.mpr (cell_ne i))
    exact (Nat.mul_le_mul_right _ a).trans_lt l
  have a := card_sdiff_add_card_eq_card sub
  have hG : G.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx,hmin⟩ := G.exists_min_image f hG
  obtain ⟨y,hy,hmax⟩ := G.exists_max_image f hG
  obtain ⟨z,hz⟩ := cluster h hj l
  have d := abs_le.mp (hz x hx)
  have d' := abs_le.mp (hz y hy)
  have b : 64*(f y-f x) ≤ 12*(J.card:ℤ) := by
    apply (mul_le_mul_iff_right₀ (show 0 < (2:ℤ)^i by positivity)).mp
    unfold magnify at d d'
    linarith only [d,d']
  have c : G.image f ⊆ Finset.Icc (f x) (f y) := by
    intro q hq
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
    exact Finset.mem_Icc.mpr ⟨hmin _ ht,hmax _ ht⟩
  have k := (ht G sub).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card c))
  rw [Int.card_Icc] at k
  omega

end Bands
end Marks
end Toth
