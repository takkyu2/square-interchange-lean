module

public import Toth.Neighbours
import Mathlib.Tactic.Linarith

/-! Folding the linear position in the order of visits separates both complementary arcs. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit


def lower (J : Finset Site) (a : Site → ℕ) (x : Site) :=
  J.filter fun z => a z < a x

def front (J : Finset Site) (a : Site → ℕ) (x y : Site) :=
  J.filter fun z => a x ≤ a z ∧ a z < a y

def index (J : Finset Site) (a : Site → ℕ) (x : Site) : ℤ :=
  (lower J a x).card

def folded (J : Finset Site) (a : Site → ℕ) (x : Site) :=
  min (index J a x) ((J.card:ℤ) - index J a x)

def enough (J : Finset Site) (i : ℕ) (D : Finset Site) :=
  J.card ≤ 128*2^i*D.card

def small (J : Finset Site) (i : ℕ) (D : Finset Site) :=
  128*2^i*(J ∩ D).card ≤ J.card

def splitAt (J : Finset Site) (m i : ℕ) (a : Site → ℕ) (x y : Site) :=
  x ∈ J ∧ y ∈ J ∧ nearby m i x y ∧ a x < a y ∧
  ∀ D, small J i D →
    enough J i (front J a x y \ D) ∧ enough J i ((J \ front J a x y) \ D)

variable {J D F : Finset Site} {a : Site → ℕ} {x y : Site} {m i : ℕ}

theorem front_eq (J : Finset Site) :
    front J a x y = lower J a y \ lower J a x := by
  ext z
  simp only [front,lower,Finset.mem_sdiff,mem_filter]
  by_cases e : z ∈ J <;> simp [e,and_comm]

theorem front_card (J : Finset Site) (h : a x < a y) :
    index J a x + (front J a x y).card = index J a y := by
  have e : lower J a x ⊆ lower J a y := fun z hz => by
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,hz'.trans h⟩
  rw [front_eq J,add_comm,index,index]
  exact_mod_cast card_sdiff_add_card_eq_card e

theorem index_lt (hx : x ∈ J) (h : a x < a y) : index J a x < index J a y := by
  have k := front_card J h
  have e := Finset.card_pos.mpr (show (front J a x y).Nonempty from
    ⟨x,mem_filter.mpr ⟨hx,le_rfl,h⟩⟩)
  omega

theorem index_inj (h : InjOn a J) : InjOn (index J a) J := by
  intro x hx y hy e
  rcases lt_trichotomy (a x) (a y) with p|p|p
  · exact ((index_lt hx p).ne e).elim
  · exact h hx hy p
  exact ((index_lt hy p).ne e.symm).elim

theorem folded_thin (h : InjOn a J) : thin J (folded J a) := by
  intro G hG
  let L := G.image (folded J a)
  let B := L.image (fun z => (J.card:ℤ)-z)
  have e : G.image (index J a) ⊆ L ∪ B := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have g : folded J a x ∈ L := mem_image_of_mem _ hx
    unfold folded at g
    rcases min_choice (index J a x) ((J.card:ℤ)-index J a x) with k|k
    · exact mem_union.mpr (.inl (k ▸ g))
    exact mem_union.mpr (.inr (mem_image.mpr ⟨_,k ▸ g,by omega⟩))
  rw [← card_image_of_injOn ((index_inj h).mono (Finset.coe_subset.mpr hG)),two_mul]
  exact ((Finset.card_le_card e).trans (card_union_le ..)).trans (Nat.add_le_add_left
    (show B.card ≤ L.card from card_image_le) _)

theorem folded_diff (J : Finset Site) (h : a x < a y) :
    |folded J a x-folded J a y| ≤ ((front J a x y).card:ℤ) ∧
      |folded J a x-folded J a y| ≤ ((J \ front J a x y).card:ℤ) := by
  have k := front_card J h
  have z : 0 ≤ index J a x := Int.natCast_nonneg _
  have e : index J a y ≤ J.card :=
    Int.ofNat_le.mpr (Finset.card_le_card (filter_subset ..))
  have v := card_sdiff_add_card_eq_card (show front J a x y ⊆ J from filter_subset ..)
  unfold folded
  rw [abs_le,abs_le]
  omega

theorem after_remove (e : F ⊆ J) (h : J.card ≤ 64*2^i*F.card)
    (k : small J i D) : enough J i (F \ D) := by
  have h₁ : (F ∩ D).card ≤ (J ∩ D).card := Finset.card_le_card (Finset.inter_subset_inter e
    (Subset.refl D))
  have v := card_sdiff_add_card_inter F D
  have g : F.card ≤ (F \ D).card+(J ∩ D).card := by omega
  have m := Nat.mul_le_mul_left (128*2^i) g
  unfold small at k
  unfold enough
  linarith only [m,k,h]

theorem adjacent_flip (h : nearby m i x y) : nearby m i y x := by
  obtain ⟨u,hu,v,hv,a,b,h⟩ := h
  exact ⟨v,hv,u,hu,b,a,by rw [adjacent,abs_sub_comm,abs_sub_comm v.2]; exact h⟩

theorem separated (hx : x ∈ J) (hy : y ∈ J) (h : a x < a y)
    (hd : distant m i J.card (magnify i (folded J a)) x y) : splitAt J m i a x y := by
  obtain ⟨hv,hl⟩ := hd
  unfold magnify at hl
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (64:ℤ)*2^i)] at hl
  have v (F : Finset Site) (l : |folded J a x - folded J a y| ≤ (F.card:ℤ)) :
      J.card ≤ 64*2^i*F.card := by
    exact_mod_cast hl.trans (mul_le_mul_of_nonneg_left l (by positivity))
  obtain ⟨p,q⟩ := folded_diff J h
  exact ⟨hx,hy,hv,h,fun _ k => ⟨after_remove (filter_subset ..) (v _ p) k,
    after_remove (sdiff_subset ..) (v _ q) k⟩⟩

theorem split_either (h : InjOn a J) (hx : x ∈ J)
    (hy : y ∈ contacts m i J (magnify i (folded J a)) x) :
    splitAt J m i a x y ∨ splitAt J m i a y x := by
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  rcases lt_trichotomy (a x) (a y) with e|e|e
  · exact .inl (separated hx hy e he)
  · have k := he.2
    rw [h hx hy e,sub_self,abs_zero] at k
    have u := card_pos.mpr (show J.Nonempty from ⟨x,hx⟩)
    omega
  exact .inr (separated hy hx e ⟨adjacent_flip he.1,by rw [abs_sub_comm]; exact he.2⟩)

def mult (i : ℕ) : ℝ := 2*(8*vol i)^2

theorem mult_pos (i : ℕ) : 0 < mult i := by have := vol_pos i; unfold mult; positivity

theorem split_count (h : dense J m i) (hj : J ⊆ cell (m+i)) (hi : 2 ≤ i)
    (ha : InjOn a J) :
    (J.card:ℝ)^2 ≤ mult i * ∑ x ∈ J, ∑ y ∈ J, if splitAt J m i a x y then (1:ℝ) else 0 := by
  let p := fun x y => if splitAt J m i a x y then (1:ℝ) else 0
  let f := magnify i (folded J a)
  have e (x) (hx : x ∈ J) :
      ((contacts m i J f x).card:ℝ) ≤ ∑ y ∈ J, (p x y+p y x) := by
    rw [contacts,← Finset.sum_boole]
    refine Finset.sum_le_sum fun y hy => ?_
    unfold p
    by_cases he : distant m i J.card f x y
    · rcases split_either ha hx (show y ∈ contacts m i J f x from mem_filter.mpr ⟨hy,he⟩)
        with k|k <;> simp [he,k] <;> split <;> norm_num
    simp only [ite_eq_right he]
    split_ifs <;> norm_num
  have k := Finset.sum_le_sum e
  have e' : (∑ x ∈ J, ∑ y ∈ J, p y x) = ∑ x ∈ J, ∑ y ∈ J, p x y := Finset.sum_comm
  simp only [sum_add_distrib,e',← Nat.cast_sum] at k
  have g : (J.card:ℝ)^2 ≤ (8*(cell i).card:ℝ)^2 * totalPairs m i J f := by
    exact_mod_cast h.many_pairs hj hi (folded_thin ha)
  rw [mult,← cell_vol]
  refine g.trans ((mul_le_mul_of_nonneg_left k (sq_nonneg _)).trans ?_)
  simp only [p]
  exact le_of_eq (by ring)

end Bands
end Marks
end Toth
