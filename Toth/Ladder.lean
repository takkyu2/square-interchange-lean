module

public import Toth.Outlay
import Mathlib.Tactic.Linarith

/-! A sequence of well separated good widths in one short range of exponents. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit


structure Room (s : ℝ) (A M j r : ℕ) : Prop where
  left : j ≤ 2*r+2*radius s A j
  right : 2*r+2*M*span j ≤ j
  small : 50*radius s (A+12) j ≤ j

structure Ladder (s : ℝ) (u w A M L j m : ℕ) (r : ℕ → ℕ) : Prop where
  room : ∀ i < m, Room s A (M+L) j (r i)
  good : ∀ i < m, Dyadic.good s u w (r i)
  next : ∀ i, i+1 < m → r i + L + 1 ≤ r (i+1)

variable {s : ℝ} {u w A M L j r n m i : ℕ}

theorem radius_add (s : ℝ) (A B j : ℕ) :
    radius s (A+B) j = radius s A j + B*span j := by
  unfold radius; ring

theorem Room.large (h : Room s A M j r) : j ≤ 3*r := by
  have e := h.small
  rw [radius_add] at e
  have := h.left
  omega

theorem Room.near (h : Room s A M j r) : near s (A+12) j (2*r) := by
  have := h.large
  have := h.left
  have := h.right
  unfold Bands.near
  rw [radius_add]
  omega

theorem Room.up (h : Room s A (M+L) j r) : Room s A M j (r+L) := by
  have e := h.right
  have f := h.left
  rw [Nat.mul_add,Nat.add_mul] at e
  have g : 2*L ≤ 2*L*span j := Nat.le_mul_of_pos_right _ (span_pos j)
  exact ⟨by omega,by omega,h.small⟩

theorem Room.lower (h : Room s A (M+L) j r) : Room s A M j r := by
  have e := h.right
  rw [Nat.mul_add,Nat.add_mul] at e
  exact ⟨h.left,by omega,h.small⟩

theorem spaced (F : Finset ℕ) (L m : ℕ) (hm : m*(L+1) ≤ F.card) :
    ∃ f : ℕ → ℕ, (∀ i < m, f i ∈ F) ∧ ∀ i, i+1 < m → f i+L+1 ≤ f (i+1) := by
  induction m generalizing F with
  | zero => exact ⟨fun _ => 0,by simp,by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hm
    have hn := Finset.card_pos.mp (show 0 < F.card by omega)
    let x := F.min' hn
    let K := F.filter fun y => x+L+1 ≤ y
    have e : F ⊆ Finset.Ico x (x+L+1) ∪ K := by
      intro y hy
      have g : x ≤ y := F.min'_le _ hy
      by_cases h : x+L+1 ≤ y
      · exact Finset.mem_union.mpr (.inr (mem_filter.mpr ⟨hy,h⟩))
      exact Finset.mem_union.mpr (.inl (Finset.mem_Ico.mpr ⟨g,lt_of_not_ge h⟩))
    have b := (Finset.card_le_card e).trans (Finset.card_union_le ..)
    rw [Nat.card_Ico] at b
    obtain ⟨f,hf,hd⟩ := ih K (by omega)
    refine ⟨fun n => Nat.casesOn (motive := fun _ => ℕ) n x f,?_,?_⟩
    · rintro (_|i) hi
      · exact F.min'_mem hn
      exact (mem_filter.mp (hf i (by omega))).1
    rintro (_|i) hi
    · exact (mem_filter.mp (hf 0 (by omega))).2
    exact hd i (by omega)


theorem available {a : ℕ} (h : Dyadic.Growing s) (hv : u+w ≤ n) (hp : u+w ≤ a)
    (hr : a ≤ j/2) (he : extra s j ≤ n) (hb : 1 ≤ scale s (a+n+(u+w))) :
    n ≤ 2*(Dyadic.group s u w a n).card := by
  let x := a-(u+w)
  let y := a+n+(u+w)
  refine Dyadic.enough (j := x) (b := y) h (by unfold x; omega) (by unfold y; omega) ?_
  have hxy : x ≤ y := by unfold x y; omega
  refine (h.loss_le hxy).trans ?_
  have k := log_le_log (h.scale_pos x)
    ((le_record s x).trans (record_inc s (show x ≤ j/2 by unfold x; omega)))
  have u₁ : log (record s (j/2)) / 1000 ≤ (n:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr he)
  have u₂ : (y:ℝ) ≤ x+3*(n:ℝ) := by exact_mod_cast (show y ≤ x+3*n by unfold x y; omega)
  have u₃ : 0 ≤ log (scale s y) := log_nonneg hb
  linarith [Nat.cast_nonneg (α := ℝ) n]

def depth (P j : ℕ) := P*span j

theorem ladder (h : Dyadic.Growing s) (u w M L P : ℕ) :
    ∃ A : ℕ, ∀ᶠ j in atTop, ∃ r : ℕ → ℕ, Ladder s u w A M L j (2*depth P j+1) r := by
  let N := 2*(2*P+1)*(L+1)+1
  let A := N + (M+L+1)
  obtain ⟨k,hk⟩ := eventually_atTop.1 (h.top.eventually (eventually_ge_atTop 1))
  refine ⟨A,?_⟩
  filter_upwards [span_top.eventually (eventually_ge_atTop (u+w+k)),radius_small s (A+12)]
    with j hv hsmall
  let n := radius s N j
  let d := (M+L)*span j
  let a := j/2-d-n
  have eq : radius s A j = n + (d + span j) := by
    unfold A n d
    rw [radius_add,Nat.add_mul,one_mul]
  have r0 := hsmall
  rw [radius_add,eq] at r0
  have hspan : span j ≤ n := by
    unfold n radius N
    rw [Nat.add_mul,one_mul]
    omega
  have pa : a+n+d = j/2 := by unfold a; omega
  have hk' : k ≤ a+n+(u+w) := by unfold a; omega
  have H := available (j := j) h (show u+w ≤ n by omega) (show u+w ≤ a by omega)
    (by omega) (show extra s j ≤ n from Nat.le_add_left ..) (hk _ hk')
  have t : 2*((2*depth P j+1)*(L+1)) ≤ n := by
    unfold n radius N depth
    have hsp := span_pos j
    have k : (2*(2*P+1)*(L+1)+1)*span j =
        2*((2*(P*span j)+1)*(L+1)) + span j + 2*((span j-1)*(L+1)) := by
      obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hsp
      rw [hb,show 1+b-1=b by omega]; ring
    omega
  obtain ⟨f,hf,g⟩ := spaced (Dyadic.group s u w a n) L (2*depth P j+1) (by omega)
  refine ⟨fun i => a+f i,?_,fun i hi => (mem_filter.mp (hf i hi)).2,?_⟩
  · intro i hi
    have hi' := mem_range.mp (mem_filter.mp (hf i hi)).1
    refine ⟨?_,?_,hsmall⟩
    · rw [eq]; have := span_pos j; omega
    rw [Nat.mul_assoc 2 (M+L)]
    change 2*(a+f i)+2*d ≤ j
    omega
  intro i hi
  have := g i hi
  omega

end Bands
end Marks
end Toth
