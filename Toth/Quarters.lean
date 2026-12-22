module

public import Toth.Terrace

/-! From geometric sparsity of heavy walls to a single exchange. -/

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
  {C : Set Site} {H W W₀ : Group} {p v : Score} {k : ℝ≥0∞} {d b : ℕ}

namespace Budgeting

open Shell
variable {m n i j t ℓ : ℕ} {x y : ℝ}

variable {ρ : Distances} {Y Z G : Group} {r : ℕ}


def Sparse (m : ℕ) (W Y G : Group) :=
  16*(W \ Y).card + 12*m^20*G.card ≤ m^1600

def levels (m : ℕ) (W Y G : Group) (f : Finset Site → ℕ) (j : ℕ) :=
  (Finset.Ico (blockStart m j) (blockStart m (j+1))).filter (clear (W \ Y) G f (m^20))

theorem Base.blocks (z : Base s m d) (p : Sparse m W Y G) (f : Finset Site → ℕ) :
    Blocks (levels m W Y G f) (blockStart m) 24 (m^1000) (2*m^270) := by
  refine ⟨fun _ _ h => Nat.mul_le_mul_right _ (Nat.add_le_add_right h _),
    fun _ _ _ h => Finset.mem_Ico.mp (Finset.mem_filter.mp h).1,?_⟩
  intro j _
  have q := z.nat
  let I := Finset.Ico (blockStart m j) (blockStart m (j+1))
  have k := blocked (W \ Y) G f (show 0 < m^20 by positivity) I
  have b : I.card = m^1600 := by
    simp [I,blockStart,add_mul]
  have v : 2*(m^1000*(2*m^270)) ≤ m^1600 := by
    apply Nat.cast_le (α := ℝ) |>.mp
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    exact (z.c2.mul ((z.power 1000).mul (z.c2.mul (z.power 270)))).up (by decide)
  have l := Finset.card_filter_add_card_filter_not (s := I) (clear (W \ Y) G f (m^20))
  unfold Sparse at p
  unfold levels
  rw [b] at l
  change _ ≤ (I.filter _).card
  linarith only [k,l,v,p]

def mild (m : ℕ) (W Y G : Group) (ρ : Distances) :=
  W.filter fun B => 2*(neighbourhood W ρ B (m^20) \ Y).card ≤ m^20 ∧
    Disjoint (neighbourhood W ρ B (m^20)) G

def middleRing (W : Group) (ρ : Distances) (A : Finset Site) (m : ℕ) :=
  neighbourhood W ρ A (51*m^1600)

theorem Geography.roomy (h : Geography W ρ m) (a : A ∈ W)
    (u : neighbourhood W ρ A (52*m^1600) ⊆ W₀) (b : B ∈ middleRing W ρ A m) :
    neighbourhood W ρ B (m^1600) ⊆ W₀ := by
  intro D y
  obtain ⟨p,q⟩ := neighbour.mp b
  obtain ⟨l,e⟩ := neighbour.mp y
  have w := (h.diff A a B p D l).trans e
  unfold Nat.dist at w
  exact u (neighbour.mpr ⟨l,by omega⟩)

theorem Geography.scheme (h : Geography W ρ m) (z : Base s m d) (a : A ∈ W)
    (p : Sparse m W Y G) (sub : neighbourhood W ρ A (52*m^1600) ⊆ W₀) :
    RadiusPlan W W₀ Y (middleRing W ρ A m) (mild m W Y G ρ ∩ middleRing W ρ A m) (neighbourhood W ρ A) (blockStart m)
      (levels m W Y G (ρ A)) (m^400) 24 (m^1000) (m^270) := by
  refine ⟨nested ..,fun i _ => h.padded a i,?_,?_,neighbour_le,?_,
    z.blocks p _,?_⟩
  · apply nested
    have g := one_le_pow₀ (n := 1600) z.nat.le
    unfold blockStart
    omega
  · exact (nested _ _ _ (by omega)).trans sub
  · have q := pow_le_pow_right₀ z.nat.le (show 400 ≤ (1600:ℕ) by decide)
    simp only [blockStart,zero_add,one_mul]
    omega
  intro j _ l u B w t
  obtain ⟨b,e⟩ := neighbour.mp w
  have y : 2*l+1 < ρ A B := lt_of_not_ge fun o => t (neighbour.mpr ⟨b,o⟩)
  obtain ⟨o,g⟩ := h.clear_level a b (by omega) (Finset.mem_filter.mp u).2
  refine ⟨o,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨b,g⟩,neighbour.mpr ⟨b,?_⟩⟩⟩
  have q := (Finset.mem_Ico.mp (Finset.mem_filter.mp u).1).2
  exact e.trans <| calc
    2*(l+1) ≤ 2*blockStart m (j+1) := by omega
    _ ≤ 51*m^1600 := by
      rw [blockStart,← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)

def Caps (s : ℝ) (W G : Group) (m : ℕ) (ω : Sample) :=
  Bound s (barriers W) (m^3000) ω ∧ Bound s (barriers (W \ G)) (m^60) ω

theorem Geography.ready (h : Geography W ρ m) (z : Base s m d) (a : A ∈ W)
    (p : Sparse m W Y G) (sub : neighbourhood W ρ A (52*m^1600) ⊆ W₀)
    (g : ∀ᵐ ω ∂law s, v ω ≠ 0 → Caps s W G m ω) :
    Ready s m W W₀ Y A v := by
  refine ⟨_,_,_,_,h.scheme z a p sub,neighbour.mpr ⟨a,(h.self _ a).le⟩,(Finset.card_le_card neighbour_le).trans h.size,
    Finset.inter_subset_right,?_,?_⟩
  · intro B b
    have k : neighbourhood W ρ B (m^1600) \ Y ⊆ W \ Y :=
      Finset.sdiff_subset_sdiff neighbour_le (Finset.Subset.refl _)
    refine h.quiet (neighbour_le b) ((Finset.card_le_card neighbour_le).trans h.size)
      (h.roomy a sub b) ?_ ?_
    · have := Finset.card_le_card k
      unfold Sparse at p
      omega
    filter_upwards [g] with ω w u
    exact (w u).1.mono (barriers_mono neighbour_le) le_rfl
  intro B b
  obtain ⟨y,b⟩ := Finset.mem_inter.mp b
  obtain ⟨y,c,e⟩ := Finset.mem_filter.mp y
  refine h.quiet y (h.localSize _ y) ((nested _ _ _
    (pow_le_pow_right₀ z.nat.le (by decide))).trans (h.roomy a sub b)) c ?_
  filter_upwards [g] with ω w u
  exact (w u).2.mono (barriers_mono <| fun _ i =>
    Finset.mem_sdiff.mpr ⟨neighbour_le i,Finset.disjoint_left.mp e i⟩) le_rfl

end Budgeting
end Renewal
end Account
end Room
end Trace
end Toth
