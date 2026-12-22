module

public import Toth.District

/-! Deterministic bounds on the number of stretched clocks and on the finite mesh of stretch parameters. -/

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

open Toth.Change Shell

variable {i j h N m n b d : ℕ} {I J : Set U} {q a a' : ℝ} {E : Finset Edge}
  {R B₀ U₀ X₀ : ℝ} {G : Group} {c : Layer} {S : Set Sample}

variable {y : ℝ} {F : Finset Edge} {M : ℕ → Group} {t : ℕ}

variable {L T j₀ : ℕ} {Q P₀ : ℝ} {Y : Group}


theorem footprint_count (f : ∀ A ∈ W, Dimensions s m d A) (u : H ⊆ W) (l : H.card ≤ T) :
    (footprint H).card ≤ T*(2*m) := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ => 2*m) ?_).trans ?_)
  · intro A w
    rw [← parts]
    have z := f A (u w)
    exact (Finset.card_union_le ..).trans (by linarith [z.sides,z.coreSize])
  simpa using Nat.mul_le_mul_right _ l

theorem footprint_bound (f : ∀ A ∈ W, Dimensions s m d A) (u : H ⊆ W) (l : H.card ≤ T)
    (v : G ⊆ H) (k : Bound s (footprint H) n ω) (p : i < pieces s) :
    (ticks (footprint G) (ω i)).card ≤ T*(2*m)*n :=
  (Finset.card_le_card (ticks_sub (ω i) (footprint_mono v))).trans
    ((capped_ticks (k _ p)).trans (Nat.mul_le_mul_right _ (footprint_count f u l)))

theorem questions_size (h : G ⊆ H) (k : (ticks (footprint H) c).card ≤ N) :
    (questions (G.image walls) c).card ≤ N*N := by
  let E := ticks (footprint H) c
  have u : questions (G.image walls) c ⊆ E ×ˢ E := by
    intro p a
    obtain ⟨F,m,j⟩ := Finset.mem_biUnion.mp a
    obtain ⟨A,v,rfl⟩ := Finset.mem_image.mp m
    have e : ticks (walls A) c ⊆ E :=
      ticks_sub c ((walls_le (h v)).trans (barriers_le _))
    obtain ⟨a,b,_⟩ := Finset.mem_offDiag.mp j
    exact Finset.mem_product.mpr ⟨e a,e b⟩
  exact (Finset.card_le_card u).trans ((Finset.card_product ..).le.trans (Nat.mul_le_mul k k))

theorem Padded.enlarge (h : Padded W G H) (k : H ⊆ Y) (p : Y ⊆ W) :
    Padded W G Y :=
  ⟨h.1.trans k,p,fun A m n => h.2.2 A m (fun l => n (k l))⟩

theorem Padded.shrink (h : Padded W G H) (k : Y ⊆ G) :
    Padded W Y H := ⟨k.trans h.1,h.2.1,fun _ m n =>
      Disjoint.mono_right (footprint_mono k) (h.2.2 _ m n)⟩

structure ShiftBudget (s : ℝ) (m d n n₁ b k : ℕ) (a a' y R X : ℝ) : Prop where
  tariff : Tariffs s a a' n₁ b d
  count : n*n < n₁
  retain : y ≤ a'
  pay : m ≤ b
  base : 0 ≤ R
  fee : (b:ℝ) ≤ exp R
  balance : (89*(d:ℝ)*m+1)*R+X ≤ k*log 2/2

variable {B D' S₀ : Group} {n₁ k₁ : ℕ}

theorem ShiftBudget.spend (q : ShiftBudget s m d n n₁ b k₁ a a' y R X₀)
    (f : ∀ A ∈ W, Dimensions s m d A) (l : W.card+1 ≤ b) :
    Subsidy W k₁ d b (89*d*m) R X₀ := by
  refine ⟨l,q.base,q.fee,fun A u => Nat.mul_le_mul_left _ ?_,?_⟩
  · have := (f A u).area;omega
  simpa using q.balance

theorem ShiftBudget.move {r : ℝ} (q : ShiftBudget s m d n n₁ b k₁ r a' y R X₀)
    (f : ∀ A ∈ W, Dimensions s m d A)
    (p : Padded W H G) (l : Padded W G D') (w : D' ⊆ B) (o : B ⊆ W)
    (part : ∀ A ∈ D', A ∉ G → A ∈ Y ∧ A ∈ S₀)
    (u : Separate W) (guard : 0 ≤ y) (z : Flags s W y ω)
    (e : Safe s W C y X₀ v ω W₀) (sub : B ⊆ W₀) (cost : ∀ A ∈ Y, Ordinary s C m ω A)
    (general : Flags s B (2*y) ω) (local₁ : Flags s S₀ r ω)
    (num : (ticks (footprint B) (ω i)).card ≤ n)
    {q' : ℝ} (b₀ : Stretch I J q') (bound : 4*q'*n ≤ 1) :
    Stretches s W G C i n₁ b d I J q' r a' X₀ b₀ v ω := by
  have x : fringe W G J (ω i) ⊆ D' := p.touched l
  have m₀ := l.enlarge w o
  refine e.stretches u z guard q.retain general m₀ (m₀.1.trans sub) b₀ ?_ ?_
    ((questions_size (x.trans w) num).trans_lt q.count) ?_
  · have k := (Finset.card_le_card (ticks_sub (ω i) (footprint_mono m₀.1))).trans num
    exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr k)
      (mul_nonneg (by norm_num) b₀.pos)) bound
  · intro A j
    have t := f _ (fringe_sub j)
    exact ⟨t.short,(cost _ (part _ (x j) (fringe_out j)).1).1,t.coreSize.trans q.pay,
      t.area.trans q.pay⟩
  exact fun A j => local₁ A (part A (x j) (fringe_out j)).2

end Renewal
end Account
end Room
end Trace
end Toth
