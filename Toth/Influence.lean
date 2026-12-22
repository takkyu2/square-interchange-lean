module

public import Toth.Survey

/-! How local changes of clock counts affect the distribution of the selected seams. -/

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
namespace Layout

open Budgeting Billing

variable {k i j l m r : ℕ} {s : ℝ} {u v w a b : ℤ} {D A B : Finset Site}
  {x y z p q : Site} {C : Set Site} {ω ξ : Sample}

variable {L : Lattice k D} {σ τ : Site → Fin (k+1)}

open Real
variable {e : Edge} {a₀ a₁ : Fin (k+1)}

variable {h : ℕ} {t : ℝ} {F J : Finset Edge}
open Pace


def EqualOff (s : ℝ) (J : Finset Edge) (ω ξ : Sample) :=
  ∀ i < pieces s, ∀ e ∉ J, (ω i e).1 = (ξ i e).1

def Fewer (s : ℝ) (ω ξ : Sample) :=
  ∀ i < pieces s, ∀ e, (ω i e).1 ≤ (ξ i e).1

theorem EqualOff.ticks (j : EqualOff s J ω ξ) (a : Disjoint F J) :
    ticksOn s F ω = ticksOn s F ξ :=
  Finset.sum_congr rfl fun _ m =>
    j _ (Finset.mem_range.mp (Finset.mem_product.mp m).1) _
      (Finset.disjoint_left.mp a (Finset.mem_product.mp m).2)

theorem EqualOff.factors (j : EqualOff s J ω ξ) (a : Disjoint F J) :
    factor s t h F ω = factor s t h F ξ := by
  rw [factor,charge,j.ticks a]
  rfl

theorem Fewer.count (j : Fewer s ω ξ) (F : Finset Edge) : ticksOn s F ω ≤ ticksOn s F ξ :=
  Finset.sum_le_sum fun _ m => j _ (Finset.mem_range.mp (Finset.mem_product.mp m).1) _

theorem Fewer.unit (j : Fewer s ω ξ) (a : 0 ≤ t) (F : Finset Edge) :
    factor s t h F ξ ≤ factor s t h F ω :=
  exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (Nat.cast_le.mpr (min_le_min_right _ (j.count _))) (by linarith))

theorem Fewer.growth (j : Fewer s ω ξ) (a : 0 ≤ t)
    (u : EqualOff s J ω ξ) (l : ∀ p ∈ L.labels, Disjoint (selected L σ p) J) :
    share L σ s t h ω ≤ share L σ s t h ξ := by
  refine Finset.prod_le_prod₀ (fun _ _ => choice_pos.le) fun p b => ?_
  unfold choice
  have e := u.factors (t := t) (h := h) (l p b)
  unfold selected at e
  rw [e]
  exact div_le_div_of_nonneg_left (exp_pos _).le (normal_pos ..)
    (Finset.sum_le_sum fun _ _ => j.unit a _)

theorem inserted {x y : Point} {d : ℕ} (j : Insertion s A C x y d ω ξ)
    (u : A = room L σ q) (a : 0 ≤ t) :
    priceWeight L σ s t h ω ≤ priceWeight L σ s t h ξ := by
  have i : Fewer s ω ξ := j.more
  refine ENNReal.ofReal_le_ofReal (i.growth (L := L) (σ := σ) (h := h) a (J := core A)
    (fun l _ e m => congrArg Prod.fst (j.outside l e m)) ?_)
  intro p b
  refine Finset.disjoint_left.mpr fun e l m => ?_
  rw [u] at m
  have f := selected_wall b l
  by_cases g : p = q
  · subst p
    exact Finset.disjoint_left.mp (apart _) f m
  exact Finset.disjoint_left.mp (misses (no_overlap g)) (Finset.mem_filter.mp f).1 m

def affectedBy (L : Lattice k D) (σ : Site → Fin (k+1)) (e : Edge) :=
  L.labels.filter fun p => ∃ a, e ∈ seam L σ p a

theorem fewChoices (L : Lattice k D) (σ : Site → Fin (k+1)) (e : Edge) :
    (affectedBy L σ e).card ≤ 4 := by
  refine le_trans (Finset.card_le_card_of_injOn (t := Finset.range 4) colour ?_ ?_)
    (Finset.card_range _).le
  · exact fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (colour_le _))
  intro p l q t u
  obtain ⟨a,_,i⟩ := Finset.mem_filter.mp l
  obtain ⟨b,_,j⟩ := Finset.mem_filter.mp t
  exact colour_eq u (seam_pair a b i j)

def involved (L : Lattice k D) (σ : Site → Fin (k+1)) (J : Finset Edge) :=
  J.biUnion (affectedBy L σ)

theorem included (u : p ∈ involved L σ J) : p ∈ L.labels := by
  obtain ⟨_,_,i⟩ := Finset.mem_biUnion.mp u
  exact (Finset.mem_filter.mp i).1

theorem few_involved (L : Lattice k D) (σ : Site → Fin (k+1)) (J : Finset Edge) :
    (involved L σ J).card ≤ J.card*4 := by
  refine Finset.card_biUnion_le.trans <|
    (Finset.sum_le_sum (g := fun _ => 4) (fun _ _ => fewChoices ..)).trans ?_
  simp

theorem untouched (j : EqualOff s J ω ξ) (u : p ∈ L.labels) (v : p ∉ involved L σ J) :
    choice L σ s t h p ω = choice L σ s t h p ξ := by
  have g (a : Fin (k+1)) : factor s t h (seam L σ p a) ω = factor s t h (seam L σ p a) ξ :=
    j.factors (Finset.disjoint_left.mpr fun e l w => v (Finset.mem_biUnion.mpr
      ⟨e,w,Finset.mem_filter.mpr ⟨u,a,l⟩⟩))
  funext i
  simp only [choice,normalizer,g]

theorem lowPrice (a : 0 ≤ t) :
    1 ≤ exp ((k:ℝ)+t*charge s h (seam L σ p a₀) ω) * choice L σ s t h p ω a₀ := by
  unfold choice
  rw [← mul_div_assoc,one_le_div (normal_pos ..),factor,← exp_add,neg_mul,
    add_neg_cancel_right]
  exact (normal_le L σ s a h p ω).trans (add_one_le_exp _)

theorem share_change (a : 0 ≤ t) (j : EqualOff s J ω ξ) :
    share L σ s t h ω ≤ exp ((involved L σ J).card * ((k:ℝ)+t*h)) * share L σ s t h ξ := by
  let Z := involved L σ J
  let f := fun p => if p ∈ Z then exp ((k:ℝ)+t*h) else 1
  have prod : ∏ p ∈ L.labels, f p = exp (Z.card * ((k:ℝ)+t*h)) := by
    have g : L.labels.filter (fun p => p ∈ Z) = Z := by
      ext p
      rw [Finset.mem_filter]
      exact ⟨And.right,fun t => ⟨included t,t⟩⟩
    unfold f
    rw [← Finset.prod_filter,g,Finset.prod_const,Real.exp_nat_mul]
  unfold share
  rw [← prod,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => choice_pos.le) fun p b => ?_
  by_cases i : p ∈ Z
  · rw [show f p = _ from ite_eq_left i]
    refine choice_le.trans ((lowPrice a).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (min_le_right _ _)) a) _)) choice_pos.le))
  rw [show f p = _ from ite_eq_right i,one_mul,untouched j b i]


variable {W H Z : Group}

theorem changes_few (j : ∀ A ∈ H, (core A).card ≤ m) :
    (H.biUnion core).card ≤ H.card*m := by
  simpa using Finset.card_biUnion_le.trans (Finset.sum_le_sum j)

theorem stable_price (a : 0 ≤ t) (l : ∀ A ∈ Z, (core A).card ≤ m)
    (q : (m:ℝ) * 4 * ((k:ℝ) + t*h) ≤ threshold m) :
    FixedCost s W Z C m (priceWeight L σ s t h) ω := by
  intro H u ξ b
  have c := (few_involved L σ (H.biUnion core)).trans
    (Nat.mul_le_mul_right 4 (changes_few (H := H) fun _ i => l _ (u i)))
  have v : ((involved L σ (H.biUnion core)).card:ℝ) ≤ H.card*(m:ℝ)*4 := by
    exact_mod_cast c
  have e := (mul_le_mul_of_nonneg_right v
    (show 0 ≤ (k:ℝ)+t*h by positivity)).trans
    (le_trans (le_of_eq (by ring : (H.card*(m:ℝ)*4)*((k:ℝ)+t*h) =
      H.card*((m:ℝ)*4*((k:ℝ)+t*h)))) (mul_le_mul_of_nonneg_left q (by positivity)))
  unfold priceWeight expFee
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal ((share_change a b.count).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr e) share_pos.le))

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
