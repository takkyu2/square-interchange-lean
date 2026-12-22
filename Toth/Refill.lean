module

public import Toth.Pool

/-! After retiming, rebuild only the cells with a changed report. The price factors over disjoint interiors. -/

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
  {C : Set Site} {H W : Group} {p v : Score} {k : ℝ≥0∞} {d b : ℕ}


def matchesAt (s : ℝ) (C : Set Site) (A : Finset Site) (ω ξ : Sample) :=
  {ζ | book s (replace (core A) ξ ζ) A C = book s ω A C}

theorem match_meas (s : ℝ) (C : Set Site) (A : Finset Site) (ω ξ : Sample) :
    MeasurableSet (matchesAt s C A ω ξ) :=
  ((measurable_book_eq s A C (book s ω A C)).comp
    (show Measurable (replace (core A) ξ) from given_meas measurable_id _ _)).setOf

theorem match_local (s : ℝ) (C : Set Site) (A : Finset Site) (ω ξ : Sample) :
    OnEdges (core A) (fun ζ => ζ ∈ matchesAt s C A ω ξ) := by
  intro ζ η h
  have e : replace (core A) ξ ζ = replace (core A) ξ η := by
    funext i g
    by_cases t : g ∈ core A <;> simp [replace,t,h]
  simp [matchesAt,e]

theorem one_fill {K : ℝ≥0∞} (p : Priced s A ξ C d K) (a : Fair s ξ A)
    (h : gates s ω A C = gates s ξ A C) :
    1 ≤ feeAll (gates s ξ A C) K * law s (matchesAt s C A ω ξ) := by
  have f := onto_dest s ω A C
  rw [h] at f
  refine (p.fill a f).trans (mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le)
  intro ζ m
  change book .. = _
  rw [book,book,← same_gates A s ξ ζ C,h]
  exact Finset.image_congr fun x l => Prod.ext rfl (m _ l)

def Separate (W : Group) := (↑W : Set (Finset Site)).PairwiseDisjoint id

theorem misses (h : Disjoint A B) : Disjoint (incident A) (core B) := by
  apply Finset.disjoint_left.mpr
  intro e m n
  obtain ⟨x,l,a⟩ := incident_mem.mp m
  have t := core_iff.mp n
  exact Finset.disjoint_left.mp h l (by rcases a with rfl|rfl; exact t.1;exact t.2)

theorem split (h : Separate H) (s : ℝ) (C : Set Site) (ω ξ : Sample) :
    law s (⋂ A ∈ H, matchesAt s C A ω ξ) = ∏ A ∈ H, law s (matchesAt s C A ω ξ) := by
  have a : (↑H : Set (Finset Site)).PairwiseDisjoint core := by
    intro A m B n d
    exact Disjoint.mono_left (Finset.filter_subset ..) (misses (h m n d))
  have e := simultaneous (E := fun A => matchesAt s C A ω ξ) s a
    (fun _ _ => match_meas ..) (fun A _ => match_local s C A ω ξ)
  have q := congrArg ENNReal.ofReal e
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => measureReal_nonneg)] at q
  simpa [measureReal_def] using q

variable {κ : Finset Site → ℝ≥0∞}

def priceable (s : ℝ) (C : Set Site) (H : Group) (κ : Finset Site → ℝ≥0∞) (ω ξ : Sample) :=
  ∀ A ∈ H, 1 ≤ κ A * law s (matchesAt s C A ω ξ)

theorem together (h : Separate H) (a : priceable s C H κ ω ξ) :
    1 ≤ (∏ A ∈ H, κ A) * law s (⋂ A ∈ H, matchesAt s C A ω ξ) := by
  have u := Finset.prod_le_prod (s := H) a
  rw [Finset.prod_const,one_pow,Finset.prod_mul_distrib] at u
  rw [split h];exact u


theorem simultaneous_books (h : Separate W) (l : H ⊆ W)
    (m : ∀ A ∈ W, A ∉ H → book s ξ A C = book s ω A C)
    (z : ζ ∈ ⋂ A ∈ H, matchesAt s C A ω ξ) :
    ∀ A ∈ W, book s (replace (H.biUnion core) ξ ζ) A C = book s ω A C := by
  intro A u
  have out (e : Edge) (t : e ∈ incident A) (a : e ∈ H.biUnion core) :
      A ∈ H ∧ e ∈ core A := by
    obtain ⟨B,j,k⟩ := Finset.mem_biUnion.mp a
    have r : A = B := by_contra fun d =>
      Finset.disjoint_left.mp (misses (h u (l j) d)) t k
    subst B; exact ⟨j,k⟩
  by_cases v : A ∈ H
  · have e : book s (replace (core A) ξ ζ) A C = book s ω A C :=
      mem_iInter₂.mp z A v
    refine (local_book s A C _ _ ?_).trans e
    intro i f b
    have eq : f ∈ H.biUnion core ↔ f ∈ core A :=
      ⟨fun t => (out _ b t).2,fun j => Finset.mem_biUnion.mpr ⟨_,v,j⟩⟩
    simp only [replace,Finset.mem_coe,eq]
  refine (local_book s A C _ _ ?_).trans (m _ u v)
  intro i f b
  exact ite_eq_right (show f ∉ H.biUnion core from fun t => v (out f b t).1)

theorem rebuild (h : Separate W) (l : H ⊆ W)
    (m : ∀ A ∈ W, A ∉ H → book s ξ A C = book s ω A C)
    (a : priceable s C H κ ω ξ) {B P : ℝ≥0∞}
    (v : Score) (f : ∀ ζ, (∀ A ∈ W, book s (replace (H.biUnion core) ξ ζ) A C =
      book s ω A C) → P ≤ B * v (replace (H.biUnion core) ξ ζ)) (u : Measurable v) :
    P ≤ (∏ A ∈ H, κ A)*size W^H.card * B * pool s W v ξ := by
  let T := ⋂ A ∈ H, matchesAt s C A ω ξ
  have tm : MeasurableSet T := MeasurableSet.biInter (Finset.countable_toSet H)
    (fun A _ => match_meas s C A ω ξ)
  have z : Separate H := fun _ i _ j t => h (l i) (l j) t
  have d := together z a
  have e : law s T * P ≤ B * refresh s (H.biUnion core) v ξ := by
    rw [mul_comm,← setLIntegral_const,refresh,← lintegral_const_mul _ (show Measurable
        (fun ζ => v (replace (H.biUnion core) ξ ζ)) from given_meas u _ _),
      ← lintegral_indicator tm]
    apply lintegral_mono
    intro ζ
    by_cases g : ζ ∈ T
    · rw [indicator_of_mem g]
      exact f _ (simultaneous_books h l m g)
    rw [indicator_of_notMem g]
    exact bot_le
  apply le_trans (le_mul_of_one_le_left' d)
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (e.trans
    (mul_le_mul_of_nonneg_left (pool_select l _ _ _) bot_le)) bot_le) ?_
  exact le_of_eq (by ac_rfl)

end Renewal
end Account
end Room
end Trace
end Toth
