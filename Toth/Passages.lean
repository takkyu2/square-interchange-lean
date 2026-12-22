module

public import Toth.SlotTrace
public import Toth.Concentrated

/-! Two-sided concentration for any single-path test in any bounded region. -/

@[expose] public section
noncomputable section

open Classical Function Set MeasureTheory ProbabilityTheory Filter

namespace Toth
namespace Trace

namespace Dial


open Slots Readers Topology Real

variable {F : Finset Edge} {U : Set Site} {s : ℝ}

theorem measurable_accepts (s : ℝ) (U C : Set Site)
    (P : Edge → Logbook → Prop) (g : Pin) :
    Measurable fun ω => accepts (real ω) s U C g P := by
  have hm : Measurable fun ω => (real ω).lit g.1 g.2 :=
    measurableSet_setOfPred.mp (measurableSet_lt measurable_const
      ((measurable_pi_apply g.2.1).comp (measurable_pi_apply g.1)).fst)
  refine measurable_const.and (hm.and (Measurable.exists fun z => Measurable.and ?_ measurable_const))
  exact measurable_path (R := fun ω (x y : Point × Logbook) => free U C x.1 ∧
    stepAt (real ω) s x.1 y.1 ∧ y.2 = letter y.1 :: x.2)
    (fun x y => measurable_const.and ((measurable_hop s x.1 y.1).and measurable_const)) _ _

theorem measurable_number (s : ℝ) (F : Finset Edge) (U C : Set Site)
    (P : Edge → Logbook → Prop) : Measurable (number s F U C P) := by
  have eq : number s F U C P = fun ω =>
      ∑' g : Pin, if g.1 < pieces s ∧ g.2.1 ∈ F ∧ accepts (real ω) s U C g P then (1:ℝ) else 0 := by
    funext ω
    rw [tsum_eq_sum (s := pins s F ω) (fun g h => ite_eq_right (fun e =>
      h (mem_pins.mpr ⟨e.1,e.2.1,e.2.2.2.1⟩))),Finset.sum_boole]
    unfold number accepted
    congr 2
    ext g
    rw [Finset.mem_filter,Finset.mem_filter]
    exact and_congr_right fun h => ⟨fun k =>
      ⟨(mem_pins.mp h).1,(mem_pins.mp h).2.1,k⟩,fun k => k.2.2⟩
  rw [eq]
  exact Measurable.tsum fun g => Measurable.ite (Measurable.and measurable_const
    (measurable_const.and (measurable_accepts s U C P g))).setOf measurable_const measurable_const

theorem concentrated_number (s : ℝ) (hc : covers F U) (C : Set Site)
    (P : Edge → Logbook → Prop) :
    Concentrated (law s) (number s F U C P) := by
  let W := fun (n : ℕ) ω => Readers.count (claim U C P) (input s F (bin n) ω)
  refine Concentrated.limit (W := W) (measurable_number ..)
    (fun _ => Nat.cast_nonneg _) (fun ω => le_trans ?_ (pin_card_le s F ω)) (total_exp s F)
    (fun n ω => (le_abs_self _).trans (prize_bound ..)) (fun n => ?_) ?_
  · exact Nat.cast_le.mpr (Finset.card_filter_le ..)
  · exact Concentrated.binary (prior s F (bin n)) (input s F (bin n))
      (measurable_input s F (measurable_bin n)) (input_integral s F (measurable_bin n))
      (reads_claim U C P) (two s F n U C) (claim_binary s F n U C P)
  filter_upwards [number_aligned s hc C P] with ω h
  exact tendsto_const_nhds.congr' (h.mono fun _ k => k.symm)

def frame (U : Finset Site) : Finset Edge :=
  U.biUnion fun x => Finset.univ.image (leg x)

theorem frame_covers (U : Finset Site) : covers (frame U) (↑U) := by
  intro x hx e h
  refine Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ?_⟩
  rcases h with rfl|rfl
  · exact ⟨(true,e.2),Finset.mem_univ _,rfl⟩
  exact ⟨(false,e.2),Finset.mem_univ _,by simp [leg,tip]⟩

def passages (s : ℝ) (U : Finset Site) (C : Set Site) (P : Edge → Logbook → Prop) :=
  number s (frame U) U C P

theorem concentrated (s : ℝ) (U : Finset Site) (C : Set Site) (P : Edge → Logbook → Prop) :
    Concentrated (law s) (passages s U C P) :=
  concentrated_number s (frame_covers U) C P


end Dial
end Trace
end Toth
