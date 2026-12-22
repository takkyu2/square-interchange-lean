module

public import Toth.ArcLevels

/-! Measurability of the two requests, including the order of visits in the selected finite set. -/

@[expose] public section
noncomputable section

open Classical Function Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace Toth
namespace Marks
namespace Bands
namespace Cover

open Cycles Trace Trace.Room Excursion Transit
open Trace.Room.Account Trace.Room.Account.Tube.Passage

variable {s : ℝ} {ω ξ : Sample} {D W I J : Finset Site} {A B U V : Set Site}
  {p q z : Point} {x y v a b u w : Site} {m i n j k r h d l N H : ℕ}
  {P Q R : List Point} {f g σ : Site → Site} {φ : Point → Point}
  {F G : Point → Point → Prop} {Y : ℕ → Set Sample} {η : Mask} {α β δ : ℝ}

variable {T : Finset Loop} {C : Loop} {b₀ b₁ stop : ℕ}

variable {c ε t t₀ : ℝ} {e : ℝ≥0∞} {E : Set Sample}

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
  {X Z : Ω → ℝ} {S : Ω → Prop}

theorem position_meas (s : ℝ) (a x : Site) : Measurable (fun ω => position (plane s ω) a x) := by
  let p (ω : Sample) (n : ℕ) := (plane s ω)^[n] a = x ∨ ¬Reach (plane s ω) a x
  have t (ω) : ∃ n, p ω n := by
    by_cases h : Reach (plane s ω) a x
    · obtain ⟨n,e⟩ := h
      exact ⟨n,.inl e⟩
    exact ⟨0,.inr h⟩
  have m (n) : MeasurableSet {ω | p ω n} :=
    (((measurable_iterate (measurable_plane s) a n).eq_const x).or
      (measurable_reach (measurable_plane s) a x).not).setOf
  have e (ω) : position (plane s ω) a x = Nat.find (t ω) := by
    unfold position
    split <;> rename_i h
    · exact le_antisymm (Nat.find_min' h ((Nat.find_spec (t ω)).resolve_right (not_not.mpr h)))
        (Nat.find_min' (t ω) (.inl (Nat.find_spec h)))
    exact (Nat.eq_zero_of_le_zero (Nat.find_min' (t ω) (m := 0) (.inr h))).symm
  exact (funext e).symm ▸ (measurable_find (p := p) t m)

theorem filter_sites (I : Finset Site) (p : Ω → Site → Prop) [∀ ω, DecidablePred (p ω)]
    (m : ∀ a, MeasurableSet {ω | p ω a}) : Measurable (fun ω => I.filter (p ω)) := by
  let f (b : I → Bool) := Finset.univ.image (fun z : I => z.val) |>.filter
    (fun z => ∃ i : I, i.val = z ∧ b i = true)
  let b (ω : Ω) (i : I) := if p ω i then true else false
  have t : Measurable b := Measurable.of_eval fun i =>
    Measurable.ite (m i) measurable_const measurable_const
  have e : (fun ω => I.filter (p ω)) = f ∘ b := by
    funext ω
    ext z
    simp [f,b,Subtype.exists]
  rw [e]
  exact (Measurable.of_discrete (f := f)).comp t

theorem crew_meas (s : ℝ) (a : Site) (I : Finset Site) :
    Measurable (crew s a I) := filter_sites I _ (measurable_starts s a)

theorem front_meas (s : ℝ) (a x y : Site) (I : Finset Site) :
    Measurable (fun ω => front I (position (plane s ω) a) x y) := by
  apply filter_sites
  intro z
  exact (measurableSet_le (position_meas s a x) (position_meas s a z)).inter
    (measurableSet_lt (position_meas s a z) (position_meas s a y))

theorem split_meas (s : ℝ) (a x y : Site) (I : Finset Site) (m i : ℕ) :
    Measurable (fun ω => splitAt I m i (position (plane s ω) a) x y) := by
  let r := {J : Finset Site | ∀ D, small I i D → enough I i (J \ D) ∧ enough I i ((I \ J) \ D)}
  exact measurable_const.and (measurable_const.and (measurable_const.and
    ((measurableSet_setOfPred.mp (measurableSet_lt (position_meas s a x)
      (position_meas s a y))).and (measurableSet_setOfPred.mp
        ((front_meas s a x y I) (Set.to_countable r).measurableSet)))))

theorem arc_request_meas (s : ℝ) (m i : ℕ) (x y : Site) :
    Measurable (ArcRequest s m i x y) := by
  apply Measurable.exists
  intro a
  have h : Measurable (fun w : World => ∃ I : Finset Site,
      crew s a (cell (m+i)) w = I ∧ Spread m i I ∧ splitAt I m i (position (plane s w.1) a) x y) :=
    Measurable.exists fun I => ((crew_meas _ _ _).eq_const I).and
      (measurable_const.and ((split_meas s a x y I m i).comp measurable_fst))
  simpa using h

theorem rank_share_meas (s : ℝ) (n b k : ℕ) : Measurable (rankShare s n b k) :=
  (ranked_meas ..).div_const _

theorem rank_request_meas (s : ℝ) (m i b k : ℕ) (x y : Site) :
    Measurable (RankRequest s m i b k x y) := by
  apply Measurable.exists
  intro L
  have l := (loops_meas s (cell (m+i)) b univ)
  have k₀ : Measurable (fun ω => L ⊆ loops (plane s ω) (cell (m+i)) b univ) :=
    (Measurable.of_discrete (f := fun Q : Finset Loop => L ⊆ Q)).comp l
  refine k₀.and (measurable_const.and (Measurable.and (Measurable.forall fun C =>
    measurable_const.imp (measurable_const.and ?_)) ?_))
  · exact measurableSet_setOfPred.mp (measurableSet_le (rank_share_meas ..) measurable_const)
  exact Measurable.exists fun C => measurable_const.and (Measurable.exists fun a =>
    measurable_const.and (split_meas s a x y (C ∩ cell (m+i)) m i))

theorem upper_meas (p : Measurable S) (h : Measurable X) (t : ℝ) : MeasurableSet (upper S X t) :=
  p.setOf.inter (measurableSet_le measurable_const h)

theorem highValue_meas (k : Measurable Z) (i : ℕ) (ε t : ℝ) (d : ℕ) :
    MeasurableSet (highValue i ε Z t d) :=
  measurableSet_le measurable_const (measurable_const.mul (measurable_const.mul
    (measurable_const.add k)))

theorem armInput_meas (s : ℝ) (m i : ℕ) (x y : Site) (W : Finset Site) (b : ℕ) (t : ℝ) :
    MeasurableSet (armInput s m i x y W b t) :=
  (upper_meas (arc_request_meas ..) (percentage_meas ..) t).diff (banned_meas ..)

end Cover
end Bands
end Marks
end Toth
