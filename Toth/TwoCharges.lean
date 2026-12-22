module

public import Toth.Hook
public import Toth.WitnessMass

/-! Count auxiliary inputs in the first comparison and the unique inbound input in the second comparison. -/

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

namespace Seal

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D A : Finset Site} {C : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d : ℕ} {K : ℝ≥0∞}


open Planar

variable {P Q F G : Route} {m n r b N l h : ℕ} {u : Point}
  {v : Finset Point → Point → Bool} {U : Set Sample} {J : Finset Edge}

theorem count_close (s : ℝ) (D : Finset Site) (c : Site → I) (b N : ℕ) (Y : Set Sample) :
    ∑' u, law s (closeBy s D c b N Y u) ≤ N * law s Y := by
  let L (ω) := detect D cut c b (data s D cut c ω)
  let Z := toMeasurable (law s) Y
  let E (u) := Z ∩ {ω | u ∈ L ω ∧ (L ω).card ≤ N}
  have j (u) : closeBy s D c b N Y u ⊆ E u := fun _ h => ⟨subset_toMeasurable _ _ h.1,h.2⟩
  have m (u) : MeasurableSet (E u) := (measurableSet_toMeasurable ..).inter
    ((Set.to_countable {R | u ∈ detect D cut c b R ∧ (detect D cut c b R).card ≤ N}).measurableSet.preimage
      (data_meas s D cut c))
  have f (ω) : ∃ F : Finset Point, F.card ≤ N ∧ ∀ u, ω ∈ E u → u ∈ F := by
    by_cases h : (L ω).card ≤ N
    · exact ⟨_,h,fun _ w => w.2.1⟩
    exact ⟨∅,by simp,fun _ w => (h w.2.2).elim⟩
  have a := Many.cap (s := Z) (law s) m (fun _ => inter_subset_left) f
  rw [show law s Z = law s Y from measure_toMeasurable _] at a
  exact (tsum_le_tsum (fun u => measure_mono (j u))).trans a

def Scored (s : ℝ) (D : Finset Site) (c : Site → I) (n N : ℕ) (ω : Sample) :=
  (detect D cut c n (data s D cut c ω)).card ≤ N

def Plenty (s : ℝ) (D : Finset Site) (c : Site → I) (r m b n : ℕ) (ω : Sample) :=
  ∃ F : Finset Point, n ≤ F.card ∧ ∀ u ∈ F, Returner s ω D cut c r m b u

def firstLoss (s : ℝ) (D : Finset Site) (c : Site → I) (U : Set Sample)
    (r m b n N : ℕ) :=
  {ω | ¬(ω ∈ U ∧ Scored s D c m N ω ∧ Plenty s D c r m b n ω)}

def nextLoss (s : ℝ) (D : Finset Site) (c : Site → I) (U : Set Sample)
    (b N : ℕ) :=
  {ω | ¬(ω ∈ U ∧ Scored s D c b N ω)}

def firstFail (s : ℝ) (D : Finset Site) (c : Site → I) (U : Set Sample)
    (v : Finset Point → Point → Bool) (r m b n N : ℕ) (u : Point) :=
  {ω ∈ reaches s n | ω ∈ U ∧ Scored s D c m N ω ∧ Returner s ω D cut c r m b u ∧
      ω ∈ blocked s D c v origin u}

def nextFail (s : ℝ) (D : Finset Site) (c : Site → I) (U : Set Sample)
    (v : Finset Point → Point → Bool) (r b N : ℕ) (u : Point) :=
  {ω ∈ middle s D c r b | ω ∈ U ∧ Scored s D c b N ω ∧ ω ∈ inbound s D c u ∧
      ω ∈ blocked s D c v u origin}

theorem first_bound (k : OpenPrice s D cut c J v U K) (i : (0:Site) ∈ D)
    (w : localizes D c v m) (r b n N h : ℕ) :
    h * law s (reaches s n) ≤
      h * law s (firstLoss s D c U r m b h N) +
      ((∑' u, law s (firstFail s D c U v r m b n N u)) + K * ((N+1:ℕ) * law s (middle s D c r b))) := by
  let X := firstLoss s D c U r m b h N
  let E (u) := {ω ∈ reaches s n | ω ∈ U ∧ Scored s D c m N ω ∧ Returner s ω D cut c r m b u}
  have j : reaches s n ⊆ X ∪ (reaches s n \ X) := fun _ t => or_iff_not_imp_left.mpr (fun e => ⟨t,e⟩)
  have a : h * law s (reaches s n \ X) ≤ ∑' u, law s (E u) := by
    apply Many.charge
    rintro ω ⟨z,l⟩
    obtain ⟨t,g,F,r,f⟩ := not_not.mp l
    exact ⟨F,r,fun u m => ⟨z,t,g,f u m⟩⟩
  let Y := closeBy s D c m (N+1) (middle s D c r b)
  have c₀ (u) : law s (E u) ≤ law s (firstFail s D c U v r m b n N u) + K*law s (Y u) := by
    let Z := blocked s D c v origin u
    have j : E u ⊆ firstFail s D c U v r m b n N u ∪ (E u \ Z) := by
      intro ω t
      by_cases a : ω ∈ Z
      · exact .inl ⟨t.1,t.2.1,t.2.2.1,t.2.2.2,a⟩
      exact .inr ⟨t,a⟩
    refine ((measure_mono j).trans (measure_union_le ..)).trans
      (add_le_add le_rfl (k.bound (a := origin) (b := u) ?_))
    rintro ω ⟨⟨_,p,x,y⟩,t⟩
    obtain ⟨_,q⟩ := (initial (s := s) (ω := ω) i).start c
    exact ⟨p,leading q y w x t⟩
  refine (mul_le_mul_of_nonneg_left ((measure_mono j).trans
    (measure_union_le ..)) bot_le).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl (a.trans ((tsum_le_tsum c₀).trans ?_))
  rw [tsum_add,ENNReal.tsum_mul_left]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (count_close ..) bot_le)


theorem next_bound (k : OpenPrice s D cut c J v U K) (w : localizes D c v b)
    (j : D ⊆ square (n-1)) (away : ∀ ω ∈ U, avoids s ω D c v l) (r N : ℕ) :
    law s (middle s D c r b) ≤ law s (nextLoss s D c U b N) +
      ((∑' u, law s (nextFail s D c U v r b N u)) +
      K * ((N+1:ℕ) * law s (reaches s l \ reaches s n))) := by
  let X := nextLoss s D c U b N
  let E (u) := {ω ∈ middle s D c r b | ω ∈ U ∧ Scored s D c b N ω ∧ ω ∈ inbound s D c u}
  have j₀ : middle s D c r b ⊆ X ∪ ⋃ u, E u := by
    intro ω t
    apply or_iff_not_imp_left.mpr
    intro no
    obtain ⟨w,x⟩ := not_not.mp no
    obtain ⟨_,i,e,_⟩ := id t
    obtain ⟨u,_,f,r,h⟩ := returning i e
    exact mem_iUnion.mpr ⟨u,t,w,x,r,_,f,h⟩
  let Y := closeBy s D c b (N+1) (reaches s l \ reaches s n)
  have c₀ (u) : law s (E u) ≤ law s (nextFail s D c U v r b N u) + K*law s (Y u) := by
    let Z := blocked s D c v u origin
    have j₁ : E u ⊆ nextFail s D c U v r b N u ∪ (E u \ Z) := by
      intro ω t
      by_cases a : ω ∈ Z
      · exact .inl ⟨t.1,t.2.1,t.2.2.1,t.2.2.2,a⟩
      exact .inr ⟨t,a⟩
    refine ((measure_mono j₁).trans (measure_union_le ..)).trans
      (add_le_add le_rfl (k.bound (a := u) (b := origin) ?_))
    rintro ω ⟨⟨z,p,x,y⟩,t⟩
    exact ⟨p,trailing w (away _ p) j x z y t⟩
  refine ((measure_mono j₀).trans (measure_union_le ..)).trans
    (add_le_add le_rfl ((measure_iUnion_le ..).trans ((tsum_le_tsum c₀).trans ?_)))
  rw [tsum_add,ENNReal.tsum_mul_left]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (count_close ..) bot_le)


end Seal
end Account
end Room
end Trace
end Toth
