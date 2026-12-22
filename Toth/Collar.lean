module

public import Toth.Avoidance
public import Toth.Lanes

/-! Keep intermediate jumps inside a collar of the time-zero path by simultaneous slab trapping. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Set

namespace Toth
namespace Trace


def Calm (s : ℝ) (F : Finset Site) (n : ℕ) (ω : Sample) :=
  ∀ i ∈ Finset.range (pieces s), ∀ x ∈ F, Trapped (ω i) ∅ x n

def Collar (D U : Set Site) (r : ℕ) := ∀ x ∈ D, ∀ y, span x y ≤ r → y ∈ U

def Guard (ω : Sample) (x : Site) (n : ℕ) (p : Point) :=
  ∃ S : Finset Site, ClosedLayer (ω p.2.1) S ∧ p.1 ∈ S ∧
    ∀ y ∈ S, span x y ≤ (p.2.1+1)*n

theorem calm_prob (s : ℝ) (hs : 0 < s) (F : Finset Site) (n : ℕ) :
    (law s).real {ω | ¬Calm s F n ω} ≤ pieces s * (F.card:ℝ) * (1/2 : ℝ)^n := by
  let B := fun ix : ℕ × Site => {ω : Sample | ¬Trapped (ω ix.1) ∅ ix.2 n}
  let E := Finset.range (pieces s) ×ˢ F
  have sub : {ω | ¬Calm s F n ω} ⊆ ⋃ ix ∈ E, B ix := by
    intro ω h
    by_contra he
    apply h
    intro i hi x hx
    exact of_not_not fun bad => he (mem_iUnion₂.mpr ⟨(i,x),Finset.mem_product.mpr ⟨hi,hx⟩,bad⟩)
  have bd (ix : ℕ × Site) : (law s).real (B ix) ≤ (1/2 : ℝ)^n := by
    have mp : MeasurePreserving (fun ω : Sample => ω ix.1) (law s) (layerLaw s) :=
      measurePreserving_eval_infinitePi _ _
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (mp.measure_preimage_le
      {c | ¬Trapped c ∅ ix.2 n})).trans (trap_tail s hs _ _)
  apply (measureReal_mono sub (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le E B).trans
  apply (Finset.sum_le_sum (s := E) (fun ix _ => bd ix)).trans
  simp [E,Finset.card_product]

variable {s : ℝ} {ω : Sample} {F : Finset Site} {n : ℕ} {x y : Site} {p q : Point}
    {D U : Set Site}

theorem Guard.advance_step (hg : Guard ω x n p) (e : Hop s ω p q)
    (hc : Calm s F n ω) (hx : ∀ y, span x y ≤ pieces s*n → y ∈ F) :
    q.1 ∈ F ∧ (¬ timeZero q → Guard ω x n q) := by
  obtain ⟨S,hS,hp,h⟩ := hg
  have sub : ∀ y ∈ S, y ∈ F := fun y hy =>
    hx y ((h y hy).trans (Nat.mul_le_mul_right n e.1))
  rcases e.2 with ⟨_,rfl⟩|⟨t,⟨⟨ha,ho,_⟩,_⟩,rfl⟩
  · refine ⟨sub _ hp,fun hz => ?_⟩
    have hi : p.2.1+1 < pieces s := by
      by_contra hn
      exact hz ⟨ite_eq_right hn,rfl⟩
    obtain ⟨T,hT,hm,ht⟩ := (hc (p.2.1+1) (Finset.mem_range.mpr hi) _ (sub _ hp)).closed
    simp only [Guard,advance,next,hi,↓reduceIte]
    refine ⟨T,hT,hm,fun y hy => (span_triangle x p.1 y).trans ?_⟩
    rw [Nat.succ_mul]
    exact Nat.add_le_add (h _ hp) (ht _ hy)
  have hm : (jump p t).1 ∈ S := by
    have he := hS _ (Nat.zero_lt_of_lt ho)
    rcases ha with ha|ha
    · rw [ha] at hp
      simp [jump,ha,he.mp hp]
    rw [ha] at hp
    simp [jump,ha,he.mpr hp]
  exact ⟨sub _ hm,fun _ => ⟨S,hS,hm,h⟩⟩

theorem Leg.guarded (h : Leg s ω p q) (hc : Calm s F n ω)
    (hx : ∀ y, span x y ≤ pieces s*n → y ∈ F) (hg : Guard ω x n p) :
    Track s ω (↑F) p q (charge q) := by
  induction h with
  | last e =>
    rw [← Nat.zero_add (charge _)]
    exact .snoc .nil e (hg.advance_step e hc hx).1
  | @head a b c e hn _ ih =>
    obtain ⟨hb,hg'⟩ := hg.advance_step e hc hx
    have t : Track s ω (↑F) a b (0 + charge b) := .snoc .nil e hb
    simpa [charge,hn] using t.concat (ih (hg' hn))

theorem Calm.period (hc : Calm s F n ω) (hf : ∀ i, Regular (ω i))
    (h : Collar D F (pieces s*n)) (hx : x ∈ D) :
    Track s ω (↑F) (base x) (base (plane s ω x)) 1 := by
  have hm : x ∈ F := h x hx x (by simp [span])
  obtain ⟨S,cl,hs,bd⟩ := (hc 0 (Finset.mem_range.mpr (Nat.succ_pos _)) x hm).closed
  have hg : Guard ω x n (base x) := ⟨S,cl,hs,by simpa [base] using bd⟩
  simpa using (period_leg hf s x).guarded hc (h x hx) hg

theorem Calm.portion (hc : Calm s F n ω) (hf : ∀ i, Regular (ω i))
    (h : Collar D F (pieces s*n)) (x : Site) {j : ℕ}
    (hx : ∀ i < j, (plane s ω)^[i] x ∈ D) :
    Track s ω (↑F) (base x) (base ((plane s ω)^[j] x)) j := by
  induction j with
  | zero => exact .nil
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (ih fun i hi => hx i (by omega)).concat (hc.period hf h (hx j (by omega)))

theorem Calm.link (hc : Calm s F n ω) (hf : ∀ i, Regular (ω i))
    (h : Collar D F (pieces s*n)) {N j : ℕ} (hx : x ∈ D)
    (hr : Marks.Arms.route (plane s ω) D N x y j) :
    Track s ω (↑F) (base x) (base y) (j+1) := by
  rw [← hr.2.2.1]
  apply hc.portion hf h
  rintro (_|i) hi
  · exact hx
  exact hr.2.2.2 (Marks.mem_middle.mpr ⟨i,by omega,rfl⟩)

open Marks.Arms in
theorem ample_routes (hc : Calm s F n ω) (hf : ∀ i, Regular (ω i))
    {t z : ℝ} {A B : Finset Site} {N : ℕ}
    (h : ample s t z D N A B ω) (E : Finset Site) (he : (E.card:ℝ) ≤ t)
    (ha : ↑A ⊆ D) (hcol : Collar D U (pieces s*n)) (hu : U ⊆ ↑F) :
    ∃ R : Finset (Site × Site), z/8 < t⁻¹^2 * R.card ∧
      ∀ p ∈ R, p.1 ∈ A ∧ p.1 ∉ E ∧ p.2 ∈ B ∧ p.2 ∉ E ∧
      ∃ j < N, Long (plane s ω) p.1 (j+1) ∧ Track s ω U (base p.1) (base p.2) (j+1) := by
  refine ⟨pairs (plane s ω) D N (A \ E) (B \ E),h E he,?_⟩
  intro p hp
  obtain ⟨hm,⟨j,hj⟩⟩ := Finset.mem_filter.mp hp
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
  obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,hy'⟩ := Finset.mem_sdiff.mp hy
  let F' := F.filter (· ∈ U)
  have sub : (↑F' : Set Site) ⊆ U := fun _ e => (Finset.mem_filter.mp e).2
  have cal : Calm s F' n ω := fun i hi x he => hc i hi x (Finset.mem_filter.mp he).1
  have col : Collar D F' (pieces s*n) := fun x ha y he =>
    Finset.mem_filter.mpr ⟨hu (hcol x ha y he),hcol x ha y he⟩
  exact ⟨hx,hx',hy,hy',j,hj.1,hj.2.1,(cal.link hf col (ha hx) hj).weaken sub⟩


end Trace
end Toth
