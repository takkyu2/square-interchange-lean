module

public import Toth.Visit
public import Toth.Transport
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp

/-! Sending mass to sections of a crossing or to a fast final crossing. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Trace

def bill (s : ℝ) (r l N : ℕ) (ω : Sample) :=
  1 / (N+1:ℝ) + energy s N ω / ((l:ℝ)^2 * (2*r)^2)

theorem bill_nonneg (s : ℝ) (r l N : ℕ) (ω : Sample) : 0 ≤ bill s r l N ω :=
  add_nonneg (by positivity) (div_nonneg (energy_nonneg ..) (by positivity))

theorem integrable_energy (s : ℝ) (hs : 0 < s) (N : ℕ) : Integrable (energy s N) (law s) :=
  integrable_finsetSum _ fun _ _ => integrable_stopped s hs 1 _ le_rfl

theorem integrable_bill (s : ℝ) (hs : 0 < s) (r l N : ℕ) : Integrable (bill s r l N) (law s) :=
  (integrable_const _).add ((integrable_energy s hs N).div_const _)

theorem mean_bill (s : ℝ) (hs : 0 < s) (r l N : ℕ) :
    (∫ ω, bill s r l N ω ∂law s) =
      1 / (N+1:ℝ) + (∑ m ∈ Finset.range N, stoppedMoment s 1 (m+1)) / ((l:ℝ)^2 * (2*r)^2) := by
  unfold bill
  rw [integral_add (integrable_const _) ((integrable_energy s hs N).div_const _),
    integral_div,integral_div]
  unfold energy
  rw [integral_finsetSum _ (fun _ _ => integrable_stopped s hs 1 _ le_rfl)]
  simp [stoppedMoment,stopped,pos]

abbrev Note := (Index × Site) ⊕ (Index × Site × Index)

def sender : Note → Site
  | .inl (_,x) => -x
  | .inr (_,x,_) => -x

def issued : Note → Index
  | .inl (k,_) => k
  | .inr (k,_,_) => k

def Seen (s : ℝ) (ω : Sample) (d : Dir) (r : ℕ) (k : Index) (x : Site) :=
  Active s ω 0 d k ∧ x ∈ slabSites d (4*r) ∧
    ∃ i, Track s ω (Positive d) (landing 0 d k) (base x) i

def amount (s : ℝ) (d : Dir) (r l N : ℕ) : Note → Sample → ℝ
  | .inl (k,x), ω => if Seen s ω d r k x then bill s r l N (shift x ω) else 0
  | .inr (k,x,j), ω => if Late s ω d r l k x j then 1 else 0

theorem amount_nonneg (s : ℝ) (d : Dir) (r l N : ℕ) (i : Note) (ω : Sample) :
    0 ≤ amount s d r l N i ω := by
  rcases i with ⟨k,x⟩|⟨k,x,j⟩
  · exact ite_nonneg (bill_nonneg ..) le_rfl
  exact ite_nonneg one_pos.le le_rfl

theorem measurable_active (s : ℝ) (x : Site) (d : Dir) (k : Index) :
    Measurable fun ω => Active s ω x d k :=
  measurable_const.and (measurableSet_setOfPred.mp (measurableSet_lt measurable_const
    ((measurable_pi_apply (leg x d)).comp (measurable_pi_apply k.1)).fst))

theorem integrable_amount (s : ℝ) (hs : 0 < s) (d : Dir) (r l N : ℕ) (i : Note) :
    Integrable (amount s d r l N i) (law s) := by
  rcases i with ⟨k,x⟩|⟨k,x,j⟩
  · have h : Measurable fun ω => Seen s ω d r k x :=
      (measurable_active ..).and (measurable_const.and (Measurable.exists (fun _ =>
        measurable_track ..)))
    exact ((measure_shift s x).integrable_comp_of_integrable
      (integrable_bill s hs r l N)).indicator h.setOf
  have h : Measurable fun ω => Late s ω d r l k x j :=
    (measurable_active ..).and (measurable_const.and ((measurable_quick ..).and
      (Measurable.exists fun _ => measurable_track ..)))
  exact (integrable_const (1:ℝ)).indicator h.setOf

variable {s : ℝ} {ω : Sample} {d : Dir} {k : Index} {r l n N b : ℕ} {q : Point}

theorem cover_visits (ha : Active s ω 0 d k) (h : Track s ω (slabSites d (4*r))
    (landing 0 d k) q n) (hb : 0 < b) (he : b ≤ n)
    (pays : ∀ i < b, ∀ x, Track s ω (slabSites d (4*r)) (landing 0 d k) (base x) (i+1) →
      Track s ω (slabSites d (4*r)) (base x) q (n-(i+1)) →
      1/(b:ℝ) ≤ bill s r l N (shift x ω)) :
    ∃ D : Finset Note, (∀ a ∈ D, issued a = k) ∧ 1 ≤ ∑ a ∈ D, amount s d r l N a ω := by
  have obs (i : Fin b) := h.visit (lt_of_lt_of_le i.isLt he)
  choose x hx hz hu using obs
  let f : Fin b → Note := fun i => .inl (k,x i)
  have inj : Function.Injective f := by
    intro i j e
    have ex : x i = x j := (Prod.mk.inj (Sum.inl.inj e)).2
    have hi := (hx i).weaken (slab_pos ..)
    rw [ex] at hi
    exact Fin.ext (Nat.succ.inj (hi.recover ha.start ((hx j).weaken (slab_pos ..)) ha.start).2)
  refine ⟨Finset.univ.image f,?_,?_⟩
  · intro a he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    rfl
  rw [Finset.sum_image inj.injOn]
  have lower (i : Fin b) : 1 / (b:ℝ) ≤ amount s d r l N (f i) ω := by
    have g : Seen s ω d r k (x i) := ⟨ha,hu i,_,(hx i).weaken (slab_pos ..)⟩
    simp only [f,amount,ite_eq_left g]
    exact pays i i.isLt _ (hx i) (hz i)
  have hle := Finset.sum_le_sum (s := Finset.univ) fun i _ => lower i
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    one_div,mul_inv_cancel₀ (by positivity : (b:ℝ) ≠ 0)] using hle

theorem cover_one (hw : Clean ω) (hr : 1 ≤ r) (hl : 1 ≤ l)
    (h : Through s ω 0 d (4*r) k) (he : ¬ Quick s ω 0 d r l k) (N : ℕ) :
    ∃ D : Finset Note, (∀ a ∈ D, issued a = k) ∧ 1 ≤ ∑ a ∈ D, amount s d r l N a ω := by
  by_cases late : ∃ y a, Late s ω d r l k y a
  · obtain ⟨x,j,hx⟩ := late
    exact ⟨{.inr (k,x,j)},by simp [issued],by simp [amount,hx]⟩
  obtain ⟨q,n,hn,hq⟩ := h.trim (by omega)
  push_cast at hq
  rcases lt_or_ge N n with e|e
  · refine cover_visits h.1 hn (Nat.succ_pos N) e ?_
    intro i hi x _ _
    rw [Nat.cast_succ,bill]
    exact le_add_of_nonneg_right (div_nonneg (energy_nonneg ..) (by positivity))
  have le : l ≤ n := by
    by_contra! f
    exact he ⟨h.1,q,n,by rw [coord_zero]; exact hn.weaken (slab_pos ..),
      by rw [coord_zero]; omega,f.le⟩
  refine cover_visits h.1 hn hl le ?_
  intro i hi x hx hz
  have hpay := initial_energy hw h.1 hr he late hx hz hq hi (by omega : n-(i+1) ≤ N)
  unfold bill
  apply le_add_of_nonneg_of_le (by positivity)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  apply le_trans _ (div_le_div_of_nonneg_right hpay (by positivity : 0 ≤ (l:ℝ)^2 * (2*r)^2))
  apply le_of_eq
  field_simp

theorem cover_origin (hw : Clean ω) (hr : 1 ≤ r) (hl : 1 ≤ l) (N : ℕ) (s : ℝ) (d : Dir) :
    ∃ D : Finset Note, count s 0 d (4*r) ω ≤ tally s 0 d r l ω +
      ∑ a ∈ D, amount s d r l N a ω := by
  let A := passes s ω 0 d (4*r)
  let B := fast s ω 0 d r l
  have c (k : Index) (hk : k ∈ A \ B) := cover_one hw hr hl
    (mem_passes.mp (Finset.mem_sdiff.mp hk).1)
    (fun h => (Finset.mem_sdiff.mp hk).2 (mem_fast.mpr h)) N
  obtain ⟨D,hd⟩ := disjoint_payments (S := A \ B) issued (fun a => amount s d r l N a ω) c
  refine ⟨D,le_trans ?_ (add_le_add_right hd _)⟩
  change (A.card:ℝ) ≤ (B.card:ℝ) + (A \ B).card
  exact_mod_cast (show A.card ≤ B.card + (A \ B).card by
    have e := Finset.card_sdiff_add_card_inter A B
    have hb := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := B))
    omega)

end Trace
end Toth
