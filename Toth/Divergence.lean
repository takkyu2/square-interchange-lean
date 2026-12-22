module

public import Toth.Flux
public import Toth.Many
import Mathlib.Tactic.Choose

/-! AO4. Counting crossings on four walls yields divergence, without a rate. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Trace

def heights (n : ℕ) := Finset.Icc (-(2*(n:ℤ))) (2*(n:ℤ))

theorem height_card (n : ℕ) : (heights n).card = 4 * n + 1 := by
  rw [heights,Int.card_Icc]
  omega

def exits (s : ℝ) (n : ℕ) (ω : Sample) : ℝ :=
  ∑ d : Dir, ∑ z ∈ heights n, count s (wall d n z) d n ω

theorem exits_nonneg (s : ℝ) (n : ℕ) (ω : Sample) : 0 ≤ exits s n ω :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => count_nonneg ..

theorem separated_le {s : ℝ} {ω : Sample} {n : ℕ} {A : Finset Site}
    (h : ∀ i, Regular (ω i)) (ha : A ⊆ square n) (he : Separated (plane s ω) A) :
    (A.card:ℝ) ≤ exits s n ω := by
  have obs (x : A) := crossing h (ha x.prop) (he.1 x x.prop)
  choose d z hz k hk using obs
  let D := Finset.univ.sigma fun d : Dir => (heights n).sigma fun z =>
    passes s ω (wall d n z) d n
  let f : A → D := fun x => ⟨⟨d x,z x,k x⟩,Finset.mem_sigma.mpr
    ⟨Finset.mem_univ _,Finset.mem_sigma.mpr ⟨hz x,mem_passes.mpr (hk x).1⟩⟩⟩
  have inj : Function.Injective f := by
    intro x y e
    let atPort (a : (d : Dir) × (_ : ℤ) × Index) := landing (wall a.1 n a.2.1) a.1 a.2.2
    have eq : landing (wall (d x) n (z x)) (d x) (k x) =
        landing (wall (d y) n (z y)) (d y) (k y) := congrArg (fun a : D => atPort a) e
    have hpath := (hk x).2
    rw [eq] at hpath
    apply Subtype.ext
    exact (same_orbit h hpath (hk y).2).elim (he.2 x x.prop y y.prop)
      (fun hy => (he.2 y y.prop x x.prop hy).symm)
  have hl : (A.card:ℝ) ≤ D.card := Nat.cast_le.mpr (Finset.card_le_card_of_injective inj)
  simpa only [D,Finset.card_sigma,Nat.cast_sum,exits,count] using hl

theorem integrable_exits (s : ℝ) (n : ℕ) : Integrable (exits s n) (law s) :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => integrable_count ..

theorem exits_mean (s : ℝ) (n : ℕ) :
    (∫ ω, exits s n ω ∂law s) = (4*n + 1) * 4 * flux s n := by
  unfold exits
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => integrable_count ..]
  simp_rw [integral_finsetSum _ (fun _ _ => integrable_count ..),mean_count,Finset.sum_const,
    nsmul_eq_mul,height_card,← Finset.mul_sum]
  push_cast
  unfold flux
  ring

theorem many_bound (s : ℝ) (hs : 0 < s) (k n : ℕ) :
    (law s).real {ω | Many s k (square n) ω} * k ≤ (4*n+1) * 4 * flux s n := by
  have hm := (measurable_many s k (square n)).setOf
  rw [← exits_mean,← smul_eq_mul,← integral_indicator_const _ hm]
  refine integral_mono_ae ((integrable_const _).indicator hm) (integrable_exits ..) ?_
  filter_upwards [ae_regular s hs] with ω h
  by_cases e : Many s k (square n) ω
  · rw [indicator_of_mem (show ω ∈ {ω | Many s k (square n) ω} from e)]
    obtain ⟨A,ha,rfl,he⟩ := e
    exact separated_le h ha he
  rw [indicator_of_notMem (show ω ∉ {ω | Many s k (square n) ω} from e)]
  exact exits_nonneg ..

end Trace

theorem conductance_diverges (s : ℝ) (hs : 0 < s) (ht : 0 < theta s) :
    Tendsto (conductance s) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨k,hk⟩ := exists_nat_gt (40*b)
  have h := many_limit s hs ht k (D := square) (fun x =>
    (eventually_ge_atTop (span 0 x)).mono fun _ => within_square)
  filter_upwards [h.eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num)),
    eventually_ge_atTop 1] with n hn hp
  have hb := (mul_le_mul_of_nonneg_right (le_of_lt hn) (Nat.cast_nonneg k)).trans
    (Trace.many_bound s hs k n)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hp
  unfold conductance
  nlinarith [mul_le_mul_of_nonneg_right h1 (flux_nonneg s n)]

theorem flux_pos (s : ℝ) (hs : 0 < s) (ht : 0 < theta s) (n : ℕ) : 0 < flux s n := by
  obtain ⟨m,hm,hg⟩ := ((eventually_ge_atTop n).and
    ((conductance_diverges s hs ht).eventually (eventually_gt_atTop 0))).exists
  exact (pos_of_mul_pos_right hg (Nat.cast_nonneg m)).trans_le (flux_antitone s hm)

theorem scale_diverges (s : ℝ) (hs : 0 < s) (ht : 0 < theta s) : Tendsto (scale s) atTop atTop :=
  (conductance_diverges s hs ht).comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))

end Toth
