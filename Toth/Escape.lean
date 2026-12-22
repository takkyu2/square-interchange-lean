module

public import Toth.Quick
public import Toth.Fourth
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp

/-! AK2. Many starting points moving far force many fast traversals. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Trace

variable {s : ℝ} {ω : Sample} {p q : Point} {n l : ℕ}

theorem square_mono {m n : ℕ} (h : m ≤ n) : square m ⊆ square n := by
  intro x hx
  simp only [square,Finset.mem_product,Finset.mem_Icc] at hx ⊢
  omega

theorem Hop.close (h : Hop s ω p q) (e : p.1 ∈ square n) : q.1 ∈ square (n+1) := by
  by_contra hn
  obtain ⟨d,hd⟩ := coord_out hn
  have hp := coord_mem e d
  obtain ⟨_,k,_,rfl⟩ := h.cross hp (by omega)
  simp only [landing,coord_move] at hd
  omega

theorem Track.first_exit {U : Set Site} (h : Track s ω U p q l)
    (hp : p.1 ∈ square n) (hq : q.1 ∉ square n) :
    ∃ z i, i ≤ l ∧ Track s ω (square (n+1) : Set Site) p z i ∧ z.1 ∉ square n := by
  have step : (q.1 ∈ square n ∧ Track s ω (square (n+1) : Set Site) p q l) ∨
      ∃ z i, i ≤ l ∧ Track s ω (square (n+1) : Set Site) p z i ∧ z.1 ∉ square n := by
    clear hq
    induction h with
    | nil => exact .inl ⟨hp,.nil⟩
    | @snoc a b i _ e _ ih =>
      rcases ih with ⟨hx,hr⟩|⟨z,k,hk,f⟩
      · have u := hr.snoc e (e.close hx)
        by_cases hb : b.1 ∈ square n
        · exact .inl ⟨hb,u⟩
        exact .inr ⟨_,_,le_rfl,u,hb⟩
      exact .inr ⟨z,k,by omega,f⟩
  exact step.resolve_left fun e => hq e.1

theorem fast_exit {x : Site} (h : ∀ i, Regular (ω i)) (hn : 1 ≤ n)
    (hx : x ∈ square n) (ho : (plane s ω)^[l] x ∉ square (2*n-1)) :
    ∃ d : Dir, ∃ z ∈ heights n, ∃ k : Index, ∃ i ∈ Finset.range (l+1),
      Quick s ω (wall d n z) d n l k ∧
        Track s ω (square (2*n) : Set Site) (base x) (landing (wall d n z) d k) i := by
  have hp : (base x).1 ∈ square (2*n-1) := square_mono (by omega : n ≤ 2*n-1) hx
  obtain ⟨u,m,hm,H,hu⟩ := (full_track h s x l).first_exit hp ho
  rw [show 2*n-1+1 = 2*n by omega] at H
  obtain ⟨d,hd⟩ := coord_out hu
  obtain ⟨y,hy,e,k,hk,i,j,hi,hj,eq⟩ :=
    H.depart (t := n) (d := d) (square_mono (by omega : n ≤ 2*n) hx)
      (coord_mem hx d) (by omega)
  refine ⟨d,along d y,by simpa [heights] using along_mem (m := 2*n) hy d,
    k,i,Finset.mem_range.mpr (by omega),?_⟩
  rw [← e,decompose]
  exact ⟨⟨hk,u,j,by rw [e]; exact hj,by omega,by omega⟩,hi⟩

def exitTotal (s : ℝ) (n l : ℕ) (ω : Sample) : ℝ :=
  ∑ d : Dir, ∑ z ∈ heights n, tally s (wall d n z) d n l ω

theorem fast_injection {A : Finset Site} (h : ∀ i, Regular (ω i)) (hn : 1 ≤ n)
    (ha : A ⊆ square n) (ho : ∀ x ∈ A, (plane s ω)^[l] x ∉ square (2*n-1)) :
    (A.card:ℝ) ≤ (l+1:ℝ) * exitTotal s n l ω := by
  have obs (x : A) := fast_exit h hn (ha x.prop) (ho x x.prop)
  choose d z hz k i hi hk using obs
  let D := Finset.univ.sigma fun d : Dir => (heights n).sigma fun z =>
    fast s ω (wall d n z) d n l
  let F := Finset.range (l+1) ×ˢ D
  let f : A → F := fun x => ⟨(i x,⟨d x,z x,k x⟩),Finset.mem_product.mpr
    ⟨hi x,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_sigma.mpr
      ⟨hz x,mem_fast.mpr (hk x).1⟩⟩⟩⟩
  have inj : Function.Injective f := by
    intro x y e
    let atPort (a : (d : Dir) × (_ : ℤ) × Index) := landing (wall a.1 n a.2.1) a.1 a.2.2
    have eq : landing (wall (d x) n (z x)) (d x) (k x) =
        landing (wall (d y) n (z y)) (d y) (k y) := congrArg (fun a : F => atPort a.val.2) e
    have ei : i x = i y := congrArg (fun a : F => a.val.1) e
    have hpath := (hk x).2
    rw [eq,ei] at hpath
    exact Subtype.ext (hpath.unique_source (hk y).2 h)
  have h' : (A.card:ℝ) ≤ F.card := Nat.cast_le.mpr (Finset.card_le_card_of_injective inj)
  simpa only [F,D,Finset.card_product,Finset.card_range,Finset.card_sigma,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,Nat.cast_sum,exitTotal,tally] using h'

theorem integrable_exitTotal (s : ℝ) (n l : ℕ) : Integrable (exitTotal s n l) (law s) :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => integrable_tally ..

theorem mean_exitTotal (s : ℝ) (n l : ℕ) :
    (∫ ω, exitTotal s n l ω ∂law s) = (4*n + 1) * 4 * fastFlux s n l := by
  unfold exitTotal
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => integrable_tally ..]
  simp_rw [integral_finsetSum _ (fun _ _ => integrable_tally ..),mean_tally,Finset.sum_const,
    nsmul_eq_mul,height_card,← Finset.mul_sum]
  push_cast
  unfold fastFlux
  ring

theorem escape_count (s : ℝ) (hs : 0 < s) (n l : ℕ) (hn : 1 ≤ n) :
    ((2*n+1:ℝ)^2) * (law s).real {ω | 8*(n:ℝ) ≤ walkSize s l ω} ≤
      (l+1) * ((4*n+1) * 4 * fastFlux s n l) := by
  let E := {ω | 8*(n:ℝ) ≤ walkSize s l ω}
  let X := fun (x : Site) (ω : Sample) => E.indicator (fun _ => (1:ℝ)) (shift x ω)
  have mE : MeasurableSet E := measurableSet_le measurable_const (measurable_walkSize s l)
  have hi (x : Site) : Integrable (X x) (law s) :=
    (measure_shift s x).integrable_comp_of_integrable ((integrable_const _).indicator mE)
  have he (x : Site) : ∫ ω, X x ω ∂law s = (law s).real E := by
    unfold X
    rw [← integral_map (measure_shift s x).measurable.aemeasurable
      (measurable_const.indicator mE).aestronglyMeasurable,(measure_shift s x).map_eq,
      integral_indicator_const _ mE,smul_eq_mul,mul_one]
  have hb : (∫ ω, ∑ x ∈ square n, X x ω ∂law s) ≤ ∫ ω, (l+1:ℝ)*exitTotal s n l ω ∂law s := by
    apply integral_mono_ae (integrable_finsetSum _ (fun x _ => hi x))
      ((integrable_exitTotal ..).const_mul _)
    filter_upwards [ae_regular s hs,ae_all_iff.2 (fun x =>
      (measure_shift s x).quasiMeasurePreserving.ae (ae_regular s hs))] with ω h hw
    simp only [X,indicator]
    rw [Finset.sum_boole]
    refine fast_injection h hn (Finset.filter_subset _ _) ?_
    intro x hx ho
    obtain ⟨hx,hg⟩ := Finset.mem_filter.mp hx
    have hd : 8*n ≤ span 0 (pos s l (shift x ω)) := by exact_mod_cast (show
      8*(n:ℝ) ≤ (span 0 (pos s l (shift x ω)) : ℝ) from hg)
    have e := translated_iterate (s := s) (ω := ω) (v := x) (hw x) 0 l
    rw [zero_add] at e
    change pos s l (shift x ω) + x = _ at e
    rw [← e] at ho
    simp only [square,Finset.mem_product,Finset.mem_Icc,Prod.fst_add,Prod.snd_add] at hx ho
    simp only [span,Prod.fst_zero,Prod.snd_zero] at hd
    omega
  rw [integral_finsetSum _ (fun x _ => hi x),integral_const_mul,mean_exitTotal] at hb
  simpa only [he,Finset.sum_const,nsmul_eq_mul,square_card,Nat.cast_pow,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hb

theorem count_escape (s : ℝ) (hs : 0 < s) : Transit.CountsEscape s (fastCount s) := by
  refine ⟨40,by norm_num,fun l i hl => ?_⟩
  have hn : 1 ≤ (2:ℕ)^i := one_le_pow₀ (by decide)
  have h := escape_count s hs _ l hn
  push_cast at h
  have h1 : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  have h2 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have h3 := fastFlux_nonneg s (2^i) l
  rw [le_div_iff₀ (by positivity),mul_comm,fastCount]
  refine (mul_le_mul_of_nonneg_right (show ((2:ℝ)^i)^2 ≤ (2*2^i + 1)^2 by
    gcongr; linarith) measureReal_nonneg).trans (h.trans ?_)
  calc
    _ ≤ (2*(l:ℝ)) * ((5*2^i) * 4 * fastFlux s (2^i) l) := by gcongr <;> linarith
    _ = _ := by ring

end Trace
end Toth
