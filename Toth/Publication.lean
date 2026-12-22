module

public import Solution

/-!
# Cycle sizes on the square torus

Count each orbit once, sort its length with multiplicity, and normalize by the
number of vertices. The ordered edge law gives translation invariance even
though the deterministic tie convention on raw clock samples uses an order.
The fraction of vertices in long cycles has expectation equal to the tail at
the origin. Fixed-cutoff convergence then controls any diverging cutoff.
-/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Toth
namespace Torus

/-- The orbit within the chosen torus representatives, including its initial site. -/
def cycleSet (L : ℕ) (f : Site → Site) (x : Site) : Finset Site :=
  (sites L).filter fun y => ∃ n : ℕ, f^[n] x = y

/-- The image removes duplicate orbits before taking their sizes. -/
def cycles (L : ℕ) (f : Site → Site) : Finset (Finset Site) :=
  (sites L).image (cycleSet L f)

/-- Nonincreasing lengths. Distinct cycles of the same size retain their multiplicity. -/
def rankedLengths (L : ℕ) (f : Site → Site) : List ℕ :=
  ((cycles L f).val.map Finset.card).sort (· ≥ ·)

/-- Rank one is the largest cycle. Extend the list by zero outside its range. -/
def lengthAt (L : ℕ) (f : Site → Site) (i : ℕ) : ℕ :=
  if i = 0 then 0 else ((rankedLengths L f)[i-1]?).getD 0

/-- The fraction of the torus in the cycle of rank i. -/
def rankedFraction (L : ℕ) (f : Site → Site) (i : ℕ) : ℝ :=
  (lengthAt L f i : ℝ) / (sites L).card

/-- Fraction of vertices that fail to return in the first a positive iterates. -/
def longFraction (L : ℕ) (f : Site → Site) (a : ℕ) : ℝ :=
  (((sites L).filter fun x => Long f x a).card : ℝ) / (sites L).card

open Function Set

variable {L : ℕ} {x y : Site} {f : Site → Site}

theorem sites_card_pos (L : ℕ) : 0 < (sites L).card := by
  rw [(sizes L).1]
  positivity

theorem iterate_mem (hf : Injective f) (out : ∀ x ∉ sites L, f x = x) (hx : x ∈ sites L)
    (n : ℕ) : f^[n] x ∈ sites L := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [iterate_succ_apply']
    by_contra h
    exact h ((hf (out _ h)).symm ▸ ih)

theorem cycle_self (hx : x ∈ sites L) (f : Site → Site) : x ∈ cycleSet L f x :=
  Finset.mem_filter.mpr ⟨hx,0,rfl⟩

/-- For the permutations under consideration, the orbit is independent of its base point. -/
theorem same_cycle (hf : Injective f) (out : ∀ x ∉ sites L, f x = x)
    (hy : y ∈ cycleSet L f x) : cycleSet L f y = cycleSet L f x := by
  obtain ⟨_,n,rfl⟩ := Finset.mem_filter.mp hy
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨h,k,rfl⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨h,k+n,iterate_add_apply ..⟩
  rw [← Finset.card_image_of_injective (cycleSet L f x) (hf.iterate n)]
  apply Finset.card_le_card
  intro t ht
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨h,k,rfl⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨iterate_mem hf out h n,k,by
    rw [← iterate_add_apply,add_comm,iterate_add_apply]⟩

theorem disjoint_cycles (hf : Injective f) (out : ∀ x ∉ sites L, f x = x) :
    (↑(cycles L f) : Set (Finset Site)).PairwiseDisjoint id := by
  intro c hc d hd h
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hd
  exact Finset.disjoint_left.mpr fun _ ha hb =>
    h ((same_cycle hf out ha).symm.trans (same_cycle hf out hb))

theorem cover_cycles (L : ℕ) (f : Site → Site) : (cycles L f).biUnion id = sites L := by
  ext u
  constructor
  · intro h
    obtain ⟨c,hc,hu⟩ := Finset.mem_biUnion.mp h
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hc
    exact (Finset.mem_filter.mp hu).1
  intro h
  exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ h,cycle_self h f⟩

/-- The ranked lengths form an integer partition of the volume. -/
theorem partition (s : ℝ) (L : ℕ) (ω : Sample) :
    (rankedLengths L (box s L ω)).Pairwise (· ≥ ·) ∧
    (∀ k ∈ rankedLengths L (box s L ω), 0 < k) ∧
    (rankedLengths L (box s L ω)).sum = (L+3)^2 := by
  obtain ⟨hf,out⟩ := permutation s L ω
  refine ⟨Multiset.pairwise_sort ..,?_,?_⟩
  · intro k hk
    obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp hk)
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hc)
    exact Finset.card_pos.mpr ⟨x,cycle_self hx _⟩
  rw [rankedLengths,← Multiset.sum_coe,Multiset.sort_eq]
  change ∑ c ∈ cycles L (box s L ω), (id c).card = _
  rw [← Finset.card_biUnion (disjoint_cycles hf.1 out),cover_cycles,(sizes L).1]

theorem long_of_large_cycle {a : ℕ} (h : a < (cycleSet L f x).card) : Long f x a := by
  intro k hk ret
  have hp : IsPeriodicPt f (k+1) x := ret
  have sub : cycleSet L f x ⊆ (Finset.range (k+1)).image (fun j => f^[j] x) := by
    intro y hy
    obtain ⟨_,n,rfl⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_image.mpr ⟨n % (k+1),Finset.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _)),
      hp.iterate_mod_apply n⟩
  have he := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_range] at he
  omega

theorem rank_witness {i : ℕ} (hi : 1 ≤ i) (h : 0 < lengthAt L f i) :
    ∃ x ∈ sites L, (cycleSet L f x).card = lengthAt L f i := by
  unfold lengthAt at *
  rw [ite_eq_right (by omega : i ≠ 0)] at h ⊢
  cases e : (rankedLengths L f)[i-1]? with
  | none => simp [e] at h
  | some k =>
    have hm := List.mem_of_getElem? e
    obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp hm)
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hc)
    exact ⟨u,hu,rfl⟩

theorem rank_le_fraction (s : ℝ) (L : ℕ) (ω : Sample) {i a : ℕ} (hi : 1 ≤ i)
    (h : a < lengthAt L (box s L ω) i) :
    rankedFraction L (box s L ω) i ≤ longFraction L (box s L ω) a := by
  obtain ⟨hf,out⟩ := permutation s L ω
  obtain ⟨u,_,hu⟩ := rank_witness hi (Nat.zero_lt_of_lt h)
  unfold rankedFraction longFraction
  rw [← hu]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (by positivity)
  intro v hv
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,long_of_large_cycle (L := L) ?_⟩
  rwa [same_cycle hf.1 out hv,hu]

/-- The return test in the original model counts precisely the vertices of large cycles. -/
theorem long_iff_card (s : ℝ) (ω : Sample) (hx : x ∈ sites L) (a : ℕ) :
    Long (box s L ω) x a ↔ a < (cycleSet L (box s L ω) x).card := by
  refine ⟨fun h => ?_,long_of_large_cycle⟩
  let f := box s L ω
  obtain ⟨hf,out⟩ := permutation s L ω
  let g (i : ℕ) := f^[i] x
  have ne (i j : ℕ) (ij : i < j) (hj : j < a+1) (e : g i = g j) : False := by
    have eq : j = i + (j-i-1+1) := by omega
    have hret : f^[i] x = f^[i] (f^[j-i-1+1] x) := by
      rw [← iterate_add_apply,← eq]
      exact e
    exact h (j-i-1) (by omega) (((hf.1.iterate i) hret).symm)
  have inj : InjOn g ↑(Finset.range (a+1)) := by
    intro i hi j hj e
    exact le_antisymm
      (le_of_not_gt fun hji => ne _ _ hji (Finset.mem_range.mp hi) e.symm)
      (le_of_not_gt fun hij => ne _ _ hij (Finset.mem_range.mp hj) e)
  have sub : (Finset.range (a+1)).image g ⊆ cycleSet L f x := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨iterate_mem hf.1 out hx i,i,rfl⟩
  have hh := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj,Finset.card_range] at hh
  exact hh

open Period

variable {a z : ℤ}

/-- A cyclic translation, extended by the identity off the interval. -/
def turn (L : ℕ) (a z : ℤ) :=
  if lo L ≤ z ∧ z ≤ hi L then
    if z+a ≤ hi L then z+a else z+a-(L+3)
  else z

theorem turn_mem (ha : 0 ≤ a ∧ a ≤ L+3) :
    (lo L ≤ turn L a z ∧ turn L a z ≤ hi L) ↔ lo L ≤ z ∧ z ≤ hi L := by
  unfold turn hi
  split_ifs <;> omega

theorem turn_back {b : ℤ} (ha : 0 ≤ a ∧ a ≤ L+3) (hb : a+b = L+3) :
    turn L b (turn L a z) = z := by
  have hh := turn_mem (z := z) ha
  by_cases h : lo L ≤ z ∧ z ≤ hi L
  · rw [turn,ite_eq_left (hh.mpr h)]
    unfold turn hi at *
    split_ifs <;> omega
  rw [turn,ite_eq_right (mt hh.mp h),turn,ite_eq_right h]

theorem turn_next (ha : 0 ≤ a ∧ a ≤ L+3) (hz : lo L ≤ z ∧ z ≤ hi L) :
    turn L a (nextCoord L z) = nextCoord L (turn L a z) := by
  have hn : lo L ≤ nextCoord L z ∧ nextCoord L z ≤ hi L := by
    unfold nextCoord hi at *
    split <;> omega
  rw [turn,ite_eq_left hn,turn,ite_eq_left hz]
  unfold nextCoord hi at *
  split_ifs <;> omega

def rotation (L : ℕ) (a : ℤ) (ha : 0 ≤ a ∧ a ≤ L+3) : Equiv.Perm ℤ where
  toFun := turn L a
  invFun := turn L (L+3-a)
  left_inv _ := turn_back ha (by omega)
  right_inv _ := turn_back (by omega) (by omega)

theorem to_coordinate (h : lo L ≤ z ∧ z ≤ hi L) :
    ∃ p : Equiv.Perm ℤ, p 0 = z ∧
      (∀ t, (lo L ≤ p t ∧ p t ≤ hi L) ↔ lo L ≤ t ∧ t ≤ hi L) ∧
      ∀ t, (lo L ≤ t ∧ t ≤ hi L) → p (nextCoord L t) = nextCoord L (p t) := by
  let a := if z < 0 then z+(L+3) else z
  have ha : 0 ≤ a ∧ a ≤ L+3 := by unfold a; unfold hi lo at h; split <;> omega
  refine ⟨rotation L a ha,?_,fun _ => turn_mem ha,fun _ => turn_next ha⟩
  change turn L a 0 = z
  unfold turn a hi lo at *
  split_ifs <;> omega

def bondMap (p : Equiv.Perm Site) : Equiv.Perm Edge := p.prodCongr (Equiv.refl _)

structure Translation (L : ℕ) (p : Equiv.Perm Site) : Prop where
  mem_bonds : ∀ e, bondMap p e ∈ Toth.bonds L ↔ e ∈ Toth.bonds L
  endpt : ∀ e ∈ Toth.bonds L, p (endpoint L e) = endpoint L (bondMap p e)

theorem move_origin (hx : x ∈ sites L) : ∃ p : Equiv.Perm Site, p 0 = x ∧ Translation L p := by
  obtain ⟨p,hp,kp,ep⟩ := to_coordinate (sites_mem.mp hx).1
  obtain ⟨q,hq,kq,eq⟩ := to_coordinate (sites_mem.mp hx).2
  refine ⟨p.prodCongr q,Prod.ext hp hq,?_,?_⟩
  · intro e
    rw [bonds_mem,bonds_mem,sites_mem,sites_mem]
    exact and_congr (kp _) (kq _)
  rintro ⟨y,b⟩ he
  have h := sites_mem.mp (bonds_mem.mp he)
  cases b
  · exact Prod.ext (ep _ h.1) rfl
  exact Prod.ext rfl (eq _ h.2)

variable {p : Equiv.Perm Site}

/-- Relabelling a supported word conjugates its permutation. -/
theorem Translation.conjugates (h : Translation L p) {w : List Edge}
    (hw : ∀ e ∈ w, e ∈ bonds L) :
    Semiconj p (transact (endpoint L) w) (transact (endpoint L) (w.map (bondMap p))) := by
  intro u
  induction w generalizing u with
  | nil => rfl
  | cons e w ih =>
    have he := hw e (List.mem_cons_self ..)
    have hf : p (Equiv.swap e.1 (endpoint L e) u) =
        Equiv.swap (bondMap p e).1 (endpoint L (bondMap p e)) (p u) := by
      rw [← h.endpt e he,show (bondMap p e).1 = p e.1 from rfl]
      simp only [Equiv.swap_apply_def,p.injective.eq_iff,apply_ite p]
    simp only [transact,List.map_cons,List.foldl_cons,← hf]
    exact ih (fun _ k => hw _ (List.mem_cons_of_mem e k)) _

theorem Translation.long_iff (h : Translation L p) {w : List Edge}
    (hw : ∀ e ∈ w, e ∈ bonds L) (u : Site) (k : ℕ) :
    Long (transact (endpoint L) (w.map (bondMap p))) (p u) k ↔
    Long (transact (endpoint L) w) u k := by
  unfold Long
  simp only [Ne,← (h.conjugates hw).iterate_right _ u,p.injective.eq_iff]

theorem remap_fiber (p : Equiv.Perm Site) (w v : List Edge) :
    v.map (bondMap p) = w ↔ v = w.map (bondMap p).symm := by
  constructor
  · rintro rfl
    simp [List.map_map,Function.comp_def]
  · rintro rfl
    simp [List.map_map,Function.comp_def]

theorem Translation.fiber (h : Translation L p) (s : ℝ) (n : ℕ) (w : List Edge) :
    law s {ω | (ordered (bonds L) n ω).map (bondMap p) = w} =
    law s {ω | ordered (bonds L) n ω = w} := by
  by_cases hw : ∀ e ∈ w, e ∈ bonds L
  · have hv : ∀ e ∈ w.map (bondMap p).symm, e ∈ bonds L := by
      intro e he
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
      rw [← h.mem_bonds,Equiv.apply_symm_apply]
      exact hw d hd
    simp_rw [remap_fiber]
    rw [← ofReal_measureReal (μ := law s) (s := {ω | ordered (bonds L) n ω = w.map (bondMap p).symm}),
        ← ofReal_measureReal (μ := law s) (s := {ω | ordered (bonds L) n ω = w}),
        ordered_law _ _ _ _ hv,ordered_law _ _ _ _ hw,List.length_map]
  have hu : {ω | ordered (bonds L) n ω = w} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω e => hw ?_
    rw [← show ordered (bonds L) n ω = w from e]
    exact ordered_support _ _ _
  have hv : {ω | (ordered (bonds L) n ω).map (bondMap p) = w} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω e => hw ?_
    rw [← show (ordered (bonds L) n ω).map (bondMap p) = w from e]
    intro d hd
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hd
    exact (h.mem_bonds b).mpr (ordered_support _ _ _ _ hb)
  rw [hu,hv]

theorem word_event (W : Sample → List Edge) (P : List Edge → Prop) :
    {ω | P (W ω)} = ⋃ w : {w // P w}, {ω | W ω = w.val} := by
  ext ω
  simp

theorem word_probability (s : ℝ) (W : Sample → List Edge)
    (h : ∀ w, MeasurableSet {ω | W ω = w}) (P : List Edge → Prop) :
    law s {ω | P (W ω)} = ∑' w : {w // P w}, law s {ω | W ω = w.val} := by
  rw [word_event W P]
  refine measure_iUnion ?_ (fun _ => h _)
  intro i j hij
  exact Set.disjoint_left.mpr fun _ a b => hij (Subtype.ext (a.symm.trans b))

theorem Translation.invariant (h : Translation L p) (s : ℝ) (n : ℕ) (P : List Edge → Prop) :
    law s {ω | P ((ordered (bonds L) n ω).map (bondMap p))} =
    law s {ω | P (ordered (bonds L) n ω)} := by
  have hm (v : List Edge) :
      MeasurableSet {ω | (ordered (bonds L) n ω).map (bondMap p) = v} := by
    simp_rw [remap_fiber]
    exact measurable_ordered ..
  rw [word_probability s _ hm P,word_probability s _ (measurable_ordered (bonds L) n) P]
  exact tsum_congr fun w => h.fiber s n w.val

/-- Each vertex has the same return tail as the origin, including at time zero. -/
theorem vertex_tail (s : ℝ) (hx : x ∈ sites L) (k : ℕ) :
    (law s).real {ω | Long (box s L ω) x k} = torusTail s k L := by
  obtain ⟨p,rfl,h⟩ := move_origin hx
  let P (w : List Edge) := Long (transact (endpoint L) w) (p 0) k
  have act (ω : Sample) :
      box s L ω = transact (endpoint L) (ordered (bonds L) (pieces s) ω) :=
    funext (torus_action s L ω)
  unfold torusTail Measure.real
  simp_rw [act]
  apply congrArg ENNReal.toReal
  refine (h.invariant s (pieces s) P).symm.trans ?_
  apply congrArg (law s)
  ext ω
  exact h.long_iff (ordered_support _ _ ω) 0 k

/-- Arbitrary properties determined by the finite permutation are measurable. -/
theorem measurable_event (s : ℝ) (L : ℕ) (P : (Site → Site) → Prop) :
    MeasurableSet {ω | P (box s L ω)} := by
  have act (ω : Sample) :
      box s L ω = transact (endpoint L) (ordered (bonds L) (pieces s) ω) :=
    funext (torus_action s L ω)
  simp_rw [act]
  rw [word_event _ (fun w => P (transact (endpoint L) w))]
  exact MeasurableSet.iUnion fun _ => measurable_ordered ..

theorem mass_expectation (s : ℝ) (L k : ℕ) :
    Integrable (fun ω => longFraction L (box s L ω) k) (law s) ∧
    (∫ ω, longFraction L (box s L ω) k ∂law s) = torusTail s k L := by
  let g (x : Site) := {ω | Long (box s L ω) x k}.indicator (1 : Sample → ℝ)
  have hg (x : Site) (_ : x ∈ sites L) : Integrable (g x) (law s) :=
    (integrable_const (1 : ℝ)).indicator (measurable_long (measurable_box s L) x k)
  have repr (ω : Sample) :
      longFraction L (box s L ω) k = (∑ x ∈ sites L, g x ω) / (sites L).card := by
    simp only [longFraction,g,Set.indicator_apply,Pi.one_apply,Set.mem_ofPred_eq,Finset.sum_boole]
  simp_rw [repr]
  refine ⟨(integrable_finsetSum _ hg).div_const _,?_⟩
  have val (x : Site) (hx : x ∈ sites L) : (∫ ω, g x ω ∂law s) = torusTail s k L :=
    (integral_indicator_one (measurable_long (measurable_box s L) x k)).trans (vertex_tail s hx k)
  rw [integral_div,integral_finsetSum _ hg,Finset.sum_congr rfl val,Finset.sum_const,nsmul_eq_mul,
      mul_div_cancel_left₀ _ (by exact_mod_cast (sites_card_pos L).ne')]

/-- At time zero the edge word is empty with probability one. -/
theorem zero_time_identity (L : ℕ) : ∀ᵐ ω ∂law 0, box 0 L ω = id := by
  have he : (law 0).real {ω | ordered (bonds L) (pieces 0) ω = []} = 1 := by
    rw [ordered_law _ _ _ _ (by simp)]
    simp [rate,Slots.weight]
  have hn := probReal_compl_eq_one_sub (μ := law 0) (measurable_ordered (bonds L) (pieces 0) [])
  rw [he,sub_self] at hn
  have hem : ∀ᵐ ω ∂law 0, ordered (bonds L) (pieces 0) ω = [] := by
    rw [ae_iff,← ofReal_measureReal]
    exact (congrArg ENNReal.ofReal hn).trans ENNReal.ofReal_zero
  filter_upwards [hem] with ω hω
  funext x
  rw [torus_action,hω]
  rfl

theorem zero_time_tail (L : ℕ) : torusTail 0 1 L = 0 := by
  have h : ∀ᵐ ω ∂law 0, ¬Long (box 0 L ω) 0 1 := by
    filter_upwards [zero_time_identity L] with ω hω
    rw [hω]
    exact fun e => e 0 (by decide) rfl
  rw [ae_iff] at h
  simp only [not_not] at h
  rw [torusTail,measureReal_def,h,ENNReal.toReal_zero]

/-- The cutoff may vary without monotonicity. First compare with a fixed cutoff. -/
theorem moving_tail (s : ℝ) (hs : 0 ≤ s) (a : ℕ → ℕ) (ha : Tendsto a atTop atTop) :
    Tendsto (fun L => torusTail s (a L) L) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun _ =>
    hb.trans_le measureReal_nonneg,fun δ hδ => ?_⟩
  have small : ∃ k, ∀ᶠ L in atTop, torusTail s k L < δ := by
    rcases hs.eq_or_lt with h|h
    · subst s
      exact ⟨1,Eventually.of_forall fun L => (zero_time_tail L).trans_lt hδ⟩
    have limit := no_infinite_cycles s h
    obtain ⟨k,hk⟩ := (limit.2.2.2.2.2.eventually_lt_const hδ).exists
    exact ⟨k,(limit.2.1.1 k).eventually_lt_const hk⟩
  obtain ⟨k,hk⟩ := small
  filter_upwards [hk,ha.eventually (eventually_ge_atTop k)] with L hL hkL
  refine lt_of_le_of_lt ?_ hL
  refine measureReal_mono ?_
  intro ω h i hi
  exact h i (hi.trans_le hkL)

end Torus

/-- Ioffe and Tóth, Conjecture 1(i), equation (10), in dimension two.
The torus has side L+3 and volume (L+3)². The initial permutation is the identity. -/
def IoffeTothEq10 : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ i : ℕ, 1 ≤ i → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun L : ℕ => (law s).real
      {ω | ε ≤ Torus.rankedFraction L (box s L ω) i}) atTop (𝓝 0)

/-- The total fraction of vertices in cycles longer than a diverging cutoff
converges to zero in mean and in probability, at each fixed nonnegative time. -/
def VanishingLongCycleMass : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ a : ℕ → ℕ, Tendsto a atTop atTop →
    (∀ L, Integrable (fun ω => Torus.longFraction L (box s L ω) (a L)) (law s)) ∧
    Tendsto (fun L => ∫ ω, Torus.longFraction L (box s L ω) (a L) ∂law s) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun L => (law s).real
      {ω | ε ≤ Torus.longFraction L (box s L ω) (a L)}) atTop (𝓝 0)

/-- The finite graphs and clocks, the law and action of ordered swaps, the
normalization of the ranked partition, and the link to the plane model. -/
def ModelFaithfulness : Prop :=
  (∀ L : ℕ, (Torus.sites L).card = (L+3)^2 ∧ (bonds L).card = (L+3)^2 * 2 ∧
    (∀ x ∈ Torus.sites L, ∀ y ∈ Torus.sites L,
      Torus.adjacent L x y ↔ ∃! e, Torus.joins L e x y) ∧
    ∀ s ω, Function.Bijective (box s L ω) ∧ ∀ x ∉ Torus.sites L, box s L ω x = x) ∧
  (∀ L, law 0 {ω | box 0 L ω ≠ id} = 0) ∧
  (∀ s L ω, (Torus.rankedLengths L (box s L ω)).Pairwise (· ≥ ·) ∧
    (∀ k ∈ Torus.rankedLengths L (box s L ω), 0 < k) ∧
    (Torus.rankedLengths L (box s L ω)).sum = (L+3)^2 ∧
    ∀ x ∈ Torus.sites L, ∀ a, Long (box s L ω) x a ↔
      a < (Torus.cycleSet L (box s L ω) x).card) ∧
  (∀ s L (P : (Site → Site) → Prop), MeasurableSet {ω | P (box s L ω)}) ∧
  ∀ s : ℝ, 0 < s →
    MeasurePreserving (fun ω : Sample => fun e => ∑ i ∈ Finset.range (pieces s), (ω i e).1)
      (law s) (Measure.infinitePi fun _ : Edge => poissonMeasure s.toNNReal) ∧
    law s {ω | ¬ ∀ i, Function.Injective (Slots.time (ω i))} = 0 ∧
    (∀ L, (∀ ω e, e ∈ Period.ordered (bonds L) (pieces s) ω → e ∈ bonds L) ∧
      (∀ w : List Edge, (∀ e ∈ w, e ∈ bonds L) →
        (law s).real {ω | Period.ordered (bonds L) (pieces s) ω = w} =
          Real.exp (-((bonds L).card:ℝ)*s) * s^w.length / w.length.factorial) ∧
      ∀ ω x, box s L ω x =
        Period.transact (endpoint L) (Period.ordered (bonds L) (pieces s) ω) x) ∧
    Construction s ∧ Limits s

open Torus in
theorem vanishing_long_cycle_mass : VanishingLongCycleMass := by
  intro s hs a ha
  have ht := moving_tail s hs a ha
  refine ⟨fun L => (mass_expectation s L (a L)).1,?_,fun ε hε => ?_⟩
  · exact ht.congr' (Eventually.of_forall fun L => (mass_expectation s L (a L)).2.symm)
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun _ =>
    hb.trans_le measureReal_nonneg,fun δ hδ => ?_⟩
  filter_upwards [ht.eventually_lt_const (mul_pos hε hδ)] with L h
  obtain ⟨hint,he⟩ := mass_expectation s L (a L)
  apply lt_of_mul_lt_mul_left _ hε.le
  refine lt_of_le_of_lt ?_ h
  rw [← he]
  refine mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => ?_) hint ε
  change 0 ≤ longFraction L (box s L ω) (a L)
  unfold longFraction
  positivity

open Torus in
theorem ioffe_toth_eq10 : IoffeTothEq10 := by
  intro s hs i hi ε hε
  let a (L : ℕ) := ⌊ε * ((sites L).card : ℝ) / 2⌋₊
  have ha : Tendsto a atTop atTop := by
    have hc : Tendsto (fun L => (sites L).card) atTop atTop := by
      refine tendsto_atTop_mono (f := id) (fun L => ?_) tendsto_id
      rw [(sizes L).1]
      exact (Nat.le_add_right L 3).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    have hv : Tendsto (fun L => ((sites L).card : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hc
    exact tendsto_nat_floor_atTop.comp ((hv.const_mul_atTop hε).atTop_div_const (by norm_num))
  have hp := (vanishing_long_cycle_mass s hs a ha).2.2 ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
    (fun _ => measureReal_nonneg) (fun L => measureReal_mono ?_)
  intro ω h
  change ε ≤ rankedFraction L (box s L ω) i at h
  refine h.trans (rank_le_fraction s L ω hi ?_)
  have hv : 0 < ((sites L).card : ℝ) := Nat.cast_pos.mpr (sites_card_pos L)
  have hpos := mul_pos hε hv
  have hle := (le_div_iff₀ hv).mp h
  exact Nat.cast_lt (α := ℝ) |>.mp
    ((Nat.floor_le (half_pos hpos).le).trans_lt ((half_lt_self hpos).trans_le hle))

/-- Audit the model separately from the assertion about infinite cycles. -/
theorem model_faithfulness : ModelFaithfulness := by
  refine ⟨torus_geometry,fun L => ae_iff.mp (Torus.zero_time_identity L),?_,
    Torus.measurable_event,?_⟩
  · intro s L ω
    obtain ⟨h₁,h₂,h₃⟩ := Torus.partition s L ω
    exact ⟨h₁,h₂,h₃,fun _ hx => Torus.long_iff_card s ω hx⟩
  intro s hs
  obtain ⟨hc,ht⟩ := period_clocks s hs
  exact ⟨hc,ae_iff.mp ht,torus_word_law s hs,thermodynamic s hs⟩

end Toth
