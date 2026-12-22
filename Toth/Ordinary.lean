module

public import Toth.Sever

/-! Ordinary territory. One physical exchange preserves the second marked comparison as well as every rank. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit

namespace Cover

open Cycles

variable {s : ℝ} {ω ξ : Sample} {w : World} {x y a : Site} {W I : Finset Site}
  {m i n b H l : ℕ} {η : Mask}

theorem crew_in (p : Proper s w) (e : Arc (plane s w.1) w.2 a n) :
    crew s a I w ⊆ Marks.middle (plane s w.1) a n := by
  intro z hz
  obtain ⟨j,h,g⟩ := (starts_iff p).mp (Finset.mem_filter.mp hz).2
  exact h.unique e ▸ g

theorem arc_preserved (kW : covered m i W) (hx : x ∈ W) (hy : y ∈ W)
    (h : Keeps W x y (plane s ω) (plane s ξ)) (hl : b+W.card ≤ l)
    (p : Proper s (ω,η)) (q : Proper s (ξ,η)) (e : (ω,η) ∉ banned s x W b)
    (r : ArcRequest s m i x y (ω,η)) :
    Divides s (ξ,η) x y (percentage s (cell (m+i)) x (ω,η)/penalty i) (m+i) l := by
  let I := cell (m+i)
  obtain ⟨a,t,g₁,g₂,_,o,both⟩ := r
  let J := crew s a I (ω,η)
  have j : starts s a x (ω,η) := (Finset.mem_filter.mp g₁).2
  have xp : percentage s I x (ω,η) = J.card/vol (m+i) := by
    rw [percentage,ite_eq_left j.1,j.2,crew_card,cell_vol]
  have v : (ω,η) ∉ far s x b := fun k => e (.inr k)
  have d : η ∈ dark W := by by_contra k;exact e (.inl k)
  have rU (z : Site) (k : η z = true) : z ∉ W ∨ z = x ∨ z = y :=
    .inl fun u => Bool.false_ne_true ((d z u).symm.trans k)
  obtain ⟨n,ha,hx'⟩ := (starts_iff p).mp j
  have u : J ⊆ Marks.middle (plane s ω) a n := crew_in p ha
  have c := cut_middle ha p.1.injective hx' (u g₂) o
  have ep (z) (m : z ∈ J) := pos_middle ha (u m)
  have hs := c.short (ep _ g₁).1 rfl ha v
  obtain ⟨t₁,t₂⟩ := both W (t.small kW)
  have py := inside_count hx c (fun _ hz => (ep _ hz).2.2) t₁ t.member xp.le
  constructor
  · have y₀ : 0 < minimalPeriod (switched (plane s ω) x y) y := by
      rw [c.period];exact Nat.sub_pos_of_lt o
    exact transfer_loop h.retain (fun _ hz => .inl hz) (.inr (.inr rfl)) y₀
      (c.period.le.trans hs) hl py
  obtain ⟨m',u'⟩ := h.retain.arc rU (c.arc ha)
  have f {b : Site} := h.retain.middle (b := b) rU (p.1.injective.comp (Equiv.swap x y).injective) (c.arc ha) u'
  have inC (z) (hz : z ∉ W ∨ z = x ∨ z = y) (hJ : z ∈ J)
      (r : position (plane s ω) a z ≤ position (plane s ω) a x ∨
        position (plane s ω) a y < position (plane s ω) a z) :
      z ∈ crew s a I (ξ,η) := by
    obtain ⟨b₀,b₁,u⟩ := ep z hJ
    exact Finset.mem_filter.mpr ⟨t.member hJ,(starts_iff q).mpr
      ⟨m',u',f hz (u ▸ c.exterior b₁ b₀ r)⟩⟩
  have xs : starts s a x (ξ,η) :=
    (Finset.mem_filter.mp (inC x (.inr (.inl rfl)) g₁ (.inl le_rfl))).2
  conv_rhs => unfold percentage
  rw [ite_eq_left xs.1,xs.2,crew_card,cell_vol,
    le_div_iff₀ (vol_pos _)]
  apply (enough.dilute t₂ xp.le).trans
  apply Nat.cast_le.mpr
  refine Finset.card_le_card fun z hz => ?_
  obtain ⟨gz,l⟩ := out_right hy c (fun _ h => (ep _ h).2.2) hz
  exact inC z (.inl (Finset.mem_sdiff.mp hz).2) gz l

theorem ordinary (kW : covered m i W) (hx : x ∈ W) (hy : y ∈ W)
    (h : Keeps W x y (plane s ω) (plane s ξ)) (hl : W.card ≤ H*2^(2*(m+i))) :
    Outcome s m i H W x y ω ξ (penalty i) where
  rank _ _ _ _ l hk _ := rank_preserved kW hx hy h hk ((Nat.add_le_add_left hl _).trans l)
  arc _ _ _ l _ := arc_preserved kW hx hy h ((Nat.add_le_add_left hl _).trans l)


open Records.Given.Selection Trace Trace.Room

variable {D : Type} {r : Draw D} {f : Mass D} {c g : ℝ} {A J : Finset Edge}
  {C : Set Site}

def charged (i : ℕ) (f : Mass D) : Mass D :=
  fun ω a b => f ω a b * ENNReal.ofReal (penalty i)

theorem ordinary_fund (u : Balance s r A J f c) (hc : 0 ≤ c) (hg : 0 ≤ g)
    (z : 1 ≤ (∫⁻ ω, ∑' v, ∑' w, f ω v w ∂law s) + ENNReal.ofReal (tolerance g)) (i : ℕ) :
    Fund s r A J f (charged i f) (c*penalty i) (tolerance g) := by
  have t : 1 ≤ penalty i := one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by norm_num))
  have e := ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hc t)
  refine ⟨mul_nonneg hc (penalty_pos i).le,le_min (pow_nonneg hg _) (sq_nonneg _),
    ⟨u.toKernelData,fun ω => ⟨(u.table ω).input,fun j =>
      ((u.table ω).output j).trans (mul_le_mul_of_nonneg_right e bot_le)⟩⟩,
    ⟨u.toChart,?_,fun a b => (u.know a b).mul measurable_const⟩,?_,z⟩
  · intro ω ξ h
    unfold charged
    rw [u.fixed ω ξ h]
  intro ω w
  unfold charged
  rw [ENNReal.tsum_mul_right,ENNReal.ofReal_mul hc,mul_right_comm (ENNReal.ofReal c)]
  exact mul_le_mul_of_nonneg_right ((u.table ω).output w) bot_le

theorem ordinary_contract (hs : 0 < s) (hc : 0 ≤ c) (hg : 0 ≤ g)
    (u : Balance s r A J f c) (v : Works s r f J W C x y) (innerJ : Records.Given.Selection.inner J W)
    (hx : x ∈ W) (hy : y ∈ W) (cx : x ∈ C) (cy : y ∈ C) (k : x ≠ y)
    (kW : covered m i W) (hl : W.card ≤ H*2^(2*(m+i)))
    (z : 1 ≤ (∫⁻ ω, ∑' v, ∑' w, f ω v w ∂law s) + ENNReal.ofReal (tolerance g)) :
    Contract s m i H x y (c*penalty i) g D r A J W f (charged i f) := by
  refine ⟨ordinary_fund u hc hg z _,hl,?_⟩
  have mf : MeasurePreserving Prod.fst (pairLaw s) (law s) := measurePreserving_fst
  have a := mf.quasiMeasurePreserving.ae (ae_regular s hs)
  have b := (Refresh.swap_mp s J).quasiMeasurePreserving.ae a
  filter_upwards [v,a,b] with t ht hω hξ
  intro d e m₁ m₂ m₃
  have sk := innerJ.skin s t.1 t.2 C
  have ch := (ht d e m₁ m₂ m₃).effect sk hx hy cx cy k
  refine ⟨_,penalty_pos i,le_rfl,ordinary kW hx hy ⟨same ch sk hx hy cx cy hω hξ ?_⟩ hl⟩
  rintro z (w|rfl|rfl) hz
  · exact (w hz).elim
  · exact cx
  exact cy


end Cover
end Bands
end Marks
end Toth
