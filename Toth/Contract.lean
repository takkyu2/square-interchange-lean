module

public import Toth.Yield
import Mathlib.Tactic.Linarith

/-! Rank and arc tests from one conditional comparison for each nearby pair. -/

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

open Records.Given.Selection

variable {s t η d g C : ℝ} {m i b l n k H stop : ℕ} {x y : Site} {W : Finset Site}
  {ω ξ : Sample} {h : ℝ}

structure Outcome (s : ℝ) (m i H : ℕ) (W : Finset Site) (x y : Site)
    (ω ξ : Sample) (h : ℝ) : Prop where
  rank : ∀ b l k, 1 ≤ b → b+H*2^(2*(m+i)) ≤ l → 1 ≤ k → k < 64 →
    RankRequest s m i b k x y ω →
    Raises (plane s ξ) x y (rankShare s (m+i) b k ω/h) (m+i) l k
  arc : ∀ b l, 4 ≤ b → b+H*2^(2*(m+i)) ≤ l →
    ∀ z : Mask, Proper s (ω,z) → Proper s (ξ,z) → (ω,z) ∉ banned s x W b →
    ArcRequest s m i x y (ω,z) →
    Divides s (ξ,z) x y (percentage s (cell (m+i)) x (ω,z)/h) (m+i) l

def tolerance (g : ℝ) := min (g^3) (g^2)

structure Contract (s : ℝ) (m i H : ℕ) (x y : Site) (C g : ℝ) (D : Type)
    (r : Draw D) (A J : Finset Edge) (W : Finset Site) (f u : Mass D) : Prop where
  cost : Fund s r A J f u C (tolerance g)
  size : W.card ≤ H*2^(2*(m+i))
  effect : ∀ᵐ z ∂pairLaw s, ∀ v w, r z.1 v ≠ 0 → r (replace J z.1 z.2) w ≠ 0 → f z.1 v w ≠ 0 →
    ∃ h : ℝ, 0 < h ∧ f z.1 v w * ENNReal.ofReal h ≤ u z.1 v w ∧
      Outcome s m i H W x y z.1 (replace J z.1 z.2) h

def fees (H : ℕ) (C : ℝ) : ℝ := H + 2 + C

theorem fees_pos (H : ℕ) (hc : 0 ≤ C) : 0 < fees H C := by unfold fees; positivity

theorem fees_le (H : ℕ) (C : ℝ) : C ≤ fees H C := le_add_of_nonneg_left (by positivity)

theorem eta_bound (a : Inputs s η d g n stop) : η ≤ d^2 := by
  rcases le_total d 1 with h|h
  · exact a.power.trans (pow_le_pow_of_le_one a.pos.le h (by decide))
  exact a.small.trans (one_le_pow₀ h)

theorem eta_sq (a : Inputs s η d g n stop) : η^2 ≤ η := by
  simpa using pow_le_pow_of_le_one a.eta.le a.small (show 1 ≤ 2 by decide)

variable {D : Type} [Countable D] {r : Draw D} {A J : Finset Edge} {f u : Mass D}

theorem Contract.closed (p : Contract s m i H x y C g D r A J W f u)
    (hg : 0 ≤ g) (hb : 1 ≤ b) (hl : b+H*2^(2*(m+i)) ≤ l)
    (ht : l ≤ stop) (hk : 1 ≤ k) (hj : k < 64) (a : Inputs s η d g (m+i) stop) :
    Pays (law s) (RankRequest s m i b k x y) (rankShare s (m+i) b k)
      (rankResult s η (m+i) l stop k x y) (fees H C) (d^3) := by
  refine p.cost.permit.pays_add (rank_meas ..) (rankResult_int ..) (fun _ => rank_nn ..)
    (fun _ => rank_le ..) (sq_nonneg η) ?_ ?_ (fees_le ..)
  · filter_upwards [p.effect] with z hz
    intro R
    apply p.cost.charge
    intro v w hv hw h
    obtain ⟨e,bp,q,m⟩ := hz v w hv hw h
    exact pay_le bp ((m.rank b l k hb hl hk hj R).monotone ht η) q
  have h := (min_le_left (g^3) (g^2)).trans (pow_le_pow_left₀ hg a.error 3)
  have m := mul_le_mul_of_nonneg_left ((eta_sq a).trans a.power) p.cost.bound
  have v := pow_nonneg a.pos.le 3
  unfold fees tolerance
  linarith only [h,m,v,mul_nonneg (Nat.cast_nonneg (α := ℝ) H) v]

theorem Contract.opened (p : Contract s m i H x y C g D r A J W f u)
    (hs : 0 < s) (hg : 0 ≤ g) (ht : 2 ≤ t) (hb : 4 ≤ b) (hl : b+H*2^(2*(m+i)) ≤ l)
    (a : Inputs s η d g (m+i) l) (v : vol (m+i)/t ≤ η) (q : 2*t/b ≤ η) :
    Pays (joint s t) (ArcRequest s m i x y) (percentage s (cell (m+i)) x)
      (arcResult s η (m+i) l x y) (fees H C) (d^2) := by
  have h := (p.cost.permit.marks t).skip_bad (banned_meas ..)
    (banned_le hs (by linarith only [ht]) (by omega) p.size v q x)
    (mul_nonneg (by positivity) a.eta.le)
  refine h.pays_add (arc_meas ..) (arcResult_int ..) (fun _ => arc_nn ..) (fun _ => portion_le ..)
    (sq_nonneg η) ?_ ?_ (fees_le ..)
  · have mf : MeasurePreserving Prod.fst (draft s t) (joint s t) := measurePreserving_fst
    filter_upwards [(activated_mp s t).quasiMeasurePreserving.ae p.effect,
      mf.quasiMeasurePreserving.ae (proper hs t),
      (mf.comp (fresh_mp s t J)).quasiMeasurePreserving.ae (proper hs t)] with z hz u₀ u₁
    intro R
    by_cases k : z.1 ∈ banned s x W b
    · simp [skip,k]
    rw [skip,ite_eq_right k]
    apply p.cost.charge
    intro v w hv hw N
    obtain ⟨e,bp,j,m⟩ := hz v w hv hw N
    exact pay_le bp ((m.arc b l hb hl z.1.2 u₀ u₁ k R).monotone η) j
  have j := (min_le_right (g^3) (g^2)).trans (pow_le_pow_left₀ hg a.error 2)
  have u₀ := mul_le_mul_of_nonneg_left ((eta_sq a).trans (eta_bound a)) p.cost.bound
  have v₁ := mul_le_mul_of_nonneg_left (eta_bound a) (show (0:ℝ) ≤ H+1 by positivity)
  unfold fees tolerance
  linarith only [j,u₀,v₁]


def NearbyContracts (s : ℝ) (m i H : ℕ) (C g : ℝ) :=
  ∀ x ∈ cell (m+i), ∀ y ∈ cell (m+i), x ≠ y → nearby m i x y →
    ∃ D : Type, Countable D ∧ ∃ r A J W f u, Contract s m i H x y C g D r A J W f u

theorem free {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R : Ω → Prop}
    {X Y : Ω → ℝ} (h : ∀ w, ¬R w) (l : ∀ w, 0 ≤ Y w) (hc : 0 ≤ C) (hd : 0 ≤ d) :
    Pays μ R X Y C d :=
  ⟨0,integrable_zero _ _ _,ae_of_all _ fun w => ⟨le_rfl,fun a => (h w a).elim⟩,by
    simp only [Pi.zero_apply,integral_zero];exact mul_nonneg hc (add_nonneg hd (integral_nonneg l))⟩

theorem NearbyContracts.both (p : NearbyContracts s m i H C g)
    (hs : 0 < s) (hc : 0 ≤ C) (hg : 0 ≤ g) :
    RankPair s (fees H C) m i H g ∧ ArcPair s (fees H C) m i H g := by
  constructor
  · intro η d b l v k hb hl ht hk hk' a x y
    by_cases u : x ∈ cell (m+i) ∧ y ∈ cell (m+i) ∧ x ≠ y ∧ nearby m i x y
    · obtain ⟨D,inst,r,A,J,W,f,j,v⟩ := p x u.1 y u.2.1 u.2.2.1 u.2.2.2
      exact v.closed hg hb hl ht hk hk' a
    exact free (fun _ h => u h.near) (fun _ => rank_nn ..) (fees_pos _ hc).le
      (pow_nonneg a.pos.le _)
  intro t η d b l ht hb hl a v q x y
  by_cases u : x ∈ cell (m+i) ∧ y ∈ cell (m+i) ∧ x ≠ y ∧ nearby m i x y
  · obtain ⟨D,inst,r,A,J,W,f,j,o⟩ := p x u.1 y u.2.1 u.2.2.1 u.2.2.2
    exact o.opened hs hg ht hb hl a v q
  exact free (fun _ h => u h.near) (fun _ => arc_nn ..) (fees_pos _ hc).le (sq_nonneg _)

def LocalRecords (s : ℝ) :=
  ∃ (C : ℝ) (u w L H b : ℕ) (g : ℕ → ℝ), 0 ≤ C ∧ 1 ≤ L ∧
    (∀ n, 0 ≤ g n) ∧ Summable g ∧ Offers s u w b g ∧
    ∀ᶠ r in atTop, Dyadic.good s u w r →
      NearbyContracts s (r-1) (L+1) H C (g r)

theorem LocalRecords.pairs (p : LocalRecords s) (hs : 0 < s) :
    PairComparisons s := by
  obtain ⟨C,u,w,L,H,b,g,hc,hl,hn,hg,ha,k⟩ := p
  refine ⟨fees H C,u,w,L,H,b+4,g,fees_pos _ hc,hl,by omega,hn,hg,
    ha.access hn (by omega),?_⟩
  filter_upwards [k] with r hr
  exact fun h => (hr h).both hs hc (hn _)


end Cover
end Bands
end Marks
end Toth
