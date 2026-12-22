module

public import Toth.WindowPrice
public import Toth.LaneSpacing

/-! A fixed first entrance and a freely renumbered second entrance. The summation identity also applies to nonmeasurable input subsets. -/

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

namespace Tube

open Planar Grid

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

  {H : Set Site} {v : I → Bool} {V : Finset Point → I → Bool}
  {J : Finset Edge} {U : Set Sample} {e : List Point}

open Ear Seal

open Renewal Renewal.Layout Renewal.KeyEdit
variable {k a N M : ℕ} {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}

variable {R₀ R₁ : Event} {U₀ W : Set Site} {δ : ℝ} {m i h : ℕ}
variable {x y : Site}

def firstAt (p : Point) (T : Point → Set Sample) : Event :=
  fun z => if z.1 = p then T z.2 else ∅

theorem known_first (p : Point) (T : Point → Set Sample) (a : ∀ q, MeasurableSet (T q)) :
    Known (firstAt p T) := by
  intro z
  unfold firstAt
  split
  · exact a _
  exact MeasurableSet.empty

theorem weight_first (μ : Measure Sample) (p : Point) (T : Point → Set Sample) :
    KeyEdit.weight μ (firstAt p T) = ∑' q, μ (T q) := by
  rw [KeyEdit.weight,tsum_prod (f := fun x y => μ (firstAt p T (x,y))),tsum_eq_single p]
  · simp [firstAt]
  intro q h
  simp [firstAt,h]

theorem count_survey (L : Lattice k D) (s : ℝ) (g : Garden.Gauge) (R : Event) :
    KeyEdit.weight (law s) R = ∑' σ : Survey L,
      KeyEdit.weight (Billing.weighted s (selection L (Layout.extend σ) s g)) R := by
  unfold KeyEdit.weight
  rw [← sum_law L s k g.h]
  simp_rw [Measure.sum_apply_of_countable]
  exact tsum_comm

theorem audit_sum (L : Lattice k D) (g : Garden.Gauge)
    (u : ∀ σ : Survey L, let μ := Billing.weighted s (selection L (Layout.extend σ) s g)
      KeyEdit.weight μ R₀ ≤ K * KeyEdit.weight μ R₁) :
    KeyEdit.weight (law s) R₀ ≤ K * KeyEdit.weight (law s) R₁ := by
  rw [count_survey L s g R₀,count_survey L s g R₁,← ENNReal.tsum_mul_left]
  exact tsum_le_tsum u

theorem pair_cuts (x y : Site) (F : Renewal.Group) : FewCuts {x,y} F := by
  intro A _
  refine le_trans (Finset.card_le_card (t := ({x,y} : Finset Site)) ?_) ?_
  · intro z b
    have j := (@Finset.mem_filter Site (fun z => z ∈ ({x,y} : Set Site))
      (fun _ => Classical.propDecidable _) A z).mp b
    simpa using j.2
  exact (Finset.card_insert_le x {y}).trans (by simp)

theorem touched_move (c : Site → Site) (D : Finset Site) (l : List Point)
    (u : Pace.Key) (π : Rename) :
    touched (unit c) (region D c) (l.map (KeyEdit.move u π)) =
      touched (unit c) (region D c) l := by
  unfold touched
  rw [List.map_map]
  rfl

namespace Divider

open Course

def fence_test (D : Finset Site) (c : Site → Site) (W : Set Site) (x y : Site) :
    PairTest := fun _ z P Q => z.1 = base x ∧ ¬timeZero z.2 ∧ P.terminal = base y ∧
      touched (unit c) (region D c) P.letters ⊆ W ∧
      ¬Walk (W \ touched (unit c) (region D c) Q.letters) x y

theorem fence_inv (D : Finset Site) (c : Site → Site) (W : Set Site) (x y : Site) :
    Invariant (fence_test D c W x y) := by
  rintro H z P Q ⟨e,d,b,t,j⟩ u κ
  simp only [fence_test,transform,rewire,Prod.map_fst,Prod.map_snd,e,b,KeyEdit.zero,
    touched_move]
  exact ⟨rfl,d,rfl,t,j⟩

def toGate (s : ℝ) (D : Finset Site) (x y : Site) : Event :=
  firstAt (base x) (fun p => outcome s D {x,y} id (aims D (base y) p))

theorem gate_known (s : ℝ) (D : Finset Site) (x y : Site) : Known (toGate s D x y) :=
  known_first _ _ (fun _ => outcome_meas)

theorem fence_apply (s : ℝ) (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge)
    (W : Set Site) (x y : Site) :
    Exchanges L σ g s {x,y} (fence_test D (owner L σ) W x y) (toGate s D x y) := by
  rintro z ω P Q i j ⟨e,d,b,t,r⟩
  refine ⟨fun w => d ?_,?_⟩
  · rw [← w,e]
    exact ⟨rfl,rfl⟩
  intro ξ P' Q' i' j' _ u
  obtain ⟨R,m⟩ := j'.1.start id
  rw [toGate,firstAt,ite_eq_left e]
  exact aim_arrival m (m.end_eq.trans (j'.end_eq.symm.trans (u.trans b)))

theorem fence_finds (s : ℝ) (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge)
    (W : Set Site) (x y : Site) :
    Finds L σ g s {x,y} (fence_test D (owner L σ) W x y) := by
  rintro z ω P Q i j ⟨e,d,b,t,r⟩ u
  rw [e] at i
  obtain ⟨l,w⟩ := thin (unit (owner L σ)) (reveal (Layout.hidden L σ g s ω)) P.letters
  obtain ⟨p,a,h,_⟩ := must_meet i b t (connected_rooms L σ) w r
  refine ⟨p,?_,_,w,a,h⟩
  by_contra y
  exact u (w.compare.mpr ⟨_,a,by simp [reveal,y],h⟩)

theorem fence_input (g : Garden.Gauge) (a : x ∈ U₀) (k : U₀ ⊆ D)
    (e : Covers D (owner L σ) U₀ W) :
    ∀ z, firstAt (base x) (instances s D U₀ W x y univ) z ⊆
      Layout.recorded L σ g s {x,y} id (fence_test D (owner L σ) W x y) z := by
  intro z ω b
  unfold firstAt at b
  split at b
  next l =>
    obtain ⟨⟨h,_⟩,t⟩ := b
    obtain ⟨P,i,r,o⟩ := confined a k e h
    obtain ⟨c,Q,j,_,f⟩ := spare_route t (owner L σ)
    exact ⟨P,Q,l.symm ▸ i,j,l,c,r,o,f⟩
  contradiction

theorem collected_price (v : Layout.Family s g a k N 4) (L : Lattice k D)
    (hx : x ∈ U₀) (d : U₀ ⊆ D) (e : ∀ σ : Site → Fin (k+1), Covers D (owner L σ) U₀ W) :
    (∑' q, law s (instances s D U₀ W x y univ q)) ≤ expFee ((a:ℝ)^53) := by
  rw [← weight_first _ (base x)]
  have b : KeyEdit.weight (law s) (toGate s D x y) ≤ 1 := by
    rw [toGate,weight_first]
    exact aim_bound ..
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left b (show 0 ≤ expFee ((a:ℝ)^53)
    from bot_le)).trans (mul_one _).le)
  apply audit_sum L g
  intro τ
  let σ := Layout.extend τ
  have j := switch_cost v.ready v.drops le_rfl (pair_cuts _ _ _) (fence_inv D (owner L σ) W x y)
    (gate_known s D x y) (fence_finds s L σ g W x y) (fence_apply s L σ g W x y)
  exact (weight_le _ (fence_input g hx d (e σ))).trans
    (j.trans (mul_le_mul_of_nonneg_right v.switch_le bot_le))

theorem wide_plaza (n : ℕ) (t : k ≤ n) (v : 0 < n) : WideBox k (plaza n) := by
  let r := ((262144*n-1:ℕ):ℤ)
  exact ⟨(-r,-r),(r,r),by dsimp [r];omega,by dsimp [r];omega,rfl⟩

theorem covers_inside {L : Lattice k (plaza n)} (t : k ≤ n)
    (σ : Site → Fin (k+1)) : Covers (plaza n) (owner L σ) (inside n) (room n) := by
  intro x hx y hy
  have w := Planar.square_iff.mp (show x ∈ square (98304*n) from hx)
  have j := room_span (area_mem.mpr ⟨show x ∈ plaza n from by
    apply Planar.square_iff.mpr
    have := L.pos;omega,rfl⟩) (show y ∈ Layout.room L σ (owner L σ x) from hy)
  unfold span at j
  exact Planar.square_iff.mpr (by omega)

open Filter

theorem all_rates (s : ℝ) (hs : 0 < s) : RatesAt s := by
  obtain ⟨a,v⟩ := (family_eventually s hs 4).exists
  refine ⟨Real.exp ((a:ℝ)^53),(Real.exp_pos _).le,?_⟩
  filter_upwards [eventually_ge_atTop (a^48)] with i e x _ y _ _
  have q := e.trans (Nat.lt_two_pow_self.le)
  obtain ⟨L⟩ := (wide_plaza _ q (by positivity)).grid (Nat.zero_lt_of_lt (v.basic.nat.trans_le v.a_k))
  refine ⟨⟨univ,?_,fun l h => ?_⟩⟩
  · rw [compl_univ,measureReal_empty]
    exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (flux_nonneg ..))
  exact (collected_price v L l h (covers_inside q)).trans (le_add_of_nonneg_right bot_le)

theorem premiums (s : ℝ) (hs : 0 < s) (b : ℕ) : Course.Bars.Post.Premium s b :=
  ⟨Fan.premiums s hs ..,Fan.premiums s hs ..,Course.Bars.long_pattern s hs,all_rates s hs⟩

end Divider

end Tube
end Account
end Room
end Trace
end Toth
