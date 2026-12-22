module

public import Toth.Timed

/-! Coarse wall refresh and full recovery. Only cells with a frozen wall need the capacity bound. -/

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

namespace Renewal

open Real Filter

variable {s : ℝ} {D A B : Finset Site} {ω ζ ξ η : Sample} {X : Finset Edge}
  {C : Set Site} {H W : Group} {p v : Score} {k : ℝ≥0∞} {d b : ℕ}

open Toth.Change
variable {c e : Layer} {F V : Finset Edge} {u t : Tick}
  {T : Finset U} {n N : ℕ} {a r : ℝ}


structure Budget (s : ℝ) (A : Finset Site) (C : Set Site) (F : Finset Edge)
    (ω : Sample) (d : ℕ) (a : ℝ) (b : ℕ) : Prop where
  small : a ≤ 1
  min : 8 ≤ (b:ℝ)
  exp : Real.exp 1 ≤ b
  diam : 1 ≤ d
  room : d ≤ b
  cap : A.card * 2 ≤ b
  edges : (core A).card ≤ b
  rate : 1 ≤ (b:ℝ)*((Toth.rate s:ℝ)*a)
  short : Short A d
  ready : walls A ⊆ F ∨ (gates s ω A C).card + 1 < A.card
  out : ∀ i < pieces s, Gapped (walls A \ F) a (ω i)

def ticksTotal (s : ℝ) (A : Finset Site) (ω : Sample) :=
  ∑ i : Block s, ((ticks (walls A) (ω i)).card + 1)

def effort (s : ℝ) (A : Finset Site) (C : Set Site) (ω : Sample) (d : ℕ) :=
  2*d*(A.card+(gates s ω A C).card)

def fullFee (s : ℝ) (A : Finset Site) (C : Set Site) (ω : Sample) (d b : ℕ) :=
  batchFee b d A + preservation s A b (effort s A C ω d) (ticksTotal s A ω)

theorem Budget.good (hs : 0 < s) (u : walls A ⊆ V)
    (z : Budget s A C F ω d a b) (l : (effort s A C ω d:ℝ) ≤ b)
    (w : timed s F V r ω ξ) (e : 0 < r) (t : a ≤ r)
    (p : Distinct ω) (j : Fair s ξ A) :
    1 ≤ fullFee s A C ω d b * law s (matchesAt s C A ω ξ) := by
  have g : Separated s A ξ a := fun i k =>
    (w i k).gapped u t (p i) (z.out i k)
  have v := w.gates_same A C
  unfold fullFee
  rcases z.ready with h|h
  · have x : 2*d*Fintype.card (Board s A ξ C) ≤ effort s A C ω d := by
      simp [Board,Deck,effort,v]
    have n : Fintype.card (Row s A ξ) = ticksTotal s A ω := by
      unfold Row ticksTotal
      rw [Fintype.card_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(w _ (Finset.mem_range.mp i.property)).ticks_eq (walls A)]
      simp [Rows,Gap]
    have o := (w.sameWall e h p).ready hs z.exp x l z.rate z.small g p j z.short
    rw [n] at o
    exact o.trans (mul_le_mul_of_nonneg_right le_add_self bot_le)
  have y : DoorCost s C A ω d b := ⟨z.short,h,z.edges,(Nat.mul_comm ..).trans_le z.cap⟩
  exact (y.ready hs z.min z.exp z.diam z.room z.small z.rate v g j).trans
    (mul_le_mul_of_nonneg_right le_self_add bot_le)

def admixture (s : ℝ) (F : Finset Edge) (W : Group) (v : Score) :=
  refresh s F (pool s W v)

def Exposed (s : ℝ) (F : Finset Edge) (ω : Sample) :=
  Distinct ω ∧ ∀ᵐ ζ ∂law s, ∀ A, Fair s (replace F ω ζ) A

theorem exposed (s : ℝ) (F : Finset Edge) : ∀ᵐ ω ∂law s, Exposed s F ω :=
  (Reversal.no_ties s).and (Measure.ae_ae_of_ae_prod
    ((measure_replace s F).quasiMeasurePreserving.ae (ae_all_iff.mpr fun A => fair s A)))

def Feasible (s : ℝ) (W : Group) (C : Set Site) (F V : Finset Edge) (n : ℕ)
    (a r : ℝ) (v : Score) (P K : ℝ≥0∞) (ω : Sample) :=
  Quota s F V n r a ω ∧
  ∃ H : Group, H ⊆ W ∧ (∀ A ∈ W, A ∉ H → Disjoint (incident A) F) ∧
    ∃ (d : ℕ) (y : Finset Site → ℝ) (b : Finset Site → ℕ) (c : ℝ≥0∞),
      (∀ A ∈ H, walls A ⊆ V ∧ Budget s A C F ω d (y A) (b A) ∧
        (effort s A C ω d:ℝ) ≤ b A ∧ y A ≤ a) ∧
      reserveFee s F n r * ((∏ A ∈ H, fullFee s A C ω d (b A))*size W^H.card*c) ≤ K ∧
      ∀ ζ, let ξ := replace F ω ζ
        timed s F V a ω ξ → ∀ η,
        let χ := replace (H.biUnion core) ξ η
        (∀ A ∈ W, book s χ A C = book s ω A C) → P ≤ c * v χ

theorem integrate_lower {P K B : ℝ≥0∞} {S : Set Sample}
    (l : MeasurableSet S) (w : 1 ≤ B * law s S)
    (m : Measurable v) (j : ∀ᵐ ω ∂law s, ω ∈ S → P ≤ K * v ω) :
    P ≤ B * K * ∫⁻ ω, v ω ∂law s := by
  refine (le_mul_of_one_le_left' w).trans ?_
  rw [mul_assoc B,mul_assoc B,mul_comm _ P,← setLIntegral_const,
    ← lintegral_indicator l,← lintegral_const_mul _ m]
  exact mul_le_mul_of_nonneg_left (lintegral_mono_ae (by
    filter_upwards [j] with ω g
    by_cases r : ω ∈ S
    · rw [indicator_of_mem r];exact g r
    rw [indicator_of_notMem r];exact bot_le)) bot_le

theorem Feasible.spend {P K : ℝ≥0∞} (hs : 0 < s) (u : Separate W)
    (e : Exposed s F ω) (m : Measurable v) (k : Feasible s W C F V n a r v P K ω) :
    P ≤ K * admixture s F W v ω := by
  obtain ⟨z,H,t,l,d,y,b,c,f,p,w⟩ := k
  obtain ⟨S,g,i,q⟩ := z.room hs
  unfold admixture refresh
  refine le_trans ?_ (mul_le_mul_of_nonneg_right p bot_le)
  refine integrate_lower g i (show Measurable (fun ζ => pool s W v (replace F ω ζ))
    from given_meas (pool_meas m _ W) F ω) ?_
  filter_upwards [e.2] with ζ j
  intro x
  refine rebuild u t ?_ ?_ v (w ζ (q ζ x)) m
  · intro A h v
    exact local_book s A C _ _ fun i e m => by
      simp [replace,Finset.disjoint_left.mp (l _ h v) m]
  intro A h
  obtain ⟨r,b,g,a⟩ := f _ h
  exact b.good hs r g (q _ x) z.pos a e.1 (j A)


theorem refresh_fixed (s : ℝ) (F : Finset Edge) (v : Score) (ω ζ : Sample) :
    refresh s F v (replace F ω ζ) = refresh s F v ω := by
  refine lintegral_congr fun ξ => congrArg v ?_
  funext i e
  by_cases h : e ∈ F <;> simp [replace,h]

theorem local_weight {B δ : ℝ≥0∞} {S : Set Sample}
    (m : Measurable p) (mv : Measurable v) (l : ∀ ω, law s {ζ | replace F ω ζ ∈ S} ≤ δ)
    (t : ∀ᵐ ω ∂law s, p ω ≠ 0 → ω ∈ S ∧ p ω ≤ B * refresh s F v ω) :
    (∫⁻ ω, p ω ∂law s) ≤ δ * B * ∫⁻ ω, refresh s F v ω ∂law s := by
  rw [← refresh_law m s F]
  have q := Measure.ae_ae_of_ae_prod ((measure_replace s F).quasiMeasurePreserving.ae t)
  have a : ∀ᵐ ω ∂law s, refresh s F p ω ≤ (δ*B)*refresh s F v ω := by
    filter_upwards [q] with ω g
    let T := {ζ | replace F ω ζ ∈ S}
    let E := toMeasurable (law s) T
    have h : law s E ≤ δ := (measure_toMeasurable (μ := law s) T).le.trans (l ω)
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h bot_le)
    rw [mul_comm,← setLIntegral_const,← lintegral_indicator (measurableSet_toMeasurable _ _)]
    refine lintegral_mono_ae ?_
    filter_upwards [g] with ζ u
    by_cases e : p (replace F ω ζ) = 0
    · rw [e];exact bot_le
    obtain ⟨z,b⟩ := u e
    rw [indicator_of_mem (subset_toMeasurable (law s) T z)]
    simpa only [uncurry_apply_pair,refresh_fixed] using b
  exact (lintegral_mono_ae a).trans (lintegral_const_mul _ (refresh_meas mv s F)).le

theorem coarse {K δ : ℝ≥0∞} {S : Set Sample} (hs : 0 < s)
    (u : Separate W) (m : Measurable v) (h : Measurable p)
    (l : ∀ ω, law s {ζ | replace F ω ζ ∈ S} ≤ δ)
    (g : ∀ᵐ ω ∂law s, p ω ≠ 0 → ω ∈ S ∧ Feasible s W C F V n a r v (p ω) K ω) :
    (∫⁻ ω, p ω ∂law s) ≤ δ*K * (ENNReal.ofReal (exp 1) * ∫⁻ ω, v ω ∂law s) := by
  have i : (∫⁻ ω, admixture s F W v ω ∂law s) ≤
      ENNReal.ofReal (exp 1) * (∫⁻ ω, v ω ∂law s) :=
    (refresh_law (pool_meas m s W) _ _).le.trans (pool_law m s W)
  refine le_trans (local_weight h (pool_meas m s W) l ?_) (mul_le_mul_of_nonneg_left i bot_le)
  filter_upwards [g,exposed s F] with ω y e
  exact fun t => ⟨(y t).1,(y t).2.spend hs u e m⟩

end Renewal
end Account
end Room
end Trace
end Toth
