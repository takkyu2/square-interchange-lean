module

public import Toth.Internal

/-! A directed entry and a positive number of elapsed periods specify at most one time-zero point. -/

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

namespace Sprint

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {U W C H : Set Site}
    {c : Site → I} {p q z u : Point} {x y a b : Site} {l m n j k i r h : ℕ}
    {P Q F G : Route} {d : Dir} {v : Choice}


theorem zero_track (h : Track s ω U p q n) (t : n = 0) :
    p = q ∨ Leg s ω p q ∧ ¬timeZero q := by
  induction h with
  | nil => exact .inl rfl
  | @snoc a b i h e _ ih =>
    have g : ¬timeZero b := by
      intro z
      rw [charge,ite_eq_left z] at t
      omega
    refine Or.inr ⟨?_,g⟩
    rcases ih (by omega) with rfl|⟨v,w⟩
    · exact .last e
    exact v.append w (.last e)

theorem one_leg (h : Track s ω U p (base x) 1) : Leg s ω p (base x) := by
  generalize m : base x = q at h
  generalize a : (1:ℕ) = j at h
  cases h with
  | nil => contradiction
  | snoc h e f =>
    subst q
    rw [charge_base] at a
    rcases zero_track h (by omega) with rfl|⟨t,b⟩
    · exact .last e
    exact t.append b (.last e)

theorem unique_base (h : Track s ω U p (base x) n)
    (g : Track s ω U p (base y) n) : x = y := by
  induction n generalizing p with
  | zero =>
    have t := (zero_track h rfl).resolve_right (fun u => u.2 ⟨rfl,rfl⟩)
    have r := (zero_track g rfl).resolve_right (fun u => u.2 ⟨rfl,rfl⟩)
    exact congrArg Prod.fst (t.symm.trans r)
  | succ n ih =>
    obtain ⟨x₀,h₀,h₁,_⟩ := h.visit (Nat.succ_pos n)
    obtain ⟨y₀,g₀,g₁,_⟩ := g.visit (Nat.succ_pos n)
    obtain rfl := (one_leg h₀).unique (one_leg g₀)
    exact ih h₁ g₁

def early (s : ℝ) (ω : Sample) (D : Finset Site) (p : Point) (l : ℕ) :=
  D.filter fun x => ∃ n ≤ l, Track s ω D p (base x) n

theorem early_size (s : ℝ) (ω : Sample) (D : Finset Site) (p : Point) (l : ℕ) :
    (early s ω D p l).card ≤ l+1 := by
  let T := early s ω D p l
  have m : ∀ x ∈ T, ∃ n ≤ l, Track s ω D p (base x) n :=
    fun x h => (Finset.mem_filter.mp h).2
  choose! f a b using m
  rw [← Finset.card_range (l+1)]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (a x hx))
  intro x hx y hy g
  exact unique_base (b x hx) (g.symm ▸ b y hy)

theorem early_meas (s : ℝ) (D : Finset Site) (p : Point) (l : ℕ) (x : Site) :
    MeasurableSet {ω | x ∈ early s ω D p l} := by
  simp only [early,Finset.mem_filter]
  exact (measurable_const.and (Measurable.exists fun n =>
    measurable_const.and (measurable_track ..))).setOf

def feet (s : ℝ) (ω : Sample) (D : Finset Site) (n l : ℕ) :=
  (accepted s (incident D) D ∅ (traveled D n (Iic l)) ω).image (entry D)

theorem feet_card (s : ℝ) (ω : Sample) (D : Finset Site) (n l : ℕ) :
    ((feet s ω D n l).card : ℝ) = farCount s D (incident D) n (Iic l) ω := by
  rw [feet,Finset.card_image_of_injective _ (entry_inj D)]
  rfl

theorem feet_mem : p ∈ feet s ω D n l ↔ Room.port s ω D ∅ p ∧ Far s ω D (Iic l) n p := by
  constructor
  · intro h
    obtain ⟨g,t,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨z,d⟩ := Finset.mem_filter.mp t
    obtain ⟨i,_,a⟩ := mem_pins.mp z
    exact ⟨.inr ⟨g.1,g.2,i,a,d.1,rfl⟩,(traveled_iff d.1 a).mp d⟩
  rintro ⟨m,e⟩
  rcases m with u|⟨i,t,k,h,d,rfl⟩
  · exact u.2.1.elim
  have a : t.1 ∈ incident D := incident_mem.mpr ⟨_,d.2,by unfold dst adjacent;split <;> simp⟩
  exact Finset.mem_image.mpr ⟨(i,t),Finset.mem_filter.mpr
    ⟨mem_pins.mpr ⟨k,a,h⟩,(traveled_iff (g := (i,t)) (ω := ω) d h).mpr e⟩,rfl⟩


theorem feet_meas (s : ℝ) (D : Finset Site) (n l : ℕ) (p : Point) :
    MeasurableSet {ω | p ∈ feet s ω D n l} := by
  simp only [feet,Finset.mem_image,accepted,Finset.mem_filter,Course.measurable_pin]
  refine measurableSet_setOfPred.mpr (Measurable.exists fun g =>
    ((measurable_const.and (measurable_const.and ?_)).and (measurable_accepts ..)).and measurable_const)
  exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const
    ((measurable_pi_apply g.2.1).comp (measurable_pi_apply g.1)).fst)

def registry (s : ℝ) (ω : Sample) (D : Finset Site) (n l j : ℕ) :=
  (feet s ω D n l).biUnion fun p => (early s ω D p j).image fun x => (p,x)

theorem registered : (p,x) ∈ registry s ω D n l j ↔ p ∈ feet s ω D n l ∧ x ∈ early s ω D p j := by
  simp [registry]

theorem registry_size (s : ℝ) (ω : Sample) (D : Finset Site) (n l j : ℕ) :
    (registry s ω D n l j).card ≤ (feet s ω D n l).card * (j+1) := by
  unfold registry
  refine Finset.card_biUnion_le.trans ?_
  simpa only [Finset.sum_const,smul_eq_mul] using
    (Finset.sum_le_sum (s := feet s ω D n l) (fun p _ =>
      (Finset.card_image_le (f := fun x => (p,x))).trans (early_size s ω D p j)))

abbrev Ticket := Point × Site × Site

def bill (s : ℝ) (D : Finset Site) (n l j : ℕ) (t : Ticket) :=
  {ω | (t.1,t.2.2) ∈ registry s ω D n l j ∧
    ∃ q, (q,t.2.1) ∈ registry s (Reversal.backward s ω) D n l j}

theorem bill_meas (s : ℝ) (D : Finset Site) (n l j : ℕ) (t : Ticket) :
    MeasurableSet (bill s D n l j t) := by
  have h (p : Point) (x : Site) : MeasurableSet {ω | (p,x) ∈ registry s ω D n l j} := by
    simp only [registered,ofPred_and]
    exact (feet_meas ..).inter (early_meas ..)
  exact (h _ _).inter (measurableSet_setOfPred.mpr (Measurable.exists fun q =>
    (measurableSet_setOfPred.mp (h q t.2.1)).comp (Reversal.measure_backward s).measurable))

theorem bill_count (s : ℝ) (ω : Sample) (D : Finset Site) (n l j : ℕ) :
    Many.choices (bill s D n l j) ω ≤ ENNReal.ofReal
      ((j+1:ℕ)^2 * (farCount s D (incident D) n (Iic l) ω *
        farCount s D (incident D) n (Iic l) (Reversal.backward s ω))) := by
  let ζ := Reversal.backward s ω
  let A := registry s ω D n l j
  let B := registry s ζ D n l j
  let T := (A ×ˢ B).image fun e => (e.1.1,e.2.2,e.1.2)
  have sub : ∀ t, ω ∈ bill s D n l j t → t ∈ T := by
    rintro ⟨p,x,y⟩ ⟨a,q,b⟩
    exact Finset.mem_image.mpr ⟨((p,y),(q,x)),Finset.mem_product.mpr ⟨a,b⟩,rfl⟩
  refine le_trans (Many.upper (n := T.card) ⟨T,le_rfl,sub⟩) ?_
  rw [← ENNReal.ofReal_natCast,← feet_card,← feet_card]
  apply ENNReal.ofReal_le_ofReal
  have w : T.card ≤ (j+1)^2 * ((feet s ω D n l).card * (feet s ζ D n l).card) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact (Nat.mul_le_mul (registry_size ..) (registry_size ..)).trans (le_of_eq (by ring))
  exact_mod_cast w



theorem bill_total (s : ℝ) (sub : D ⊆ square (h*n)) (hn : 0 < n) (l j : ℕ) :
    ∑' t, law s (bill s D n l j t) ≤
      ENNReal.ofReal ((j+1:ℕ)^2 * ((Grid.factor h * (n * fastFlux s n l)) *
        (Grid.factor h * (n * fastFlux s n l) + 16))) := by
  let X := farCount s D (incident D) n (Iic l)
  let Y := X ∘ Reversal.backward s
  have a : Concentrated (law s) X := far_concentrated ..
  have b : Concentrated (law s) Y := (reparam a (Reversal.measure_backward s)).1
  have t : Integrable (fun ω => X ω * Y ω) (law s) := a.lp.integrable_mul b.lp
  have k : ∀ᵐ ω ∂law s, 0 ≤ ((j+1:ℕ):ℝ)^2 * (X ω * Y ω) :=
    ae_of_all _ fun ω => mul_nonneg (sq_nonneg _) (mul_nonneg (a.nonneg ω) (b.nonneg ω))
  rw [Many.sum_eq _ (fun _ => bill_meas ..)]
  refine (lintegral_mono (fun ω => bill_count s ω D n l j)).trans ?_
  change (∫⁻ ω, ENNReal.ofReal (((j+1:ℕ):ℝ)^2 * (X ω * Y ω)) ∂law s) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal (t.const_mul _) k,integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (far_product s (incident D) (incident D) (show (D:Set Site) ⊆ (square (h*n):Set Site) from sub)
      hn l) (sq_nonneg _))


end Sprint
end Tube
end Account
end Room
end Trace
end Toth
