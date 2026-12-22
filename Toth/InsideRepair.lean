module

public import Toth.InsideBand

/-! Interior repairs at a prescribed energy use no outside clocks. Price them directly from the finite channel requests. -/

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
namespace Layout

open Budgeting Billing

variable {k i j l m r : ℕ} {s : ℝ} {u v w a b : ℤ} {D A B : Finset Site}
  {x y z p q : Site} {C : Set Site} {ω ξ : Sample}

variable {L : Lattice k D} {σ τ : Site → Fin (k+1)}

open Real
variable {e : Edge} {a₀ a₁ : Fin (k+1)}

variable {h : ℕ} {t : ℝ} {F J : Finset Edge}
open Pace

variable {W H Y G Z : Group} {X : Set Sample} {d : ℕ} {a' : ℝ} {I : Type*} {f : Site → I}


variable {g : Garden.Gauge} {U V I₀ B₀ : Finset Site} {R N : ℕ}

open Garden


open KeyEdit Planar
variable {A₀ : Set Site} {n : ℕ}


open Ear
variable {a₂ M : ℕ} {x₀ y₀ : Point} {P Q : Route} {S : Finset Site}
  {E F₀ Z₁ : Set Sample} {α : Type} [Fintype α]

theorem Interior.safe (t : Interior L σ g s A₀) (u : ∀ p ∈ U, p ∈ L.labels ∧ p ∈ A₀)
    (N : ℕ) (ω : Sample) : SafeArea L σ g s N (core D) U ω := by
  intro p h
  obtain ⟨b,d⟩ := t p (u p h).1 (u p h).2
  refine ⟨fun _ a => ?_,b⟩
  rw [d] at a
  contradiction

theorem wants_meas :
    MeasurableSet {ω | Wants α L σ g s C U F₀ ω} := by
  apply Knowable.meas (L := L) (σ := σ) (g := g) (s := s) (C := C)
  rintro ω ⟨x,y,via,b,c,f⟩ ξ e v
  have a := reported_gates v U
  exact ⟨x,y,via,⟨fun i => a.ge (b.key i),fun i => a.ge (b.endKey i),b.inj,b.ends⟩,c,
    fun η h => f η (h.transfer e v)⟩

def insideOrder (α : Type) [Fintype α] (L : Lattice k D) (σ : Site → Fin (k+1))
    (g : Gauge) (s : ℝ) (C A₀ : Set Site) (x₀ y₀ : Point) (F₀ : Set Sample)
    (n : ℕ) (c : Shape) :=
  let U := repairBody L g c.1 c.2
  let b := visible (owner L σ) (screen A₀)
  {ω | FixedPlan L σ g s c.1 c.2 n ω ∧ (∀ p ∈ U, p ∈ A₀) ∧
    Wants α L σ g s C U {η | Closing L σ g s C (core D) U (exitLimit g n) b x₀ y₀ F₀ η} ω}

theorem insideOrder_meas (c : Shape) : MeasurableSet (insideOrder α L σ g s C A₀ x₀ y₀ F₀ n c) :=
  plan_meas.inter ((MeasurableSet.const _).inter wants_meas)

theorem insideOrder_fee (v : Family s g a₂ k N M) (c₀ : FewCuts C (Scores L σ id))
    (l : Fintype.card α*2 ≤ M) (h : Interior L σ g s A₀) (y : MeasurableSet F₀)
    (e : MeasurableSet Z₁) (z : Locked (core D) Z₁) (n : ℕ) (c : Shape) :
    let μ := weighted s (selection L σ s g)
    μ (Z₁ ∩ insideOrder α L σ g s C A₀ x₀ y₀ F₀ n c) ≤
      fileFee s g k N M n * μ (Z₁ ∩ receiving L σ g s C (screen A₀) (fun _ => F₀) n c (x₀,y₀)) := by
  intro μ
  let t := v.ready
  let O := insideOrder α L σ g s C A₀ x₀ y₀ F₀ n c
  by_cases p : O.Nonempty
  · obtain ⟨ω,f,_,_⟩ := p
    have a : 1 ≤ trimFee s g k N n := one_le_pow₀ (one_le_pow₀ (le_add_of_nonneg_right bot_le))
    rw [fileFee,mul_assoc]
    refine le_trans ?_ (le_mul_of_one_le_left' a)
    rw [mul_assoc]
    have b₀ : MeasurableSet {η | Closing L σ g s C (core D) (repairBody L g c.1 c.2)
        (exitLimit g n) (visible (owner L σ) (screen A₀)) x₀ y₀ F₀ η} := closing_meas
    refine (flexible_channels (S := c.1) (B := c.2) α t.base t.tuning c₀ (insideOrder_meas c) b₀
      e z t.upper t.routes t.low l ?_).trans (mul_le_mul_of_nonneg_left ?_ bot_le)
    · rintro ξ ⟨d,i,u⟩
      have b := h.safe (U := repairBody L g c.1 c.2) (fun _ q => ⟨region_le q,i _ q⟩) N ξ
      exact ⟨⟨d.1,d.2,b.cap region_le⟩,b,u⟩
    refine (closing_price t.base v.regular c₀ b₀ y e z (fun _ j => j)).trans
      (mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le)
    exact fun _ b => ⟨b.1,b.2.1,f.located v.regular b.2.2⟩
  rw [show insideOrder α L σ g s C A₀ x₀ y₀ F₀ n c = ∅ from not_nonempty_iff_eq_empty.mp p,
    inter_empty,measure_empty]
  exact bot_le

def allOrders (α : Type) [Fintype α] (L : Lattice k D) (σ : Site → Fin (k+1))
    (g : Gauge) (s : ℝ) (C A₀ : Set Site) (x₀ y₀ : Point) (F₀ : Set Sample) (n : ℕ) :=
  ⋃ c : Shape, insideOrder α L σ g s C A₀ x₀ y₀ F₀ n c

theorem inside_level (v : Family s g a₂ k N M) (c₀ : FewCuts C (Scores L σ id))
    (l : Fintype.card α*2 ≤ M) (h : Interior L σ g s A₀) (y : MeasurableSet F₀)
    (e : MeasurableSet Z₁) (z : Locked (core D) Z₁) (u : g.b ≤ n) (x₀ y₀ : Point) :
    let μ := weighted s (selection L σ s g)
    μ (Z₁ ∩ allOrders α L σ g s C A₀ x₀ y₀ F₀ n) ≤
      expFee (-2*(n:ℝ)) * μ (Z₁ ∩ F₀) := by
  intro μ
  let pay := fun c => receiving L σ g s C (screen A₀) (fun _ => F₀) n c (x₀,y₀)
  have a : ∑' c : Shape, μ (Z₁ ∩ pay c) ≤ expFee (shapeCost g n) * μ (Z₁ ∩ F₀) := by
    rw [← shape_power]
    exact Many.cap μ (fun _ => e.inter (receiving_meas (fun _ => y) _))
      (fun _ _ a => ⟨a.1,a.2.1⟩) (fun _ =>
        ⟨_,candidates_size _ _ _ _,fun _ h => h.2.2⟩)
  rw [allOrders,inter_iUnion]
  refine (measure_iUnion_le _).trans ((tsum_le_tsum fun c =>
    insideOrder_fee (x₀ := x₀) (y₀ := y₀) v c₀ l h y e z n c).trans ?_)
  rw [ENNReal.tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left a bot_le).trans (by
    rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (v.drops n u) bot_le)

theorem Marked.parents_inside {H₀ : Finset Site} (i : Starts s ω D C (owner L σ) x₀ P)
    (u : Marked (owner L σ) A (screen A₀) H₀ P Q V) :
    ∀ p ∈ V, p ∈ L.labels ∧ p ∈ A₀ := by
  obtain ⟨⟨l,x,t,_,_,J,o,_,w,_,_,rfl⟩,_⟩ := u
  intro p b
  rw [parents,List.mem_toFinset] at b
  obtain ⟨j,y,rfl⟩ := List.mem_map.mp b
  have t₀ : j.start ∈ P.letters := by
    rw [o]
    exact List.mem_append_left _ (w.loc ⟨_,y,.inl rfl⟩)
  refine ⟨(wins L σ (i.read _ t₀).mem).label,?_⟩
  have k := (w.jobs y).1.1
  unfold outsideView Target.mask at k
  split at k
  · contradiction
  exact (of_decide_eq_true k).1

theorem enter_order (v : Family s g a₂ k N M) (c₀ : FewCuts C (Scores L σ id))
    (h : Interior L σ g s A₀) (i : Starts s ω D C (owner L σ) x₀ P)
    (j : Starts s ω D C (owner L σ) y₀ Q) (f : x₀ ≠ y₀)
    (b : FixedPlan L σ g s S B n ω)
    (t : ∀ p ∈ repairBody L g S B, p ∈ A₀)
    (u : Marked (owner L σ) (precinct L σ (repairBody L g S B)) (screen A₀)
      (hidden L σ g s ω) P Q V) {sw : Bool}
    (w : Supplies α L σ g s C (repairBody L g S B) P Q sw F₀ ω) :
    ω ∈ allOrders α L σ g s C A₀ x₀ y₀ F₀ n := by
  obtain ⟨_,d⟩ := b.1
  exact mem_iUnion.mpr ⟨(S,B),b,t,u.1.request v.ready.base v.ready.tuning c₀ i j f
    region_le (screen_admits A₀ _) (lit_screen (fun _ a => t _ a) _) u.2.2
    (h.safe (u.parents_inside i) N ω) (exits_le v.regular d b.2.le C) w⟩

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
