module

public import Toth.WallState

/-! Combine the two stages of a fixed repair: conditional Poisson redraw and weighted transpositions inside the open rooms. -/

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


variable {R T R' T' F₀ : Log} {a b c a₃ b₃ : Point}
  {n : ℕ} {t₀ : List Site} {l₀ : List (Point × Point)}
  {K : ℝ≥0∞} {ρ : Log → ℝ≥0∞} {mask : Finset Point → Point → Bool}
  {lab : Site → Site}

variable {u₁ : PanelRead L σ s} {X₁ Y₁ Z₁ : Set Sample}


variable {P : ℕ} {E : Finset Edge} {ζ η : Sample}

variable {α : Type} [Fintype α] {x₀ y₀ : α → Point} {S : Finset Site} {N₀ : Nodes α U}


theorem whole_precinct : Whole D (precinct L σ U) (owner L σ) := by
  refine ⟨precinct_sub,?_⟩
  intro p h x v
  obtain ⟨d,j⟩ := in_zone.mp v
  exact precinct_mem.mpr ⟨d,j.symm ▸ (precinct_mem.mp h).2⟩

def SafeArea (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (N : ℕ) (J : Finset Edge) (U : Finset Site) (ω : Sample) :=
  ∀ p ∈ U, LocalCap L σ g s N ω p ∧ footprint (vicinityOf L σ id g p) ⊆ J

theorem SafeArea.cap (a : SafeArea L σ g s N J U ω) (t : U ⊆ L.labels) :
    cappedAt s L σ U N ω :=
  fun _ v => local_quiet (a _ v).1 (t v) (by simp [rad])

theorem SafeArea.inside (a : SafeArea L σ g s N J U ω) (t : U ⊆ L.labels) :
    incident (precinct L σ U) ⊆ J := by
  intro e u
  obtain ⟨x,l,h⟩ := incident_mem.mp u
  obtain ⟨i,b⟩ := precinct_mem.mp l
  have v := (label_used (σ := σ) injective_id).mpr ⟨_,t b,rfl⟩
  have y : room L σ (owner L σ x) ∈ vicinityOf L σ id g (owner L σ x) := neighbour.mpr ⟨v,by simp [spacing]⟩
  exact (a _ b).2 (Finset.mem_biUnion.mpr ⟨_,y,
    incident_mem.mpr ⟨_,area_mem.mpr ⟨i,rfl⟩,h⟩⟩)

theorem Revealed.opened (a : Revealed L σ g s U E P ω ξ)
    (v : SafeArea L σ g s N J U ω) (t : U ⊆ L.labels) :
    Operational L σ g s N J U ξ := by
  intro p l
  exact ⟨t l,by simp [a.visible,l],OuterEq.local a.outer (v _ l).1,(v _ l).2⟩

structure Rejoined (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (U : Finset Site) (x₀ y₀ : α → Point) (via : α → Site)
    (ω η : Sample) : Prop where
  visible : hidden L σ g s η = hidden L σ g s ω \ U
  outer : OuterEq D s ω η
  border : gates s η (precinct L σ U) C = gates s ω (precinct L σ U) C
  exterior : Untouched (owner L σ) U (recordsAt L σ s C ω) (recordsAt L σ s C η)
  done : Delivers L σ U C x₀ y₀ via (recordsAt L σ s C η)

def Demand (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge)
    (s : ℝ) (C : Set Site) (Y : Set Sample) (f : Nodes α U) (ω : Sample) :=
  ∃ x y : α → Point, Cue.Requests s ω (precinct L σ U) C x y ∧
    Endpoints (owner L σ) f x y ∧
    ∀ η, Rejoined L σ g s C U x y (junctions f) ω η → η ∈ Y

theorem Revealed.ready (a : Revealed L σ g s U (roads L σ N₀) P ω ξ)
    (v : SafeArea L σ g s N J U ω) (t : U ⊆ L.labels) (w : LinkedArea U n)
    (q : Fintype.card α*2 ≤ P) (d : Demand L σ g s C Y₁ N₀ ω) :
    OrderReady L σ g s C N J U (schedule N₀) Y₁ ξ := by
  obtain ⟨x,y,b,k,f⟩ := d
  have r := count_gates a.border C
  have t₀ : Cue.Requests s ξ (precinct L σ U) C x y :=
    ⟨fun i => r.ge (b.key i),fun i => r.ge (b.endKey i),b.inj,b.ends⟩
  obtain ⟨l,m,z,h⟩ := compile_paths w t t₀ k (fun _ i => q.trans (a.reserve _ i))
  refine ⟨a.opened v t,_,m,⟨_,z⟩,?_⟩
  intro η e u p g
  refine f η ⟨(same_hidden injective_id e).trans a.visible,
    OuterEq.compose a.outer (reported_outer e),?_,(a.unchanged C).go p,h _ ⟨η,rfl⟩ g⟩
  have j := congrArg (edgeKeys (precinct L σ U)) u
  unfold recordsAt at j
  rw [whole_keys whole_precinct,whole_keys whole_precinct] at j
  exact j.trans r

variable {M₀ : Nodes α (Garden.region g L.labels S B)}

def joiningFee (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge)
    (s : ℝ) (S B : Finset Site) (N P n : ℕ) (f : Nodes α (Garden.region g L.labels S B)) :=
  expFee (regionFee s g k N P S.card (roads L σ f).card n) *
    commandFee g.m k (schedule f).length

theorem join_channels (q : Normal s k k g.h g.m) (r : FitsGauge g s k N)
    (c₀ : FewCuts C (Scores L σ id)) (a : MeasurableSet X₁) (y : MeasurableSet Y₁)
    (z : MeasurableSet Z₁) (b : Locked J Z₁)
    (u : N ≤ g.m) (l : P ≤ N) (h : 4*(28*k+1)*P ≤ g.b) (p : Fintype.card α*2 ≤ P)
    (w : ∀ ω ∈ X₁, RepairAt L σ g s S B n N ω ∧
      SafeArea L σ g s N J (Garden.region g L.labels S B) ω ∧ Demand L σ g s C Y₁ M₀ ω) :
    weighted s (selection L σ s g) (Z₁ ∩ X₁) ≤ joiningFee L σ g s S B N P n M₀ *
      weighted s (selection L σ s g) (Z₁ ∩ Y₁) := by
  by_cases t : X₁.Nonempty
  · obtain ⟨ω,e⟩ := t
    obtain ⟨_,v⟩ := (w _ e).1.plan
    have i := linked_region L (Complete.toCandidate v).connected r.toRegular
    let U := Garden.region g L.labels S B
    let A := {ξ | OrderReady L σ g s C N J U (schedule M₀) Y₁ ξ}
    have m : MeasurableSet A := order_meas
    rw [joiningFee,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (command_cost q r c₀ m y z b (U := U) (t₀ := schedule M₀) (fun _ e => e)) bot_le)
    refine region_price q r.toRegular u l h (i.internal region_le M₀)
      (z.inter a) (z.inter m) (fun _ e => (w _ e.2).1) ?_
    rintro ω ⟨m,t⟩ ξ d
    obtain ⟨_,o,g⟩ := w _ t
    exact ⟨b _ m _ (fun _ e a => d.fixed _ _ (fun x => a (o.inside region_le x))),
      d.ready o region_le i p g⟩
  rw [Set.not_nonempty_iff_eq_empty.mp t,inter_empty,measure_empty]
  exact bot_le

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
