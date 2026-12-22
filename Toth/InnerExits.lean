module

public import Toth.FlexibleChannels
public import Toth.Keyring

/-! Only exits which go straight back into the observation set can participate in the exterior inverse. -/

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


variable {M₀ : Nodes α (Garden.region g L.labels S B)} {via : α → Site}

open Ear

def innerExits (D : Finset Site) (C : Set Site) (E : Finset Point) :=
  (E.filter fun p => free D C (mirror p)).image fun p => toNext D C (mirror p)

theorem inner_member (v : Whole D A lab) (t : feed s ω D C lab a)
    (w : Target.affected A lab a) (o : Out (Target.affected A lab) (routes s ω D C lab a)) :
    routes s ω D C lab a ∈ innerExits D C (gates s ω A C) := by
  obtain ⟨x,e,h⟩ := o
  obtain ⟨b,r⟩ := Target.signal v t w e (by rintro _ y;exact (Sum.inl.inj y) ▸ h)
  have m : free D C (Target.side (.inl x)) := by
    unfold toNext at r
    split at r
    · assumption
    contradiction
  rw [e]
  exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨b,by rwa [mirror_mirror]⟩,
    by rwa [mirror_mirror]⟩

theorem innerExits_size (s : ℝ) (ω : Sample) (A D : Finset Site) (C : Set Site) (sub : A ⊆ D) :
    (innerExits D C (gates s ω A C)).card ≤ ticksOn s (walls A ∩ core D) ω := by
  let F := walls A ∩ core D
  let E := (Finset.range (pieces s)).biUnion fun i =>
    (ticks F (ω i)).image fun t => entry A (i,t)
  have u : ((gates s ω A C).filter fun x => free D C (mirror x)) ⊆ E := by
    intro x m
    obtain ⟨a,b⟩ := Finset.mem_filter.mp m
    rcases mem_gates.mp a with ⟨l,o,d⟩|⟨i,t,g,y,h,rfl⟩
    · rw [eq_base d,mirror_base] at b
      exact (b.2 ⟨rfl,rfl⟩ o).elim
    rw [wall_mirror] at b
    have z : Dial.src A t.1 ∈ D := b.1
    have c : dst A t.1 ∈ D := sub h.2
    have v : t.1 ∈ core D := by
      rw [core_iff]
      unfold Dial.src at z
      unfold dst at c
      by_cases p : t.1.1 ∈ A <;> simp [p] at z c <;> exact ⟨by assumption,by assumption⟩
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr g,Finset.mem_image.mpr
      ⟨t,mem_ticks.mpr ⟨Finset.mem_inter.mpr ⟨walls_iff.mpr h,v⟩,y⟩,rfl⟩⟩
  rw [ticksOn,sumRings,Finset.sum_product]
  exact Finset.card_image_le.trans ((Finset.card_le_card u).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ =>
      Finset.card_image_le.trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ =>
        Finset.card_image_le.trans (Finset.card_range _).le)))))

theorem internal_rim (a : e ∈ walls (precinct L σ U) ∩ core D) :
    ∃ p ∈ borderSites L.labels U, e ∈ selected L σ p := by
  obtain ⟨z,d⟩ := Finset.mem_inter.mp a
  obtain ⟨i,v⟩ := core_iff.mp d
  have h := walls_iff.mp z
  have b : dst (precinct L σ U) e ∈ D := precinct_sub h.2
  have w : Dial.src (precinct L σ U) e ∈ D := by unfold Dial.src;split <;> assumption
  have x : owner L σ (dst (precinct L σ U) e) ∈ U := (precinct_mem.mp h.2).2
  have y : owner L σ (Dial.src (precinct L σ U) e) ∉ U :=
    fun g => h.1 (precinct_mem.mpr ⟨w,g⟩)
  have j : owner L σ e.1 ≠ owner L σ (tip e) := by
    intro u
    by_cases t : e.1 ∈ precinct L σ U <;> simp [Dial.src,dst,t,u] at x y <;> contradiction
  obtain ⟨p,k,f⟩ := internal_wall d j
  have c (u : Site) (m : u ∈ D) (n : Trace.adjacent u e) : rad (owner L σ u) p ≤ 4 := by
    refine (connected_labels (σ := σ) (wins L σ m).label k ?_).trans (by decide)
    exact Finset.not_disjoint_iff.mpr ⟨_,incident_mem.mpr ⟨u,area_mem.mpr ⟨m,rfl⟩,n⟩,
      (Finset.mem_filter.mp (selected_wall k f)).1⟩
  refine ⟨p,on_line.mpr ⟨⟨_,x,k,c _ b ?_⟩,
    ⟨_,Finset.mem_sdiff.mpr ⟨(wins L σ w).label,y⟩,k,c _ w ?_⟩⟩,f⟩
  · unfold dst Trace.adjacent; split <;> simp
  unfold Dial.src Trace.adjacent; split <;> simp

theorem rim_load (s : ℝ) (L : Lattice k D) (σ : Site → Fin (k+1)) (U : Finset Site)
    (ω : Sample) (g : Gauge) :
    ticksOn s (walls (precinct L σ U) ∩ core D) ω ≤
      mass (information L σ g s ω).count (borderSites L.labels U) := by
  refine le_trans (Finset.sum_le_sum_of_subset (f := fun i : Key => (ω i.1 i.2).1) ?_)
    (add_cover (borderSites L.labels U) (fun p => keysOn s (selected L σ p)) ω)
  intro z t
  obtain ⟨i,d⟩ := Finset.mem_product.mp t
  obtain ⟨p,l,m⟩ := internal_rim d
  exact Finset.mem_biUnion.mpr ⟨_,l,Finset.mem_product.mpr ⟨i,m⟩⟩

def exitLimit (g : Gauge) (n : ℕ) := 2*n/g.l

theorem exits_le (r : Garden.Regular g) (d : repair g L.labels (information L σ g s ω) z S B)
    (a : energy L σ s g S ω ≤ n) (C : Set Site) :
    (innerExits D C (gates s ω (precinct L σ (Garden.region g L.labels S B)) C)).card ≤
      exitLimit g n := by
  refine (innerExits_size _ _ _ _ _ precinct_sub).trans ((rim_load s L σ _ ω g).trans ?_)
  rw [exitLimit,Nat.le_div_iff_mul_le r.step,mul_comm]
  refine le_trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_)) ((d.budget r).trans (Nat.mul_le_mul_left _ a))
  intro p t
  obtain ⟨y,m,l,b⟩ := (on_line.mp t).1
  have c := (d.weak r l (not_center t) m (by rw [rad,separation_comm]; exact b.trans (by decide))).1
  rw [rateAt,min_eq_left (c.le.trans r.height₀)]
  exact Nat.le_add_right _ _

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
