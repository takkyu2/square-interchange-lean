module

public import Toth.Circumference

/-! From selected seams to the loads on a room and its neighbouring walls. -/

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

def information (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge)
    (s : ℝ) (ω : Sample) : Signal :=
  ⟨fun p => ticksOn s (selected L σ p) ω,
    fun p => ¬Separated s (room L σ p) ω (extreme g.m)⟩

def keysOn (s : ℝ) (F : Finset Edge) : Finset Key := Finset.range (pieces s) ×ˢ F

def outside (s : ℝ) (D A : Finset Site) := keysOn s (walls A ∩ walls D)

def Quiet (s : ℝ) (D A : Finset Site) (N : ℕ) (ω : Sample) :=
  KeyEdit.short (outside s D A) N ω

theorem sum_union (U V : Finset Key) (ω : Sample) :
    sumRings (U ∪ V) ω ≤ sumRings U ω + sumRings V ω := by
  unfold sumRings
  exact (Nat.le_add_right _ _).trans (Finset.sum_union_inter ..).le

theorem add_cover {α : Type*} (F : Finset α) (v : α → Finset Key) (ω : Sample) :
    sumRings (F.biUnion v) ω ≤ ∑ x ∈ F, sumRings (v x) ω := by
  induction F using Finset.induction_on with
  | empty => simp [sumRings]
  | @insert x F t ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert t]
    exact (sum_union ..).trans (Nat.add_le_add_left ih _)

theorem external_card (s : ℝ) (D A : Finset Site) :
    (outside s D A).card ≤ pieces s * (walls A).card := by
  unfold outside keysOn
  rw [Finset.card_product,Finset.card_range]
  exact Nat.mul_le_mul_left _ (Finset.card_le_card Finset.inter_subset_left)

theorem Quiet.load (a : Quiet s D A N ω) :
    sumRings (outside s D A) ω ≤ pieces s * (walls A).card * N := by
  refine le_trans (b := (outside s D A).card*N) ?_ (Nat.mul_le_mul_right _ (external_card ..))
  rw [← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun _ m => (a _ m).le

theorem on_seam (a : p ∈ L.labels) (t : e ∈ walls (room L σ p)) (u : e ∉ walls D) :
    ∃ q ∈ disk L.labels p 1, e ∈ selected L σ q := by
  have j := (Finset.mem_filter.mp t).1
  have h : e ∈ core D := by
    apply Or.resolve_left _ u
    rw [← Finset.mem_union,parts]
    obtain ⟨x,l,w⟩ := incident_mem.mp j
    exact incident_mem.mpr ⟨x,(area_mem.mp l).1,w⟩
  have v : owner L σ e.1 ≠ owner L σ (tip e) := by
    intro y
    have w := walls_iff.mp t
    have b := w.2
    apply w.1
    obtain ⟨i,z⟩ := core_iff.mp h
    by_cases l : owner L σ (tip e) = p <;>
      simp [Dial.src,dst,room,area_mem,i,z,y,l] at b ⊢
  obtain ⟨q,k,w⟩ := internal_wall h v
  exact ⟨q,disk_iff.mpr ⟨k,connected_labels a k fun d =>
    Finset.disjoint_left.mp d j (Finset.mem_filter.mp (selected_wall k w)).1⟩,w⟩

theorem sources (a : p ∈ L.labels) (s : ℝ) (σ : Site → Fin (k+1)) :
    keysOn s (walls (room L σ p)) ⊆ outside s D (room L σ p) ∪
      (disk L.labels p 1).biUnion fun q => keysOn s (selected L σ q) := by
  rintro ⟨i,e⟩ b
  obtain ⟨j,r⟩ := Finset.mem_product.mp b
  by_cases u : e ∈ walls D
  · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨j,Finset.mem_inter.mpr ⟨r,u⟩⟩)
  obtain ⟨q,t,v⟩ := on_seam a r u
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨_,t,Finset.mem_product.mpr ⟨j,v⟩⟩)

def exteriorLoad (s : ℝ) (k N : ℕ) := pieces s * (4*(28*k+1)) * N

theorem small_load (a : p ∈ L.labels) (u : Quiet s D (room L σ p) N ω)
    (w : ∀ q ∈ disk L.labels p 1, (information L σ g s ω).count q ≤ R) :
    loadAt s ω (room L σ p) ≤ exteriorLoad s k N + 9*R := by
  refine le_trans (Finset.sum_le_sum_of_subset (f := fun i => (ω i.1 i.2).1)
    (sources a s σ)) ((sum_union ..).trans (Nat.add_le_add ?_ ?_))
  · exact u.load.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (wall_size ..)))
  refine (add_cover ..).trans (le_trans (b := (disk L.labels p 1).card * R) ?_
    (Nat.mul_le_mul_right _ (disk_size ..)))
  rw [← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum w

structure FitsGauge (g : Gauge) (s : ℝ) (k N : ℕ) : Prop extends Garden.Regular g where
  small : exteriorLoad s k N + 9*g.h ≤ k^2
  size : k^2 ≤ g.m
  many : exteriorLoad s k N + 9*g.m^59 ≤ g.m^60
  limit : exteriorLoad s k N + 9*g.m^2900 ≤ g.m^3000

def hidden (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ) (ω : Sample) :=
  Garden.blind g L.labels (information L σ g s ω)

theorem basic (a : p ∈ L.labels) (v : p ∉ hidden L σ g s ω)
    (u : Quiet s D (room L σ p) N ω) (z : FitsGauge g s k N) :
    loadAt s ω (room L σ p) ≤ k^2 := by
  refine le_trans (small_load (g := g) a u ?_) z.small
  intro q j
  by_contra! y
  obtain ⟨y',j⟩ := disk_iff.mp j
  exact v (Finset.mem_union_left _ (grow_iff.mpr ⟨q,Finset.mem_filter.mpr
    ⟨y',.inl (z.height.trans y.le)⟩,a,by rw [rad,separation_comm];exact j.trans (by decide)⟩))

theorem identified (e : Injective f) (z : scan s (Scores L σ f) (extreme g.m) ω =
    scan s (Scores L σ f) (extreme g.m) ξ) (a : p ∈ L.labels) :
    (information L σ g s ω).count p = (information L σ g s ξ).count p ∧
    ((information L σ g s ω).bad p ↔ (information L σ g s ξ).bad p) := by
  have w := (label_used (L := L) (σ := σ) e).mpr ⟨_,a,rfl⟩
  have h := scan_eq.mp z
  refine ⟨Finset.sum_congr rfl (fun _ j => ?_),not_congr (h.2 _ w)⟩
  exact h.1 _ (Finset.mem_range.mp (Finset.mem_product.mp j).1) _
    (walls_le w (selected_wall a (Finset.mem_product.mp j).2))


theorem hidden_eq {b c : Signal} (j : ∀ p ∈ V, b.count p = c.count p ∧ (b.bad p ↔ c.bad p)) :
    Garden.blind g V b = Garden.blind g V c := by
  have v : seeds g V b = seeds g V c := by
    refine Finset.filter_congr fun p a => ?_
    rw [(j p a).1,(j p a).2]
  have w : red g V b = red g V c := by
    refine Finset.filter_congr fun t _ => ?_
    rw [value_eq,value_eq]
    suffices e : mass (danger g b) (parcel V g.w t) = mass (danger g c) (parcel V g.w t) by rw [e]
    refine Finset.sum_congr rfl fun p a => ?_
    have u := j _ (Finset.mem_filter.mp a).1
    simp [danger,extra,u]
  rw [Garden.blind,Garden.blind,w,v]

theorem same_hidden (e : Injective f) (z : scan s (Scores L σ f) (extreme g.m) ω =
    scan s (Scores L σ f) (extreme g.m) ξ) : hidden L σ g s ω = hidden L σ g s ξ :=
  hidden_eq fun _ a => identified e z a

theorem known_hidden (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ) :
    Measurable (hidden L σ g s) := by
  let f := scan s (Scores L σ id) (extreme g.m)
  have e : hidden L σ g s = (hidden L σ g s ∘ invFun f) ∘ f := by
    funext ω
    exact same_hidden (f := id) injective_id (invFun_eq ⟨ω,rfl⟩).symm
  rw [e]
  exact (measurable_of_countable _).comp (scan_meas ..)

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
