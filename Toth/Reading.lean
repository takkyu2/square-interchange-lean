module

public import Toth.Influence

/-! Freeze the wall counts and the extreme-gap decisions without conditioning on the times. -/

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


abbrev Reading (s : ℝ) (W : Group) :=
  (↥(Finset.range (pieces s) ×ˢ barriers W) → ℕ) × (↥W → Bool)

def scan (s : ℝ) (W : Group) (a : ℝ) (ω : Sample) : Reading s W :=
  (fun i => (ω i.val.1 i.val.2).1,fun A => decide (Separated s A.val ω a))

theorem scan_meas (s : ℝ) (W : Group) (a : ℝ) : Measurable (scan s W a) := by
  unfold scan
  refine Measurable.prodMk (Measurable.of_eval fun i =>
    ((measurable_pi_apply i.val.2).comp (measurable_pi_apply i.val.1)).fst)
    (Measurable.of_eval fun A => ?_)
  exact (measurable_of_countable fun x : Prop => decide x).comp (separated_meas ..)

theorem scan_eq : scan s W a' ω = scan s W a' ξ ↔
    (∀ i < pieces s, ∀ e ∈ barriers W, (ω i e).1 = (ξ i e).1) ∧
    ∀ A ∈ W, Separated s A ω a' ↔ Separated s A ξ a' := by
  simp only [scan,Prod.mk.injEq,funext_iff,decide_eq_decide]
  refine ⟨fun ⟨i,j⟩ => ⟨fun l p e u => i ⟨(l,e),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr p,u⟩⟩,fun A a => j ⟨A,a⟩⟩,?_⟩
  rintro ⟨i,j⟩
  exact ⟨fun x => i _ (Finset.mem_range.mp (Finset.mem_product.mp x.property).1) _
    (Finset.mem_product.mp x.property).2,fun x => j _ x.property⟩

theorem scan_preserved (b : Separate W) (l : H ⊆ W)
    (g : Preserves s W Z H C a' ω ξ) : scan s W a' ω = scan s W a' ξ := by
  apply scan_eq.mpr
  refine ⟨?_,g.flags⟩
  intro i t e m
  obtain ⟨A,u,k⟩ := Finset.mem_biUnion.mp m
  exact g.count i t e (Finset.disjoint_left.mp (core_avoid b u l) k)

theorem scan_insert (b : Separate W) (l : A ∈ W) {x y : Point}
    (g : Insertion s A C x y d ω ξ) : scan s W a' ω = scan s W a' ξ := by
  have e (B) (u : B ∈ W) (i) (e) (t : e ∈ walls B) : ω i e = ξ i e := by
    have p := core_avoid b u (Finset.singleton_subset_iff.mpr l)
    rw [Finset.singleton_biUnion] at p
    exact g.outside i e (Finset.disjoint_left.mp p t)
  refine scan_eq.mpr ⟨?_,fun B u => ⟨fun o i j => gapped_fixed (o i j) (e B u i),
    fun o i j => gapped_fixed (o i j) (fun _ y => (e B u i _ y).symm)⟩⟩
  intro i _ w m
  obtain ⟨B,u,k⟩ := Finset.mem_biUnion.mp m
  exact congrArg Prod.fst (e B u i w k)

theorem ticks_scan (a : scan s W a' ω = scan s W a' ξ) (k : A ∈ W) :
    ticksOn s (walls A) ω = ticksOn s (walls A) ξ :=
  Finset.sum_congr rfl fun _ b => (scan_eq.mp a).1 _
    (Finset.mem_range.mp (Finset.mem_product.mp b).1) _ (walls_le k (Finset.mem_product.mp b).2)

def slice (s : ℝ) (W : Group) (y : ℝ) (u : Reading s W) (p : Score) : Score :=
  restricted p {ω | scan s W y ω = u}

theorem slice_meas (s : ℝ) (W : Group) (y : ℝ) (u : Reading s W) :
    MeasurableSet {ω | scan s W y ω = u} := (scan_meas ..) (measurableSet_singleton _)

theorem sliced {u : Reading s W} {p : Score} (g : slice s W a' u p ω ≠ 0) :
    scan s W a' ω = u := Set.mem_of_indicator_ne_zero g

theorem slice_same {u : Reading s W} (e : scan s W a' ω = u) (p : Score) :
    slice s W a' u p ω = p ω := Set.indicator_of_mem e _

theorem slice_supported (s : ℝ) (W : Group) (y : ℝ) (u : Reading s W) (p : Score) :
    ∀ᵐ ω ∂weighted s (slice s W y u p), scan s W y ω = u := by
  rw [ae_iff,weighted]
  have w : MeasurableSet {ω | ¬scan s W y ω = u} := (slice_meas s W y u).compl
  rw [withDensity_apply _ w]
  apply setLIntegral_eq_zero (slice_meas s W y u).compl
  exact fun _ e => Set.indicator_of_notMem e _

theorem slice_sum (s : ℝ) (W : Group) (y : ℝ) (p : Score) :
    Measure.sum (fun u => weighted s (slice s W y u p)) = weighted s p := by
  apply Measure.ext
  intro E e
  rw [Measure.sum_apply _ e]
  have q (u : Reading s W) :
      weighted s (slice s W y u p) E = weighted s p (E ∩ {ω | scan s W y ω = u}) := by
    rw [weighted_eq _ _ e,weighted_eq _ _ (e.inter (slice_meas ..)),
      Billing.total,Billing.total,slice,restricted_inter]
  simp_rw [q]
  have i : E = ⋃ u, E ∩ {ω | scan s W y ω = u} := by ext; simp
  conv_rhs => rw [i]
  symm
  exact measure_iUnion (fun i j t => Set.disjoint_left.mpr fun _ a b =>
    t (Eq.trans (Eq.symm a.2) b.2)) fun _ => e.inter (slice_meas ..)

theorem slice_fixed {u : Reading s W} {v : Score}
    (b : Separate W) (l : Z ⊆ W) (e : FixedCost s W Z C m v ω) :
    FixedCost s W Z C m (slice s W (extreme m) u v) ω := by
  intro H j ξ i
  by_cases t : scan s W (extreme m) ω = u
  · rw [slice_same t,slice_same ((scan_preserved b (j.trans l) i).symm.trans t)]
    exact e _ j _ i
  simp [slice,restricted,t]

theorem slice_insert {u : Reading s W} (b : Separate W) (l : A ∈ W)
    {x y : Point} (j : Insertion s A C x y d ω ξ)
    (w : A = room L σ q) (a : 0 ≤ t) :
    slice s W a' u (priceWeight L σ s t h) ω ≤ slice s W a' u (priceWeight L σ s t h) ξ := by
  by_cases o : scan s W a' ω = u
  · rw [slice_same o,slice_same ((scan_insert b l j).symm.trans o)]
    exact inserted j w a
  simp [slice,restricted,o]

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
