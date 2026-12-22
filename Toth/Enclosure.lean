module

public import Toth.Edit
public import Toth.SectionMass

/-! The one-tile comparison for a restricted set of input configurations, with redraw of an entire region. -/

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

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D A : Finset Site} {C : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d : ℕ} {K : ℝ≥0∞}

open Filter
variable {J : Finset Edge} {U V : Set Sample} {M : Finset Site}
  {b : ℝ} {keep : Point → Bool} {G : ℕ → Set Sample} {i n : ℕ}

theorem enters (r : data s D C c ω = R) (u : unit c p = unit c x) (h : p ∈ keys R) :
    p ∈ gates s ω (zone D c x) C := by
  subst R
  have j := source_mem.mp h
  unfold feed zone at j
  rw [u] at j
  exact mem_gates.mpr j

theorem amended (a : x ∈ gates s ω (zone D c x) C)
    (b : y ∈ gates s ω (zone D c x) C)
    (u : Cue.Edit s ω ξ (zone D c x) M C x y n) :
    data s D C c ξ = turn x y (data s D C c ω) := by
  ext ⟨p,q⟩
  rw [turn_mem]
  by_cases k : p.1 ∈ zone D c x
  · have j : (Equiv.swap x y p).1 ∈ zone D c x := by
      rw [Equiv.swap_apply_def]
      split_ifs
      · exact (mem_gates.mp b).inside
      · exact (mem_gates.mp a).inside
      exact k
    rw [← book_mem_at k,← book_mem_at j,book_mem,book_mem,← u.silent.port_eq (.inl rfl)]
    have e : port s ω (zone D c x) C p ↔ port s ω (zone D c x) C (Equiv.swap x y p) := by
      refine ⟨fun t => t.swap_mem (mem_gates.mp a) (mem_gates.mp b),fun t => ?_⟩
      simpa using t.swap_mem (mem_gates.mp a) (mem_gates.mp b)
    rw [← e]
    refine and_congr_right ?_
    intro m
    rw [← (port.end_iff ((u.silent.port_eq (.inl rfl) p C).mp m)),
      ← (port.end_iff (e.mp m)),u.change p m]
  rw [swap_out (mem_gates.mp a) (mem_gates.mp b) k]
  by_cases z : p.1 ∈ D
  · have f : Disjoint (zone D c p) (zone D c x) :=
      Finset.disjoint_left.mpr fun _ a b => zone_away z k b a
    rw [← book_at,← book_at,u.silent.books f C]
  exact iff_of_false (fun e => z (data_mem.mp e).1.mem) (fun e => z (data_mem.mp e).1.mem)

structure Enclosure (s : ℝ) (A M : Finset Site) (C : Set Site) (J : Finset Edge)
    (U V : Set Sample) (b : ℝ) (d : ℕ) : Prop where
  restrict : MeasurableSet U
  core_sub : core M ⊆ J
  ok : ∀ ω ζ p q, let ξ := replace (core M) ω ζ
    ξ ∈ U → p ∈ gates s ξ A C → q ∈ gates s ξ A C →
    ∃ n h, Cue.Ready s ω ζ A M C p q b n h d
  retains : ∀ ω ξ p q, ω ∈ U → Cue.Edit s ω ξ A M C p q (6*d) → ξ ∈ V

def portionOf (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I)
    (J : Finset Edge) (ω : Sample) := sectionMass s (data s D C c) J ω

theorem Enclosure.pay (u : Enclosure s (zone D c x) M C J U V b d)
    (v : MeasurableSet V) (fair : ∀ᵐ ζ ∂law s, Fair s (replace J ω ζ) M)
    (hx : x ∈ keys R) (hy : y ∈ keys R) (e : unit c x = unit c y) :
    portionOf s D C c J ω U R ≤ Cue.price s M b d * portionOf s D C c J ω V (turn x y R) := by
  have m := data_meas s D C c
  unfold portionOf
  rw [nested m u.restrict u.core_sub,nested m v u.core_sub ω s (turn x y R),
    ← lintegral_const_mul _ (show Measurable (fun ζ => sectionMass s (data s D C c)
        (core M) (replace J ω ζ) V (turn x y R)) from
        (section_meas m v s _ _).comp (given_meas measurable_id J ω))]
  apply lintegral_mono_ae
  filter_upwards [fair] with ζ k
  apply Cue.edit_bound k
  apply Eventually.of_forall
  intro η t
  have a := enters t.2 (x := x) rfl hx
  have g := enters t.2 e.symm hy
  obtain ⟨n,h,r⟩ := u.ok _ η x y t.1 a g
  refine ⟨_,_,_,_,n,h,r,fun ξ l => ⟨u.retains _ _ x y t.1 l,?_⟩⟩
  exact (amended a g l).trans (congrArg (turn x y) t.2)

end Account
end Room
end Trace
end Toth
