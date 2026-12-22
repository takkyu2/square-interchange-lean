module

public import Toth.LabelTrail

/-! A route across a union of squares costs the sum of their diameters, even if the squares overlap. -/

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
namespace Garden

open Budgeting Layout

variable {V I B H G A F Z U : Finset Site} {x y z p q : Site}
  {r w d l k K i n b : ℕ} {ρ : Site → ℕ} {T : Site → Finset Site}

variable {g : Gauge} {f : Signal} {S : Finset Site}

def traceSet (U : Finset Site) (y : Site) (A : Finset Site) :=
  A.image (fun x => distance U x y)

theorem trace_bound (b : Field V) (l : disk V p r ⊆ U)
    (v : ∀ x ∈ U, ∃ t, Trail U x y t) :
    (traceSet U y (disk V p r)).card ≤ 4*r+1 := by
  by_cases z : (disk V p r).Nonempty
  · obtain ⟨x,t,h⟩ := Finset.exists_min_image _ (fun x => distance U x y) z
    have u : traceSet U y (disk V p r) ⊆
        Finset.Icc (distance U x y) (distance U x y+4*r) := by
      intro i a
      obtain ⟨q,j,rfl⟩ := Finset.mem_image.mp a
      obtain ⟨_,a,e⟩ := b.disk_line l j t
      obtain ⟨_,k⟩ := v x (l t)
      exact Finset.mem_Icc.mpr ⟨h _ j,by have := a.triangle k;omega⟩
    refine (Finset.card_le_card u).trans ?_
    rw [Nat.card_Icc]
    omega
  simp [traceSet,Finset.not_nonempty_iff_eq_empty.mp z]

theorem trace_sum {p' : Site → Site} (b : Field V) (a : I.biUnion (fun i => disk V (p' i) r) ⊆ U)
    (v : ∀ x ∈ U, ∃ t, Trail U x y t) :
    (traceSet U y (I.biUnion fun i => disk V (p' i) r)).card ≤ I.card*(4*r+1) := by
  have e : traceSet U y (I.biUnion fun i => disk V (p' i) r) ⊆
      I.biUnion fun i => traceSet U y (disk V (p' i) r) := by
    intro z h
    obtain ⟨x,t,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨i,l,k⟩ := Finset.mem_biUnion.mp t
    exact Finset.mem_biUnion.mpr ⟨_,l,Finset.mem_image_of_mem _ k⟩
  refine (Finset.card_le_card e).trans (Finset.card_biUnion_le.trans ?_)
  rw [← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun i h => trace_bound b
    (fun _ j => a (Finset.mem_biUnion.mpr ⟨i,h,j⟩)) v

theorem Joined.distances (a : Joined V (large V w) I B z) (b : Field V)
    (v : y ∈ body V (large V w) I B) (g : 0 < w) :
    (traceSet (body V (large V w) I B) y (body V (large V w) I B)).card ≤
      33*extent w I B := by
  let U := body V (large V w) I B
  have m (x) (t : x ∈ U) := a.trail b t v
  have f : grow V I 8 ⊆ U := Finset.subset_union_left
  have h : B.biUnion (large V w) ⊆ U := Finset.subset_union_right
  have l := trace_sum (p' := id) (r := 8) b f m
  have t := trace_sum (p' := corner w) (r := 2*w) b h m
  change (traceSet U y (grow V I 8 ∪ B.biUnion (large V w))).card ≤ _
  rw [traceSet,Finset.image_union]
  refine (Finset.card_union_le ..).trans ((Nat.add_le_add l t).trans ?_)
  unfold extent
  nlinarith [Nat.mul_le_mul_right B.card g]

def best (U : Finset Site) (x y : Site) : List Link :=
  if a : ∃ t, Trail U x y t ∧ t.length = distance U x y then a.choose else []

structure Simple (U : Finset Site) (x y : Site) (t : List Link) (n : ℕ) : Prop where
  steps : Trail U x y t
  length : t.length ≤ n
  unique : t.Nodup

theorem Joined.best (a : Joined V (large V w) I B z) (b : Field V)
    (u : x ∈ body V (large V w) I B)
    (v : y ∈ body V (large V w) I B) (g : 0 < w) :
    Simple (body V (large V w) I B) x y (Garden.best (body V (large V w) I B) x y)
      (33*extent w I B) := by
  obtain ⟨t,e⟩ := a.trail b u v
  have h := e.optimal.2
  rw [Garden.best,dite_eq_left h]
  have k := h.choose_spec.1.all_positions h.choose_spec.2
  exact ⟨h.choose_spec.1,(Finset.card_range _).ge.trans
    ((Finset.card_le_card k.2.2).trans (a.distances b v g)),k.2.1⟩

end Garden
end Renewal
end Account
end Room
end Trace
end Toth
