module

public import Toth.OrdinaryEvents

/-! Small patches whose edge sets see all trials of the selected centres. -/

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


variable {S T U₁ : Finset Site}

def patch (L : Lattice k D) (σ : Site → Fin (k+1)) (p : Site) :=
  (disk L.labels p 1).biUnion fun q => incident (room L σ q)

def eraser (L : Lattice k D) (σ : Site → Fin (k+1)) (S : Finset Site) :=
  S.biUnion (patch L σ)

theorem patch_sub (a : p ∈ S) : patch L σ p ⊆ eraser L σ S :=
  fun _ t => Finset.mem_biUnion.mpr ⟨_,a,t⟩

theorem about_patch (j : e ∈ patch L σ p) :
    ∃ q ∈ L.labels, rad p q ≤ 1 ∧ e ∈ incident (room L σ q) := by
  obtain ⟨q,t,y⟩ := Finset.mem_biUnion.mp j
  exact ⟨_,(disk_iff.mp t).1,(disk_iff.mp t).2,y⟩

theorem patch_self (a : p ∈ L.labels) : incident (room L σ p) ⊆ patch L σ p :=
  fun _ t => Finset.mem_biUnion.mpr ⟨_,disk_self a _,t⟩

theorem patch_seam (a : p ∈ L.labels) (v : Fin (k+1)) : seam L σ p v ⊆ patch L σ p := by
  intro t u
  have y := (core_iff.mp (seam_mem.mp u).1).1
  have i : t.1 ∈ room L σ (owner L σ t.1) := area_mem.mpr ⟨y,rfl⟩
  have l := (wins L σ y).label
  have o : t ∈ incident (room L σ (owner L σ t.1)) := incident_mem.mpr ⟨_,i,.inl rfl⟩
  exact Finset.mem_biUnion.mpr ⟨_,disk_iff.mpr ⟨l,seam_local a l u o⟩,o⟩

theorem near_eraser (a : p ∈ L.labels) (v : e ∈ incident (room L σ p))
    (g : e ∈ eraser L σ S) : p ∈ grow L.labels S 2 := by
  obtain ⟨q,t,h⟩ := Finset.mem_biUnion.mp g
  obtain ⟨z,m,i,w⟩ := about_patch h
  exact grow_iff.mpr ⟨q,t,a,(separation_triangle q z p).trans <|
    (Nat.add_le_add i (connected_labels m a (Finset.not_disjoint_iff.mpr ⟨_,w,v⟩))).trans
      (by decide)⟩

theorem patch_near (h : ¬Disjoint (patch L σ p) (patch L σ q)) : rad p q ≤ 3 := by
  obtain ⟨e,w,d⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨r,y,u,i⟩ := about_patch w
  obtain ⟨x,t,v,j⟩ := about_patch d
  have b := connected_labels y t (Finset.not_disjoint_iff.mpr ⟨e,i,j⟩)
  rw [rad,separation_comm] at v
  exact (separation_triangle p r q).trans <| (Nat.add_le_add u
    ((separation_triangle r x q).trans (Nat.add_le_add b v))).trans (by decide)

theorem affected_near (j : p ∈ involved L σ (eraser L σ S)) :
    p ∈ grow L.labels S 2 := by
  obtain ⟨e,h,v⟩ := Finset.mem_biUnion.mp j
  obtain ⟨i,_,d⟩ := Finset.mem_filter.mp v
  obtain ⟨q,t,h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨z,m,w,u⟩ := about_patch h
  have y := seam_local i m d u
  rw [rad,separation_comm] at y
  exact grow_iff.mpr ⟨q,t,i,(separation_triangle q z _).trans (Nat.add_le_add w y)⟩

def patchSize (k : ℕ) := 9*((28*k+1)^2*4)

theorem patch_size (L : Lattice k D) (σ : Site → Fin (k+1)) (p : Site) :
    (patch L σ p).card ≤ patchSize k := by
  refine Finset.card_biUnion_le.trans <| le_trans (b := (disk L.labels p 1).card*((28*k+1)^2*4))
    ?_ (Nat.mul_le_mul_right _ (disk_size ..))
  rw [← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun _ _ => (perimeter _).trans (Nat.mul_le_mul_right _ (upper ..))

theorem eraser_size (L : Lattice k D) (σ : Site → Fin (k+1)) (S : Finset Site) :
    (eraser L σ S).card ≤ S.card * patchSize k := by
  refine Finset.card_biUnion_le.trans ?_
  rw [← smul_eq_mul S.card,← Finset.sum_const]
  exact Finset.sum_le_sum fun _ _ => patch_size ..

theorem spread_patch (L : Lattice k D) (σ : Site → Fin (k+1)) (S : Finset Site)
    (ρ : Site → ℕ) :
    ∃ U ⊆ S, (↑U : Set Site).PairwiseDisjoint (patch L σ) ∧ mass ρ S ≤ 49 * mass ρ U := by
  let R (p q : Site) := ¬Disjoint (patch L σ p) (patch L σ q)
  have h : sparse S R 49 := by
    intro x _
    refine le_trans (Finset.card_le_card ?_) (disk_size S x 3)
    intro y t
    simp only [Finset.mem_filter] at t
    obtain ⟨j,o⟩ := t
    exact disk_iff.mpr ⟨j,o.elim (fun e => by simp [e,rad]) patch_near⟩
  obtain ⟨U,t,r,a⟩ := extract h (fun w p => w p.symm) ρ
  exact ⟨U,t,fun _ i _ j u => not_not.mp (r i j u),a⟩

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
