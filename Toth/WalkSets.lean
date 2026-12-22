module

public import Toth.RegionPrice

/-! Counting connected sets with a fixed starting point by the sets visited by bounded-step walks. -/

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

def visits (V : Finset Site) (d : ℕ) (x : Site) : ℕ → Finset (Finset Site)
  | 0 => {{x}}
  | n+1 => (disk V x d).biUnion fun y => (visits V d y n).image (insert x)

theorem visits_step :
    A ∈ visits V d x (n+1) ↔ ∃ y ∈ disk V x d, ∃ G ∈ visits V d y n, insert x G = A := by
  simp only [visits,Finset.mem_biUnion,Finset.mem_image]

theorem visits_size (V : Finset Site) (d n : ℕ) (x : Site) :
    (visits V d x n).card ≤ ((2*d+1)^2)^n := by
  induction n generalizing x with
  | zero => simp [visits]
  | succ n ih =>
    rw [visits,pow_succ']
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun y _ =>
      Finset.card_image_le.trans (ih y))).trans ?_)
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (disk_size ..)

theorem visits_start (a : A ∈ visits V d x n) : x ∈ A := by
  cases n with
  | zero => simp [show A = {x} from Finset.mem_singleton.mp a]
  | succ n =>
    obtain ⟨_,_,_,_,rfl⟩ := visits_step.mp a
    exact Finset.mem_insert_self ..

theorem visits_spur {A : Finset Site} {x : Site} {n : ℕ} (a : A ∈ visits V d x n) (v : x ∈ V) (e : y ∈ A) (j : z ∈ disk V y d) :
    insert z A ∈ visits V d x (n+2) := by
  by_cases h : x = y
  · subst x
    have t : y ∈ disk V z d := disk_iff.mpr ⟨v,by
      rw [rad,separation_comm]; exact (disk_iff.mp j).2⟩
    exact visits_step.mpr ⟨z,j,_,visits_step.mpr ⟨_,t,_,a,rfl⟩,
      Finset.insert_eq_of_mem (Finset.mem_insert_of_mem e)⟩
  cases n with
  | zero =>
    rw [show A = {x} from Finset.mem_singleton.mp a,Finset.mem_singleton] at e
    exact (h e.symm).elim
  | succ n =>
    obtain ⟨q,k,G,t,rfl⟩ := visits_step.mp a
    exact visits_step.mpr ⟨q,k,_,visits_spur t (disk_iff.mp k).1
      ((Finset.mem_insert.mp e).resolve_left (Ne.symm h)) j,Finset.insert_comm ..⟩

termination_by n

theorem visits_lengthen (a : A ∈ visits V d x n) (v : x ∈ V) (u : n ≤ l) :
    A ∈ visits V d x l := by
  induction l, u using Nat.le_induction with
  | base => exact a
  | succ i _ ih =>
    exact visits_step.mpr ⟨_,disk_self v _,_,ih,Finset.insert_eq_of_mem (visits_start a)⟩

def Extendible (V S : Finset Site) (d : ℕ) :=
  ∀ A ⊆ S, A.Nonempty → (S \ A).Nonempty → ∃ y ∈ A, ∃ z ∈ S \ A, z ∈ disk V y d

theorem Extendible.trace {A : Finset Site} {n : ℕ} (k : Extendible V S d) (v : x ∈ V)
    (a : A ∈ visits V d x n) (j : A ⊆ S) :
    S ∈ visits V d x (n+2*(S \ A).card) := by
  by_cases l : (S \ A).Nonempty
  · obtain ⟨y,t,z,w,u⟩ := k A j ⟨x,visits_start a⟩ l
    obtain ⟨e,g⟩ := Finset.mem_sdiff.mp w
    have r : (S \ insert z A).card + 1 = (S \ A).card := by
      rw [show S \ insert z A = (S \ A).erase z by ext; simp; tauto]
      exact Finset.card_erase_add_one w
    have b := k.trace v (visits_spur a v t u) (Finset.insert_subset e j)
    rwa [show n+2*(S \ A).card = n+2+2*(S \ insert z A).card by omega]
  have t := Finset.not_nonempty_iff_eq_empty.mp l
  have eq := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp t) j
  simpa [t,eq] using a
termination_by (S \ A).card
decreasing_by omega

theorem Extendible.tour (k : Extendible V S d) (v : x ∈ V) (u : x ∈ S)
    (b : S.card ≤ n) : S ∈ visits V d x (2*n) := by
  have g := k.trace v (A := {x}) (n := 0) (by simp [visits]) (Finset.singleton_subset_iff.mpr u)
  exact visits_lengthen g v (by have := Finset.card_le_card (show S \ {x} ⊆ S from Finset.sdiff_subset);omega)

end Garden
end Renewal
end Account
end Room
end Trace
end Toth
