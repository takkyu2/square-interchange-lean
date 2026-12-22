module

public import Toth.Clip

/-! Control of every thickening during simultaneous growth of a finite collection of seeds. -/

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

def disk (V : Finset Site) (x : Site) (r : ℕ) := V.filter fun y => rad x y ≤ r

theorem disk_iff : y ∈ disk V x r ↔ y ∈ V ∧ rad x y ≤ r := Finset.mem_filter

theorem disk_self (a : x ∈ V) (r : ℕ) : x ∈ disk V x r :=
  disk_iff.mpr ⟨a,by simp [rad]⟩

theorem disk_size (V : Finset Site) (x : Site) (r : ℕ) :
    (disk V x r).card ≤ (2*r+1)^2 := by
  rw [← square_card]
  refine Finset.card_le_card_of_injOn (fun y => x - y) ?_ (fun _ _ _ _ eq => sub_right_inj.mp eq)
  intro y a
  have h := (disk_iff.mp a).2
  unfold rad Budgeting.separation at h
  simp only [Finset.mem_coe,square,Finset.mem_product,Finset.mem_Icc,
    Prod.fst_sub,Prod.snd_sub]
  omega

def grow (V I : Finset Site) (r : ℕ) := I.biUnion fun x => disk V x r

theorem grow_iff : y ∈ grow V I r ↔ ∃ x ∈ I, y ∈ V ∧ rad x y ≤ r := by
  simp only [grow,Finset.mem_biUnion,disk_iff]

theorem centre (a : I ⊆ V) (r : ℕ) : I ⊆ grow V I r :=
  fun x j => Finset.mem_biUnion.mpr ⟨x,j,disk_self (a j) _⟩

theorem grow_le : grow V I r ⊆ V :=
  fun _ v => by obtain ⟨_,_,z,_⟩ := grow_iff.mp v;exact z

theorem grow_in (a : I ⊆ Z) (b : r ≤ d) : grow V I r ⊆ grow V Z d := by
  intro y j
  obtain ⟨x,g,t,v⟩ := grow_iff.mp j
  exact grow_iff.mpr ⟨x,a g,t,v.trans b⟩

theorem further (V I : Finset Site) (r d : ℕ) : grow V (grow V I r) d ⊆ grow V I (r+d) := by
  intro y j
  obtain ⟨x,g,t,v⟩ := grow_iff.mp j
  obtain ⟨z,k,_,w⟩ := grow_iff.mp g
  exact grow_iff.mpr ⟨z,k,t,(separation_triangle ..).trans (Nat.add_le_add w v)⟩

def mass (ρ : Site → ℕ) (I : Finset Site) := ∑ x ∈ I, ρ x

theorem mass_le (ρ : Site → ℕ) (a : I ⊆ Z) : mass ρ I ≤ mass ρ Z :=
  Finset.sum_le_sum_of_subset a

theorem mass_one (ρ : Site → ℕ) (a : x ∈ I) : ρ x ≤ mass ρ I :=
  Finset.single_le_sum (f := ρ) (fun _ _ => Nat.zero_le _) a

def Controlled (V : Finset Site) (ρ : Site → ℕ) (b l : ℕ) (I : Finset Site) :=
  ∀ r, b * (grow V I r).card ≤ (2*r+256*l)^2 * mass ρ I

theorem start (V : Finset Site) (ρ : Site → ℕ) (b l : ℕ) : Controlled V ρ b l ∅ :=
  fun _ => by simp [grow]

theorem Controlled.seed (a : Controlled V ρ b l I) (j : 0 < l) (e : b ≤ ρ x) :
    Controlled V ρ b l (insert x I) := by
  by_cases t : x ∈ I
  · rwa [Finset.insert_eq_of_mem t]
  intro r
  have y : (grow V (insert x I) r).card ≤ (2*r+256*l)^2 + (grow V I r).card := by
    rw [grow,Finset.biUnion_insert]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add_right
      ((disk_size ..).trans (Nat.pow_le_pow_left (by omega) _)) _)
  have q : mass ρ (insert x I) = ρ x + mass ρ I := Finset.sum_insert t
  refine (Nat.mul_le_mul_left b y).trans ?_
  rw [q,mul_add,mul_add,Nat.mul_comm b]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ e) (a r)

theorem ratio (j : 0 < l) (r : ℕ) :
    l*(2*(32+r)+256*l)^2 ≤ (l+1)*(2*r+256*l)^2 := by
  have e : 1 ≤ l := j
  nlinarith only [Nat.mul_le_mul_left l e,Nat.zero_le (l*r),Nat.zero_le (r^2),Nat.zero_le l]

theorem Controlled.expand (a : Controlled V ρ b l I) (j : 0 < l) (f : I ⊆ V)
    (t : mass ρ I < l * mass ρ (grow V I 32 \ I)) :
    Controlled V ρ b l (grow V I 32) := by
  intro r
  have e : mass ρ (grow V I 32 \ I) + mass ρ I = mass ρ (grow V I 32) :=
    Finset.sum_sdiff (centre f _)
  have y : (l+1)*mass ρ I ≤ l*mass ρ (grow V I 32) := by
    rw [← e,mul_add,add_mul,one_mul,add_comm]
    exact Nat.add_le_add_right t.le _
  apply Nat.le_of_mul_le_mul_left _ j
  calc
    _ ≤ l*((2*(32+r)+256*l)^2 * mass ρ I) := Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left b (Finset.card_le_card (further ..))).trans (a _))
    _ = l*(2*(32+r)+256*l)^2 * mass ρ I := by rw [mul_assoc]
    _ ≤ (l+1)*(2*r+256*l)^2 * mass ρ I := Nat.mul_le_mul_right _ (ratio j r)
    _ = (2*r+256*l)^2 * ((l+1)*mass ρ I) := by ring
    _ ≤ (2*r+256*l)^2 * (l*mass ρ (grow V I 32)) := Nat.mul_le_mul_left _ y
    _ = _ := by ring
end Garden
end Renewal
end Account
end Room
end Trace
end Toth
