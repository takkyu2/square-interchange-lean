module

public import Toth.Danger

/-! Paying for the labels near the boundary using only a linear strip from each large square. -/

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

def borderSites (V A : Finset Site) :=
  grow V A 4 ∩ grow V (V \ A) 4

theorem on_line : x ∈ borderSites V A ↔
    (∃ y ∈ A, x ∈ V ∧ rad y x ≤ 4) ∧ (∃ t ∈ V \ A, x ∈ V ∧ rad t x ≤ 4) := by
  simp only [borderSites,Finset.mem_inter,grow_iff]

theorem not_center (h : x ∈ borderSites V (body V T I B)) : x ∉ I := by
  obtain ⟨y,a,_,d⟩ := (on_line.mp h).2
  intro j
  exact (Finset.mem_sdiff.mp a).2 (body_left j
    (disk_iff.mpr ⟨(Finset.mem_sdiff.mp a).1,by rw [rad,separation_comm];exact d.trans (by decide)⟩))

def band (V : Finset Site) (w : ℕ) (t : Site) :=
  disk V (corner w t) (2*w+4) \ disk V (corner w t) (2*w-4)

theorem band_size (a : 2 ≤ w) (V : Finset Site) (t : Site) :
    (band V w t).card ≤ 160*w := by
  have y : square (2*w-4) ⊆ square (2*w+4) := by
    intro p j
    simp only [square,Finset.mem_product,Finset.mem_Icc] at j ⊢
    omega
  refine le_trans (b := (square (2*w+4) \ square (2*w-4)).card) ?_ ?_
  · refine Finset.card_le_card_of_injOn (fun p => corner w t - p) ?_
      (fun _ _ _ _ eq => sub_right_inj.mp eq)
    intro p j
    simp only [Finset.mem_coe,band,Finset.mem_sdiff,disk_iff,rad,Budgeting.separation,
      square,Finset.mem_product,Finset.mem_Icc,Prod.fst_sub,Prod.snd_sub] at j ⊢
    have r : ¬ max ((corner w t).1 - p.1).natAbs ((corner w t).2 - p.2).natAbs ≤ 2*w-4 :=
      fun m => j.2 ⟨j.1.1,m⟩
    omega
  rw [Finset.card_sdiff_of_subset y,square_card,square_card,Nat.sub_le_iff_le_add]
  generalize e : 2*w-4 = z
  have v : z+4 = 2*w := by omega
  nlinarith [congrArg (fun n : ℕ => n^2) v]

def rails (V : Finset Site) (w : ℕ) (B : Finset Site) := B.biUnion (band V w)

theorem rails_le (a : 2 ≤ w) (V B : Finset Site) : (rails V w B).card ≤ B.card*(160*w) := by
  refine (Finset.card_biUnion_le ..).trans ?_
  rw [← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun _ _ => band_size a _ _

theorem outer (h : x ∈ borderSites V (body V (large V w) I B)) (a : 2 ≤ w)
    (e : x ∉ grow V I 32) : x ∈ rails V w B := by
  obtain ⟨⟨y,j,v,d⟩,⟨p,r,_,m⟩⟩ := on_line.mp h
  rcases Finset.mem_union.mp j with g|g
  · obtain ⟨i,t,_,b⟩ := grow_iff.mp g
    exact (e (grow_iff.mpr ⟨_,t,v,(separation_triangle _ y _).trans
      ((Nat.add_le_add b d).trans (by decide))⟩)).elim
  obtain ⟨u,t,j⟩ := Finset.mem_biUnion.mp g
  have l := (disk_iff.mp j).2
  refine Finset.mem_biUnion.mpr ⟨u,t,Finset.mem_sdiff.mpr
    ⟨disk_iff.mpr ⟨v,(separation_triangle _ y _).trans (Nat.add_le_add l d)⟩,?_⟩⟩
  intro q
  have z := (disk_iff.mp q).2
  rw [rad,separation_comm p x] at m
  exact (Finset.mem_sdiff.mp r).2 (body_right t (disk_iff.mpr ⟨(Finset.mem_sdiff.mp r).1,
    (separation_triangle _ x _).trans ((Nat.add_le_add z m).trans (by omega))⟩))

theorem Complete.cost (a : Complete V (large V w) H ρ b l z I B) (q : 2 ≤ w) :
    mass ρ (borderSites V (body V (large V w) I B)) ≤
      mass ρ (grow V I 32 \ I) + B.card*(160*w)*b := by
  let D := borderSites V (body V (large V w) I B)
  let R := grow V I 32
  have sub : D \ R ⊆ rails V w B := fun x t =>
    outer (Finset.mem_sdiff.mp t).1 q (Finset.mem_sdiff.mp t).2
  have u : D ∩ R ⊆ R \ I := fun _ j => Finset.mem_sdiff.mpr
    ⟨(Finset.mem_inter.mp j).2,not_center (Finset.mem_inter.mp j).1⟩
  have y : mass ρ D = mass ρ (D ∩ R) + mass ρ (D \ R) := (Finset.sum_inter_add_sum_sdiff ..).symm
  refine y.le.trans (Nat.add_le_add (mass_le _ u) ?_)
  refine le_trans (b := (D \ R).card*b) ?_
    (Nat.mul_le_mul_right b ((Finset.card_le_card sub).trans (rails_le q _ _)))
  rw [← smul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun x j => ?_
  have g := (Finset.mem_sdiff.mp j).1
  obtain ⟨p,d,e,t⟩ := (on_line.mp g).1
  exact (a.shelter e (not_center g) d (by rw [rad,separation_comm];exact t.trans (by decide))).le

theorem Complete.afford {R : Site → Finset Site} {t : ℕ}
    (a : Complete V (large V w) H ρ b l z I B) (q : 2 ≤ w)
    (p : Funded V (large V w) R H ρ b t) (u : l*(160*w)*b ≤ t) :
    l * mass ρ (borderSites V (body V (large V w) I B)) ≤ 2 * mass ρ I := by
  refine (Nat.mul_le_mul_left _ (a.cost q)).trans ?_
  rw [mul_add,two_mul,show l * (B.card*(160*w)*b) = B.card*(l*(160*w)*b) by ring]
  exact Nat.add_le_add a.rim ((Nat.mul_le_mul_left _ u).trans (a.balance p))

def extent (w : ℕ) (I B : Finset Site) := I.card + w*B.card

theorem Complete.extent_cost {R : Site → Finset Site} {t : ℕ}
    (a : Complete V (large V w) H ρ b l z I B) (q : 0 < l)
    (p : Funded V (large V w) R H ρ b t) (u : l*(160*w)*b ≤ t) :
    b * extent w I B ≤ 102401*l^2 * mass ρ I := by
  have y : b*w ≤ t := le_trans (b := l*(160*w)*b) (by
    rw [mul_comm b]
    exact Nat.mul_le_mul_right _ ((show w ≤ 160*w by omega).trans (Nat.le_mul_of_pos_left _ q))) u
  have e : b*(w*B.card) ≤ l^2 * mass ρ I := by
    rw [← mul_assoc,mul_comm _ B.card]
    exact ((Nat.mul_le_mul_left _ y).trans (a.balance p)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  rw [extent,mul_add,show 102401*l^2 = 102400*l^2+l^2 by ring,add_mul]
  exact Nat.add_le_add ((Nat.mul_le_mul_left _ (Finset.card_le_card
    (centre a.sub 32))).trans (a.area_bound q)) e

end Garden
end Renewal
end Account
end Room
end Trace
end Toth
