module

public import Toth.Bloom

/-! Disjoint accounts for overlapping squares of large local load. -/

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

variable {τ : Site → ℕ} {h : ℕ}

def tile (w : ℕ) (x : Site) : Site := (x.1 / (w:ℤ),x.2 / (w:ℤ))

def corner (w : ℕ) (x : Site) : Site := (x.1*w,x.2*w)

def large (V : Finset Site) (w : ℕ) (t : Site) := disk V (corner w t) (2*w)

def sourceAt (V : Finset Site) (w : ℕ) (τ : Site → ℕ) (t : Site) :=
  V.filter fun x => tile w x = t ∧ 0 < τ x

def full (V : Finset Site) (w K : ℕ) (τ : Site → ℕ) :=
  (V.image (tile w)).filter fun t => K ≤ mass τ (sourceAt V w τ t)

theorem src : x ∈ sourceAt V w τ y ↔ x ∈ V ∧ tile w x = y ∧ 0 < τ x := Finset.mem_filter

theorem cell (a : 0 < w) (x : Site) : rad (corner w (tile w x)) x ≤ w := by
  have f (q : ℤ) : q/(w:ℤ)*w ≤ q ∧ q < q/(w:ℤ)*w + w := by
    have e : 0 < (w:ℤ) := by omega
    exact ⟨Int.ediv_mul_le _ e.ne',by
      simpa only [add_mul,one_mul] using
        (Int.ediv_lt_iff_lt_mul e).mp (lt_add_one (q/(w:ℤ)))⟩
  have p := f x.1
  have q := f x.2
  simp only [tile,corner,rad,Budgeting.separation]
  omega

theorem one_coord (a : 0 < w) (u v : ℤ) (d : v ≤ u + w) :
    v / (w:ℤ) ≤ u / w + 1 := by
  have e : 0 < (w:ℤ) := by omega
  have l : u < u/(w:ℤ)*w + w := by
    simpa only [add_mul,one_mul] using
      (Int.ediv_lt_iff_lt_mul e).mp (lt_add_one (u/(w:ℤ)))
  have p : v/(w:ℤ) < u/w + 1 + 1 :=
    (Int.ediv_lt_iff_lt_mul e).mpr (by rw [add_mul,add_mul,one_mul];omega)
  omega

theorem adjacent_tiles (a : 0 < w) (d : rad x y ≤ w) : rad (tile w x) (tile w y) ≤ 1 := by
  unfold rad Budgeting.separation at d
  have p := one_coord a x.1 y.1 (by omega)
  have q := one_coord a x.2 y.2 (by omega)
  have p' := one_coord a y.1 x.1 (by omega)
  have q' := one_coord a y.2 x.2 (by omega)
  simp only [tile,rad,Budgeting.separation]
  omega

theorem within_tile (a : 0 < w) (d : rad x y ≤ w) (v : x ∈ V) :
    x ∈ large V w (tile w y) := by
  refine disk_iff.mpr ⟨v,(separation_triangle _ y _).trans ?_⟩
  rw [separation_comm y x,two_mul]
  exact Nat.add_le_add (cell a _) d

theorem funded (a : 0 < w) (j : ∀ x ∈ V, 0 < τ x → b ≤ ρ x)
    (k : ∀ x ∈ V, h * τ x ≤ ρ x) :
    Funded V (large V w) (sourceAt V w τ) (full V w K τ) ρ b (h*K) := by
  refine ⟨fun _ _ => Finset.filter_subset ..,?_,?_,?_,?_⟩
  · intro t _ x b
    obtain ⟨v,rfl,_⟩ := src.mp b
    exact within_tile a (by simp [rad]) v
  · intro t _ x b
    exact j _ (src.mp b).1 (src.mp b).2.2
  · intro t y
    refine (Nat.mul_le_mul_left h (Finset.mem_filter.mp y).2).trans ?_
    rw [mass,Finset.mul_sum]
    exact Finset.sum_le_sum fun x e => k x (src.mp e).1
  intro p _ q _ e
  exact Finset.disjoint_left.mpr fun _ x y => e ((src.mp x).2.1.symm.trans (src.mp y).2.1)

def blocked (V : Finset Site) (w K : ℕ) (τ : Site → ℕ) :=
  (full V w K τ).biUnion (large V w)

theorem passes (a : 0 < w) (v : x ∈ V) (d : x ∉ blocked V w K τ)
    (u : y ∈ disk V x w) : mass τ (sourceAt V w τ (tile w y)) < K := by
  by_contra! b
  have l := disk_iff.mp u
  exact d (Finset.mem_biUnion.mpr ⟨_,Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem _ l.1,b⟩,within_tile a l.2 v⟩)

theorem low (a : 0 < w) (v : x ∈ V) (d : x ∉ blocked V w K τ) :
    mass τ (disk V x w) ≤ 9*K := by
  let F := disk V x w
  let G := F.image (tile w)
  have q : G.card ≤ 9 := by
    refine (Finset.card_le_card (t := disk G (tile w x) 1) ?_).trans (disk_size ..)
    intro z e
    have c := e
    obtain ⟨y,u,rfl⟩ := Finset.mem_image.mp e
    exact disk_iff.mpr ⟨c,adjacent_tiles a (disk_iff.mp u).2⟩
  have l : ∀ y ∈ F, tile w y ∈ G := fun y j => Finset.mem_image_of_mem _ j
  refine le_trans (b := G.card*K) ?_ (Nat.mul_le_mul_right _ q)
  rw [mass,← Finset.sum_fiberwise_of_maps_to l,← smul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun z b' => ?_
  obtain ⟨y,u,rfl⟩ := Finset.mem_image.mp b'
  refine le_trans ?_ (passes a v d u).le
  rw [← Finset.sum_filter_of_ne (p := fun i => 0 < τ i) (fun _ _ h => Nat.pos_of_ne_zero h)]
  refine mass_le τ ?_
  intro t e
  obtain ⟨b,e⟩ := Finset.mem_filter.mp e
  exact src.mpr ⟨(disk_iff.mp (Finset.mem_filter.mp b).1).1,(Finset.mem_filter.mp b).2,e⟩

theorem point_low (a : 0 < w) (v : x ∈ V) (d : x ∉ blocked V w K τ)
    (u : y ∈ disk V x w) : τ y < K := by
  refine lt_of_le_of_lt ?_ (passes a v d u)
  by_cases p : 0 < τ y
  · exact mass_one _ (src.mpr ⟨(disk_iff.mp u).1,rfl,p⟩)
  exact (not_lt.mp p).trans (Nat.zero_le _)

def parcel (V : Finset Site) (w : ℕ) (t : Site) := V.filter fun x => tile w x = t

theorem value_eq (V : Finset Site) (w : ℕ) (τ : Site → ℕ) (p : Site) :
    mass τ (sourceAt V w τ p) = mass τ (parcel V w p) := by
  have q : sourceAt V w τ p = (parcel V w p).filter fun x => 0 < τ x := by
    ext; simp only [src,parcel,Finset.mem_filter,and_assoc]
  rw [q,mass,mass]
  exact Finset.sum_filter_of_ne fun _ _ e => Nat.pos_of_ne_zero e

variable {τ' : Site → ℕ}

theorem update_full (q : 0 < w) (p : 0 < K)
    (j : ∀ x ∈ V, 0 < τ x → b ≤ ρ x)
    (a : Complete V (large V w) (full V w K τ) ρ b l z I B)
    (d : ∀ x ∈ V, τ' x = if x ∈ I then 0 else τ x) :
    full V w K τ' = full V w K τ \ B := by
  ext t
  simp only [Finset.mem_sdiff,full,Finset.mem_filter,value_eq]
  have hit (_tH : t ∈ full V w K τ) (y : Site) (u : y ∈ parcel V w t) :
      y ∈ large V w t := by
    obtain ⟨m,rfl⟩ := Finset.mem_filter.mp u
    exact within_tile q (by simp [rad]) m
  constructor
  · rintro ⟨v,c⟩
    have e : K ≤ mass τ (parcel V w t) := by
      refine c.trans (Finset.sum_le_sum fun y u => ?_)
      rw [d _ (Finset.mem_filter.mp u).1]
      split <;> simp
    refine ⟨⟨v,e⟩,?_⟩
    intro k
    have cut : mass τ' (parcel V w t) = 0 := by
      refine Finset.sum_eq_zero fun y u => ?_
      have t' : y ∈ V := (Finset.mem_filter.mp u).1
      rw [d y t']
      by_cases f : 0 < τ y
      · have g := body_right (V := V) (I := I) k (hit (a.chosen k) y u)
        exact ite_eq_left (a.seeds _ t' (j y t' f) _ g (by simp [rad]))
      simp [Nat.eq_zero_of_not_pos f]
    omega
  rintro ⟨⟨v,c⟩,e⟩
  have tH : t ∈ full V w K τ := Finset.mem_filter.mpr ⟨v,by rwa [value_eq]⟩
  refine ⟨v,c.trans (Finset.sum_le_sum fun y u => ?_)⟩
  have n : y ∉ I := fun u' => e (a.tiles _ tH _ (a.core u') (hit tH y u))
  rw [d y (Finset.mem_filter.mp u).1,ite_eq_right n]

end Garden
end Renewal
end Account
end Room
end Trace
end Toth
