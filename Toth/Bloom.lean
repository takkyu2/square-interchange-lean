module

public import Toth.Branching

/-! A closed repair region can be chosen around any one hidden label, with no priority rule. -/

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

variable {S : Finset Site}

structure Candidate (V : Finset Site) (T : Site → Finset Site) (H : Finset Site)
    (ρ : Site → ℕ) (b l : ℕ) (z : Site) (I B : Finset Site) : Prop where
  sub : I ⊆ V
  chosen : B ⊆ H
  connected : Joined V T I B z
  area : Controlled V ρ b l I

structure Complete (V : Finset Site) (T : Site → Finset Site) (H : Finset Site)
    (ρ : Site → ℕ) (b l : ℕ) (z : Site) (I B : Finset Site) : Prop extends
    Candidate V T H ρ b l z I B where
  seeds : ∀ x ∈ V, b ≤ ρ x → ∀ y ∈ body V T I B, rad x y ≤ 8 → x ∈ I
  tiles : ∀ x ∈ H, ∀ y ∈ body V T I B, y ∈ T x → x ∈ B
  rim : l * mass ρ (grow V I 32 \ I) ≤ mass ρ I

def shadow (V : Finset Site) (T : Site → Finset Site) (H S : Finset Site) :=
  grow V S 8 ∪ H.biUnion T

theorem find_first (q : 0 < l) (e : S ⊆ V) (p : ∀ x ∈ S, b ≤ ρ x)
    (a : z ∈ shadow V T H S) : ∃ I B, Candidate V T H ρ b l z I B := by
  rcases Finset.mem_union.mp a with t|t
  · obtain ⟨x,d,f⟩ := Finset.mem_biUnion.mp t
    exact ⟨{x},∅,Finset.singleton_subset_iff.mpr (e d),Finset.empty_subset _,
      one_small f _,(start V ρ b l).seed q (p x d)⟩
  obtain ⟨x,d,f⟩ := Finset.mem_biUnion.mp t
  exact ⟨∅,{x},Finset.empty_subset _,Finset.singleton_subset_iff.mpr d,
    one_big f _,start V ρ b l⟩

theorem close (g : Field V) (d₀ : ∀ x ∈ H, T x ⊆ V) (q : 0 < l) (e : S ⊆ V) (p : ∀ x ∈ S, b ≤ ρ x)
    (a : z ∈ shadow V T H S) : ∃ I B, Complete V T H ρ b l z I B := by
  let G := (V.powerset ×ˢ H.powerset).filter fun u => Candidate V T H ρ b l z u.1 u.2
  have inG {I B} : Candidate V T H ρ b l z I B → (I,B) ∈ G := fun c =>
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr c.sub,
      Finset.mem_powerset.mpr c.chosen⟩,c⟩
  obtain ⟨I₀,B₀,u⟩ := find_first q e p a
  obtain ⟨⟨I,B⟩,t,v⟩ := G.exists_max_image (fun r => r.1.card + r.2.card) ⟨_,inG u⟩
  have c : Candidate V T H ρ b l z I B := (Finset.mem_filter.mp t).2
  refine ⟨I,B,c,?_,?_,?_⟩
  · intro x j m y l' d
    by_contra h
    have yV : y ∈ V := body_le (fun _ i => d₀ _ (c.chosen i)) l'
    have w := v _ (inG (I := insert x I) (B := B)
      ⟨Finset.insert_subset j c.sub,c.chosen,c.connected.small l' (disk_iff.mpr ⟨yV,d⟩),
        c.area.seed q m⟩)
    simp [Finset.card_insert_of_notMem h] at w
  · intro x j y l' d
    by_contra h
    have w := v _ (inG (I := I) (B := insert x B)
      ⟨c.sub,Finset.insert_subset j c.chosen,c.connected.big l' d,c.area⟩)
    simp [Finset.card_insert_of_notMem h] at w
  by_contra! h
  have w := v _ (inG (I := grow V I 32) (B := B)
    ⟨grow_le,c.chosen,c.connected.expand g c.sub _,c.area.expand q c.sub h⟩)
  have k := Finset.eq_of_subset_of_card_le (centre c.sub 32) (Nat.le_of_add_le_add_right w)
  rw [← k] at h
  simp [mass] at h

def inside (V : Finset Site) (ρ : Site → ℕ) (b : ℕ) := V.filter fun x => b ≤ ρ x

variable {R : Site → Finset Site}

structure Funded (V : Finset Site) (T R : Site → Finset Site) (H : Finset Site)
    (ρ : Site → ℕ) (b k : ℕ) : Prop where
  valid : ∀ j ∈ H, T j ⊆ V
  sits : ∀ j ∈ H, R j ⊆ T j
  high : ∀ j ∈ H, ∀ x ∈ R j, b ≤ ρ x
  credit : ∀ j ∈ H, k ≤ mass ρ (R j)
  disjoint : (H : Set Site).PairwiseDisjoint R

theorem Complete.contains (a : Complete V T H ρ b l z I B) (g : Funded V T R H ρ b k)
    (w : x ∈ B) : R x ⊆ I := by
  intro y h
  have t := a.chosen w
  have u := g.sits _ t h
  exact a.seeds y (g.valid _ t u) (g.high _ t _ h) y (body_right w u) (by simp [rad])

theorem Complete.balance (a : Complete V T H ρ b l z I B) (g : Funded V T R H ρ b k) :
    B.card * k ≤ mass ρ I := by
  have j : B.biUnion R ⊆ I := by
    intro y h
    obtain ⟨x,u,v⟩ := Finset.mem_biUnion.mp h
    exact a.contains g u v
  have d : (B : Set Site).PairwiseDisjoint R :=
    fun _ u _ v => g.disjoint (a.chosen u) (a.chosen v)
  refine le_trans ?_ (mass_le ρ j)
  rw [mass,Finset.sum_biUnion d,← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun x h => g.credit _ (a.chosen h)

theorem Complete.enough (a : Complete V T H ρ b l z I B) (g : Funded V T R H ρ b k)
    (h : b ≤ k) (src : z ∈ shadow V T H (inside V ρ b)) : b ≤ mass ρ I := by
  rcases Finset.mem_union.mp src with p|p
  · obtain ⟨x,t,y⟩ := Finset.mem_biUnion.mp p
    obtain ⟨u,j⟩ := Finset.mem_filter.mp t
    exact j.trans (mass_one ρ (a.seeds _ u j _ a.connected.here (disk_iff.mp y).2))
  obtain ⟨x,t,q⟩ := Finset.mem_biUnion.mp p
  have e := a.tiles _ t _ a.connected.here q
  exact h.trans ((Nat.le_mul_of_pos_left k (Finset.card_pos.mpr ⟨_,e⟩)).trans (a.balance g))


theorem Complete.rest (a : Complete V T H ρ b l z I B) (e : S ⊆ inside V ρ b) :
    shadow V T (H \ B) (S \ I) = shadow V T H S \ body V T I B := by
  ext y
  simp only [shadow,grow,Finset.mem_sdiff,Finset.mem_union,Finset.mem_biUnion,body]
  constructor
  · rintro (⟨x,⟨t,u⟩,j⟩|⟨x,⟨t,u⟩,j⟩)
    · have h := Finset.mem_filter.mp (e t)
      exact ⟨.inl ⟨_,t,j⟩,fun v => u (a.seeds x h.1 h.2 y (by
        simpa only [body,grow,Finset.mem_union,Finset.mem_biUnion] using v) (disk_iff.mp j).2)⟩
    exact ⟨.inr ⟨_,t,j⟩,fun v => u (a.tiles x t y (by
      simpa only [body,grow,Finset.mem_union,Finset.mem_biUnion] using v) j)⟩
  rintro ⟨(⟨x,t,j⟩|⟨x,t,j⟩),u⟩
  · exact .inl ⟨_,⟨t,fun d => u (.inl ⟨_,d,j⟩)⟩,j⟩
  exact .inr ⟨_,⟨t,fun d => u (.inr ⟨_,d,j⟩)⟩,j⟩

theorem Complete.area_bound (a : Complete V T H ρ b l z I B) (h : 0 < l) :
    b * (grow V I 32).card ≤ 102400*l^2 * mass ρ I := by
  refine (a.area 32).trans (Nat.mul_le_mul_right _ ?_)
  rw [show 102400*l^2 = (320*l)^2 by ring]
  exact Nat.pow_le_pow_left (by omega) _

theorem Complete.core (a : Complete V T H ρ b l z I B) : I ⊆ body V T I B :=
  (centre a.sub _).trans Finset.subset_union_left

theorem Complete.shelter (a : Complete V T H ρ b l z I B) (i : x ∈ V)
    (t : x ∉ I) (q : y ∈ body V T I B) (m : rad x y ≤ 8) : ρ x < b :=
  lt_of_not_ge fun p => t (a.seeds _ i p _ q m)

end Garden
end Renewal
end Account
end Room
end Trace
end Toth
