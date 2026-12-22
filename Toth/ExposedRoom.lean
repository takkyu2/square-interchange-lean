module

public import Toth.WallLoad

/-! Every visible room passes the ordinary comparison tests once its local exterior clocks are capped. -/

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

def vicinityOf (L : Lattice k D) (σ : Site → Fin (k+1)) (f : Site → I) (g : Gauge) (p : Site) :=
  campus (Scores L σ f) (name L σ) (room L σ p) g.m

theorem member_near (e : Injective f) (a : p ∈ L.labels) (j : A ∈ vicinityOf L σ f g p) :
    ∃ q ∈ L.labels, A = room L σ q ∧ rad p q ≤ 100*g.m^1600 := by
  obtain ⟨w,u⟩ := neighbour.mp j
  obtain ⟨q,t,rfl⟩ := (label_used e).mp w
  rw [spacing,name_of a,name_of t] at u
  exact ⟨_,t,rfl,u⟩

def localKeys (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ) (p : Site) :=
  (disk L.labels p (100*g.m^1600)).biUnion fun q => outside s D (room L σ q)

def LocalCap (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ) (N : ℕ)
    (ω : Sample) (p : Site) := KeyEdit.short (localKeys L σ g s p) N ω

theorem local_quiet (u : LocalCap L σ g s N ω p) (j : q ∈ L.labels)
    (t : rad p q ≤ 100*g.m^1600) : Quiet s D (room L σ q) N ω :=
  fun _ h => u _ (Finset.mem_biUnion.mpr ⟨_,disk_iff.mpr ⟨j,t⟩,h⟩)

theorem inside_disk (a : Garden.Regular g) (t : rad p q ≤ 100*g.m^1600)
    (j : x ∈ disk V q 1) : x ∈ disk V p g.w := by
  have d := a.width
  obtain ⟨e,r⟩ := disk_iff.mp j
  exact disk_iff.mpr ⟨e,(separation_triangle p q x).trans ((Nat.add_le_add t r).trans (by omega))⟩

theorem unblocked (v : p ∉ hidden L σ g s ω) :
    p ∉ Garden.blocked L.labels g.w g.K (danger g (information L σ g s ω)) :=
  fun r => v (Finset.mem_union_right _ r)

theorem ticks_test (j : p ∈ L.labels) (v : p ∉ hidden L σ g s ω) (a : Garden.Regular g)
    (u : q ∈ disk L.labels p g.w) :
    Separated s (room L σ q) ω (extreme g.m) ∧
      (information L σ g s ω).count q ≤ g.m^2900 := by
  have d := point_low a.W j (unblocked v) u
  refine ⟨by_contra (fun n => d.not_ge (danger_bad (f := information L σ g s ω) n g)),?_⟩
  by_contra! b
  rw [danger,extra,ite_eq_left b] at d
  omega

theorem dangerous {τ : Site → ℕ} {m : ℕ} (a : Garden.Regular g)
    (j : p ∈ L.labels) (d : p ∉ Garden.blocked L.labels g.w g.K τ)
    (u : ∀ A ∈ Z, ∃ q ∈ L.labels, A = room L σ q ∧ rad p q ≤ 100*g.m^1600 ∧
      ∃ x ∈ disk L.labels q 1, m ≤ τ x) :
    m*Z.card ≤ 81*g.K := by
  let F := (disk L.labels p g.w).filter fun x => m ≤ τ x
  have b : m*F.card ≤ 9*g.K := by
    refine le_trans ?_ ((mass_le τ (Finset.filter_subset (fun x => m ≤ τ x) _)).trans (low a.W j d))
    rw [mul_comm,← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun _ v => (Finset.mem_filter.mp v).2
  have w : Z ⊆ (F.biUnion fun x => disk L.labels x 1).image (room L σ) := by
    intro A h
    obtain ⟨q,t,rfl,z,x,e,l⟩ := u A h
    refine Finset.mem_image.mpr ⟨q,Finset.mem_biUnion.mpr
      ⟨x,Finset.mem_filter.mpr ⟨inside_disk a z e,l⟩,disk_iff.mpr ⟨t,?_⟩⟩,rfl⟩
    rw [rad,separation_comm]
    exact (disk_iff.mp e).2
  have r : Z.card ≤ F.card*9 := by
    refine (Finset.card_le_card w).trans (Finset.card_image_le.trans
      ((Finset.card_biUnion_le ..).trans ?_))
    rw [← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun _ _ => disk_size ..
  rw [show 81*g.K = 9*g.K*9 by ring]
  exact (Nat.mul_le_mul_left _ r).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ b)

theorem fails (a : p ∈ L.labels) (u : Quiet s D (room L σ p) N ω)
    (v : exteriorLoad s k N + 9*R < loadAt s ω (room L σ p)) (g : Gauge) :
    ∃ x ∈ disk L.labels p 1, R < (information L σ g s ω).count x := by
  by_contra! e
  exact v.not_ge (small_load a u e)

theorem sparse_test (e : Injective f) (a : p ∈ L.labels) (v : p ∉ hidden L σ g s ω)
    (b : LocalCap L σ g s N ω p) (j : FitsGauge g s k N) :
    Test s (vicinityOf L σ f g p) k g.m ω := by
  let Z := vicinityOf L σ f g p
  have q := j.toRegular
  constructor
  · intro A h
    obtain ⟨r,t,rfl,l⟩ := member_near e a h
    exact (ticks_test a v q (inside_disk q l (disk_self t 1))).1
  · intro A h
    obtain ⟨r,t,rfl,l⟩ := member_near e a h
    exact (small_load (g := g) t (local_quiet b t l)
      (fun _ d => (ticks_test a v q (inside_disk q l d)).2)).trans j.limit
  have r : 1*(Z \ light s Z k ω).card ≤ 81*g.K := by
    refine dangerous (σ := σ) q a (unblocked v) ?_
    intro A h
    obtain ⟨w,y⟩ := Finset.mem_sdiff.mp h
    obtain ⟨r,t,rfl,l⟩ := member_near e a w
    have o := lt_of_not_ge fun c => y (Finset.mem_filter.mpr ⟨w,c⟩)
    obtain ⟨x,u,d⟩ := fails t (local_quiet b t l) (j.small.trans_lt o) g
    refine ⟨r,t,rfl,l,x,u,?_⟩
    rw [danger,ite_eq_left d.le]
    exact Nat.le_add_right _ _
  have μ : g.m^20 * (heavy s Z g.m ω).card ≤ 81*g.K := by
    refine dangerous (σ := σ) q a (unblocked v) ?_
    intro A h
    obtain ⟨w,y⟩ := Finset.mem_filter.mp h
    obtain ⟨r,t,rfl,l⟩ := member_near e a w
    obtain ⟨x,u,d⟩ := fails t (local_quiet b t l) (j.many.trans_lt y) g
    refine ⟨r,t,rfl,l,x,u,?_⟩
    rw [danger,extra,ite_eq_left d]
    omega
  change 16*(Z \ light s Z k ω).card + 12*g.m^20*(heavy s Z g.m ω).card ≤ _
  rw [mul_assoc 12]
  have := j.volume
  omega

theorem qualifies (e : Injective f) (a : p ∈ L.labels) (v : p ∉ hidden L σ g s ω)
    (b : LocalCap L σ g s N ω p) (j : FitsGauge g s k N)
    (r : footprint (vicinityOf L σ f g p) ⊆ J) :
    Licensed s (Scores L σ f) (scan s (Scores L σ f) (extreme g.m) ω) (name L σ) J k g.m
      (room L σ p) := by
  refine ⟨r,ω,rfl,sparse_test e a v b j,
    basic a v (local_quiet b a (by simp [rad])) j⟩

def totalKeys (g : Gauge) (s : ℝ) (k : ℕ) :=
  (2*(100*g.m^1600)+1)^2 * (pieces s * (4*(28*k+1)))

theorem local_size (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ) (p : Site) :
    (localKeys L σ g s p).card ≤ totalKeys g s k := by
  let F := disk L.labels p (100*g.m^1600)
  refine (Finset.card_biUnion_le ..).trans (le_trans
    (b := F.card * (pieces s*(4*(28*k+1)))) ?_ (Nat.mul_le_mul_right _ (disk_size ..)))
  rw [← smul_eq_mul F.card,← Finset.sum_const]
  exact Finset.sum_le_sum fun x _ =>
    (external_card ..).trans (Nat.mul_le_mul_left _ (wall_size ..))

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
