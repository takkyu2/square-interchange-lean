module

public import Toth.Rare

/-! Polynomial gap control at a target from an exponential bound for wider crowded intervals. -/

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

open Real Filter

variable {s : ℝ} {D A B : Finset Site} {ω ζ ξ η : Sample} {X : Finset Edge}
  {C : Set Site} {H W : Group} {p v : Score} {k : ℝ≥0∞} {d b : ℕ}

open Toth.Change Shell

variable {i j h N m n b d : ℕ} {I J : Set U} {q a a' : ℝ} {E : Finset Edge}
  {R B₀ U₀ X₀ : ℝ} {G : Group} {c : Layer} {S : Set Sample}

variable {x y w L : ℝ} {o : Bool}


variable {t : ℕ} {M : ℕ → Group} {δ : ℝ}

structure Shelter (s : ℝ) (W : Group) (C : Set Site) (M : ℕ → Group) (E : Finset Edge)
    (i N t : ℕ) (w δ : ℝ) (v : Score) (S : Set Sample) : Prop where
  near : E ⊆ footprint (M 0)
  padded : ∀ r < t, Padded W (M r) (M (r+1))
  disjoint : Separate W
  limit : w ≤ 1/2
  count : 1 ≤ N
  mass : ∀ o x, Admissible x → Rare s v (S ∩ crowded (footprint (M t)) i t o x w) δ
  quiet : ∀ o x, Admissible x → ∀ᵐ ω ∂law s, v ω ≠ 0 → ω ∈ S →
    Quiet s W C i t M (band o x w) v ω ∧ (ticks (footprint (M t)) (ω i)).card ≤ N

theorem Shelter.thin (z : Shelter s W C M E i N t w δ v S) (mv : Measurable v)
    (ms : MeasurableSet S) (k : Admissible x) (hy : 0 < y) (l : 1 ≤ L)
    (j : 4*L*y*N + y ≤ w) (n : ℕ) (o : Bool) :
    Rare s v (S ∩ crowded E i n o x y) (δ+(t*2:ℝ)/L^n) := by
  let A := crowded (footprint (M t)) i t o x w
  let B := S ∩ crowded E i n o x y
  let T := B \ A
  have mm : MeasurableSet T := (ms.inter (crowded_meas ..)).diff (crowded_meas ..)
  have p := quiet_bound (s := s) (n := n) (o := o) (i := i) (C := C)
    k hy l z.count j z.limit z.disjoint mv (mv.indicator mm) z.padded z.near
  have u : 0 < L := zero_lt_one.trans_le l
  have h : Rare s v T ((t*2:ℝ)/L^n) := by
    apply rare_scaled (a := L^n) (y := t*2) mm (by positivity) (by positivity)
    · rw [ENNReal.ofReal_pow u.le,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
        ENNReal.ofReal_ofNat,mul_assoc (t:ℝ≥0∞)]
      apply p
      filter_upwards [z.quiet o x k] with ω a h
      have e : ω ∈ T := Set.mem_of_indicator_ne_zero h
      rw [Set.indicator_of_mem e] at h ⊢
      exact ⟨le_rfl,e.1.2,lt_of_not_ge e.2,a h e.1.1⟩
    rw [mul_div_cancel₀ _ (by positivity)]
  refine ((z.mass o x k).union h mv).sub ?_
  intro ω e
  by_cases u : ω ∈ A
  · exact .inl ⟨e.1,u⟩
  exact .inr ⟨e,u⟩

def gapCost (m t : ℕ) (L δ : ℝ) :=
  2*(δ+(t*2:ℝ)/L) + 2*(m*(δ+(t*2:ℝ)/L^2))

theorem Shelter.gaps (z : Shelter s W C M E i N t w δ v S) (mv : Measurable v)
    (ms : MeasurableSet S) (ha : 0 < a) (l : 1 ≤ L) (e : 1 ≤ m*a)
    (j : 4*L*(3*a)*N + 3*a ≤ w) :
    Rare s v (S ∩ {ω | ¬ Gapped E a (ω i)}) (gapCost m t L δ) := by
  let D := fun o => S ∩ crowded E i 1 o 0 (3*a)
  let F (o : Bool) (n : Fin m) := S ∩ {ω | Admissible (n.val*a) ∧
    ω ∈ crowded E i 2 o (n.val*a) (3*a)}
  have nδ := (z.mass false 0 zero_admissible).1
  have a' := rare_univ (S := ⋃ o, D o) D mv
    (fun o => z.thin mv ms zero_admissible (by positivity) l j 1 o)
    (ae_of_all _ fun _ _ m => Set.mem_iUnion.mp m)
  have b' : ∀ o n, Rare s v (F o n) (δ+(t*2:ℝ)/L^2) := by
    intro o n
    by_cases k : Admissible (n.val*a)
    · exact (z.thin mv ms k (by positivity) l j 2 o).sub fun _ x => ⟨x.1,x.2.2⟩
    exact ((rare_null s v).raise (y := δ+(t*2:ℝ)/L^2) (by positivity)).sub
      (fun _ w => (k w.2.1).elim)
  have c' := rare_univ (S := ⋃ o, ⋃ n, F o n) (fun o => ⋃ n, F o n) mv
    (fun o => rare_univ (F o) mv (b' o) (ae_of_all _ fun _ _ k => Set.mem_iUnion.mp k))
    (ae_of_all _ fun _ _ k => Set.mem_iUnion.mp k)
  refine (a'.union c' mv).mono ?_ (by simp [gapCost])
  filter_upwards [internal_times s i] with ω f _ u
  rcases gap_split f e u.2 with ⟨o,k⟩|⟨o,n,m',g⟩
  · exact .inl (Set.mem_iUnion.mpr ⟨o,u.1,k⟩)
  exact .inr (Set.mem_iUnion.mpr ⟨o,Set.mem_iUnion.mpr ⟨n,u.1,m',g⟩⟩)


theorem shelter_cost (z : ∀ i < pieces s, Shelter s W C M E i N t w δ v S)
    (mv : Measurable v) (ms : MeasurableSet S) (ha : 0 < a) (l : 1 ≤ L)
    (e : 1 ≤ m*a) (j : 4*L*(3*a)*N + 3*a ≤ w) :
    Rare s v (S ∩ {ω | ¬ ∀ i < pieces s, Gapped E a (ω i)})
      (pieces s * gapCost m t L δ) := by
  have h := rare_cover (Finset.range (pieces s)) (fun i => S ∩ {ω | ¬ Gapped E a (ω i)})
    (S := S ∩ {ω | ¬ ∀ i < pieces s, Gapped E a (ω i)}) mv
    (fun i p => (z i (Finset.mem_range.mp p)).gaps mv ms ha l e j)
  rw [Finset.card_range] at h
  apply h
  filter_upwards with ω _ g
  have u := g.2
  simp only [Set.mem_ofPred_eq,not_forall] at u
  obtain ⟨i,b,c⟩ := u
  exact ⟨i,Finset.mem_range.mpr b,g.1,c⟩


end Renewal
end Account
end Room
end Trace
end Toth
