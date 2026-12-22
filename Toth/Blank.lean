module

public import Toth.Wipe
public import Toth.Detour

/-! Blanking only the interior edges preserves every exterior itinerary and creates space for prescribed routes. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

namespace Cue

open Slots Slots.Cuts

variable {s : ℝ} {ω ξ : Sample} {A : Finset Site} {C : Set Site}
  {i n : ℕ} {p q : Point} {g : Pin} {t : Tick} {j : Option Pin}
open Named
variable {M : Finset Site} {ζ η : Sample}
open Filter MeasureTheory
open scoped ENNReal

variable {b : ℝ} {h d r : ℕ} {I : Type*} [Fintype I] {X Y : I → Point}

open Records.Given Account.Shell

variable {F : Finset Site} {x : Site} {m : ℕ} {J : Finset Edge}


def Cleared (s : ℝ) (A : Finset Site) (ω ξ : Sample) :=
  Across (core A) ω ξ ∧ ξ ∈ emptyClock s (core A)

def Deep (A F : Finset Site) (C : Set Site) :=
  F ⊆ A ∧ ∀ x ∈ F, x ∉ C ∧ ∀ e, adjacent x e → e ∈ core A

theorem Cleared.copy (u : incident A ⊆ core M) (k : Across (core A) ζ η)
    (l : η ∈ emptyClock s (core A)) (ω : Sample) :
    Cleared s A (replace (core M) ω ζ) (replace (core M) ω η) := by
  constructor
  · intro i e m
    by_cases a : e ∈ core M
    · simp [replace,a,k _ _ m]
    simp [replace,a]
  intro i m e g
  rw [← fixed_inside M ω η i e (u (Finset.filter_subset _ _ g))]
  exact l i m e g

theorem Cleared.untouched (k : Cleared s A ω ξ) : Silent s A ω ξ := by
  intro x m i _
  apply word_congr
  intro e h
  obtain ⟨x',d,a⟩ := incident_mem.mp h
  obtain rfl := Finset.mem_singleton.mp d
  apply k.1
  intro u
  obtain ⟨l,j⟩ := core_iff.mp u
  rcases a with rfl|rfl <;> contradiction

theorem Cleared.vacant (k : Cleared s A ω ξ) (d : Deep A F C) (a : x ∈ F) :
    Vacant s ξ C x := by
  obtain ⟨e,v⟩ := d.2 x a
  refine ⟨e,?_⟩
  intro i u t m l
  exact (Nat.not_lt_zero _ (show t.2 < 0 from (k.2 _ u _ (v _ l)) ▸ m))

theorem Cleared.count (k : Cleared s A ω ξ) (t : i < pieces s) (e : Edge) :
    (ξ i e).1 ≤ (ω i e).1 := by
  by_cases b : e ∈ core A
  · rw [k.2 _ t _ b];omega
  rw [k.1 _ _ b]

theorem Cleared.paper (k : Cleared s A ω (replace (core M) ξ ζ))
    (u : incident A ⊆ core M) (a : Credit (windows s M ξ) b n)
    (l : Bound s (core M \ core A) m ω) (h : (1+(core M).card)*m+r ≤ n) :
    Paper s ξ ζ A M b n ((1+(core M).card)*m) r := by
  refine ⟨u,a,small ?_,h⟩
  intro i u e q
  by_cases j : e ∈ core A
  · rw [k.2 i u _ j];omega
  exact (k.count u e).trans (l i u e (Finset.mem_sdiff.mpr ⟨q,j⟩))

omit [Fintype I] in
theorem Cleared.requests (k : Cleared s A ω ξ) (a : Requests s ω A C X Y) :
    Requests s ξ A C X Y :=
  ⟨fun i => (k.untouched.gates_eq C).le (a.key i),
    fun i => (k.untouched.gates_eq C).le (a.endKey i),a.inj,a.ends⟩

omit [Fintype I] in
theorem Cleared.meet (k : Cleared s A ω ξ) (u : incident A ⊆ core M)
    (t : Met s ξ ζ A M C X Y r) : Met s ω ζ A M C X Y r := by
  refine ⟨fun x q i e => (k.untouched _ q _ e).trans (t.silent _ q _ e),t.outputs,?_,?_⟩
  · exact fun i e h => (k.1 i e (fun l => h (u (Finset.filter_subset _ _ l)))).trans (t.fixed i e h)
  exact fun i h e => (t.counts i h e).trans (Nat.add_le_add_right (k.count h e) _)

def rewriteFee (s : ℝ) (M : Finset Site) (b : ℝ) (r : ℕ) :=
  (Named.value (Finset.univ : Finset (Block s × core M)) b)^r

theorem cleared_bound (a : Fair s ω M) (u : incident A ⊆ core M)
    {E G : Set Sample} (hE : MeasurableSet E) {k : ℝ≥0∞}
    (rare : ∀ ζ, fiber s (core A) E ζ ≤ k*law s (emptyClock s (core A)))
    (t : ∀ ζ ∈ E, ∃ C, ∃ F : Finset Site, ∃ n m d p x, ∃ X Y : I → Point,
      Credit (windows s M ω) b n ∧ Bound s (core M \ core A) m (replace (core M) ω ζ) ∧
      (1+(core M).card)*m+r ≤ n ∧ Short A d ∧ Deep A F C ∧ Fintype.card I ≤ F.card ∧
      Requests s (replace (core M) ω ζ) A C X Y ∧ 4*d*(Fintype.card I+1) ≤ r ∧
      p ∈ gates s (replace (core M) ω ζ) A C ∧ x ∈ A ∧
      ∀ η, Met s (replace (core M) ω ζ) (replace (core M) ω η) A M C X Y r →
        Visits s (replace (core M) ω η) A C p x → η ∈ G) :
    law s E ≤ k * (rewriteFee s M b r * law s G) := by
  refine (Records.Given.erase hE (empty_meas ..) (empty_local s (core A)) rare).trans
    (mul_le_mul_of_nonneg_left (through_bound (I := I) (b := b) (r := r) a ?_) bot_le)
  refine ae_of_all _ fun ξ e => ?_
  obtain ⟨ζ,m,w⟩ := original e
  obtain ⟨C,F,n,h,d,p,x,X,Y,c,z,l,i,v,j,y,q,m',z',g⟩ := t ζ m
  have cd := Cleared.copy u w e.1 ω
  exact ⟨_,_,_,_,_,_,_,_,_,_,cd.paper u c z l,i,v.1,fun _ f => cd.vacant v f,j,
    cd.requests y,q,(cd.untouched.gates_eq C).le m',z',fun η b => g η (cd.meet u b)⟩

theorem excess {E : Set Sample} {t a : ℝ} (ha : 0 ≤ a) (x : E ⊆ busy s J t)
    (ζ : Sample) :
    fiber s J E ζ ≤ wipeCost s J a t * law s (emptyClock s J) := by
  refine le_trans (measure_mono ?_) (wipe_ratio s J t ha)
  intro ξ h
  have e := busy_local s J t (replace J ζ ξ) ξ (fun _ _ v => by simp [replace,v])
  exact Eq.mp e (x h)


end Cue
end Room
end Trace
end Toth
