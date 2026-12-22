module

public import Toth.Debits
public import Toth.Transverse

/-! Charge a failed ordinary crossing using only its local rarity, the affected shape and its outlets. -/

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

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D A : Finset Site} {C : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d : ℕ} {K : ℝ≥0∞}


open Ear
variable {n : ℕ} [NeZero n] {b a : Point} {keep : Finset Point → Point → Bool}
  {want : Finset Point → (Point → Point ⊕ Point) → Prop}
  {J : Finset Edge} {G : Finset Site → ℕ → Set Sample} {v : I → Bool}


open Cue Shell

variable {M F : Finset Site} {E U : Set Sample} {r : ℕ} {β : ℝ}

def RewriteAt (s : ℝ) (D A M : Finset Site) (C : Set Site) (c : Site → I)
    (a b : Point) (keep : Finset Point → Point → Bool) (d n : ℕ) [NeZero n]
    (want : Finset Point → (Point → Point ⊕ Point) → Prop) (U : Set Sample)
    (β : ℝ) (r : ℕ) (ω ζ : Sample) :=
  let ξ := replace (core M) ω ζ
  ∃ (P Q : Route) (v : I → Bool) (e : List Point) (sw : Bool) (N m l : ℕ) (F : Finset Site),
    Starts s ξ D C c a P ∧ Starts s ξ D C c b Q ∧ a ≠ b ∧ Whole D A c ∧
    Thin (unit c) v P.letters e ∧
    ¬Contact (unit c) (P.letters.filter (lit (unit c) v)) (Q.letters.filter (lit (unit c) v)) ∧
    ¬Free (Target.affected A c) e ∧ ¬Free (Target.affected A c) Q.letters ∧
    BoundedKeys s ξ D C c v n ∧ (Target.outlets s ξ A D C).card ≤ d ∧
    (∀ η g, Silent s A ξ η → Ends g P Q sw →
      (∃ x e, Expose (unit c) (keep (keys (data s D C c η))) (.inl a) (.inl b) g x e ∧
        Target.affected A c x) → want (keys (data s D C c η)) g) ∧
    Credit (windows s M ω) β N ∧ Bound s (core M \ core A) m ξ ∧
    (1+(core M).card)*m+r ≤ N ∧ Short A l ∧ Deep A F C ∧ 2 ≤ F.card ∧ 4*l*3 ≤ r ∧
    ∀ X Y : Bool → Point, Requests s ξ A C X Y → ∀ η,
      Met s ξ η A M C X Y r → Seats s D A C c v keep η (X false) ∧ η ∈ U

def rewriteCost (s : ℝ) (M : Finset Site) (β : ℝ) (r : ℕ) (k : ℝ≥0∞) :=
  k * rewriteFee s M β r

theorem rewrite_charge {k : ℝ≥0∞}
    (h : MeasurableSet E) (j : MeasurableSet U) (i : incident A ⊆ core M)
    (p : ∀ ω, fiber s (core A) E ω ≤ k * law s (emptyClock s (core A)))
    (t : ∀ ω ζ, replace (core M) ω ζ ∈ E → RewriteAt s D A M C c a b keep d n want U β r ω ζ) :
    law s E ≤ rewriteCost s M β r k * law s (U ∩ resumeAt s D A C c a b keep d n want) := by
  have v := j.inter (resume_meas (s := s) (D := D) (A := A) (C := C)
    (c := c) (a := a) (b := b) (keep := keep) (d := d) (n := n) (want := want))
  rw [fiber_sum h s (core M),fiber_sum v s (core M),
    ← lintegral_const_mul _ (fiber_meas v s (core M))]
  apply lintegral_mono_ae
  filter_upwards [fair s M] with ω z
  rw [rewriteCost,mul_assoc]
  apply cleared_bound (I := Bool) z i (h.preimage (given_meas measurable_id _ _))
  · intro ξ
    have sub : core A ⊆ core M := (Finset.filter_subset ..).trans i
    let X := {ζ | replace (core M) ω ζ ∈ E}
    have e : fiber s (core A) X ξ = fiber s (core A) E (replace (core M) ω ξ) := by
      apply congrArg (law s)
      ext η
      have f : replace (core M) ω (replace (core A) ξ η) =
          replace (core A) (replace (core M) ω ξ) η := by
        funext j e
        by_cases m : e ∈ core A
        · simp [replace,m,sub m]
        simp [replace,m]
      simp [X,f]
    exact e.le.trans (p _)
  intro ζ q
  obtain ⟨P,Q,v,w,sw,N,m,l,F,u₁,u₂,ne,whole,y,m₀,m₁,m₂,vis,hout,hg,g,f,ok,l',e,o,b₀,step⟩ := t _ ζ q
  obtain ⟨X,Y,hX,k⟩ := resume (keep := keep) u₁ u₂ ne whole y m₀ m₁ m₂ vis hout hg
  refine ⟨C,F,N,m,l,X true,(X false).1,X,Y,g,f,ok,l',e,by simpa using o,hX,
    by simpa using b₀,hX.key _,(mem_gates.mp (hX.key _)).inside,?_⟩
  intro η met a
  have r' := step X Y hX _ met
  exact ⟨r'.2,k _ _ _ met a r'.1⟩


variable {B : Type*} [Fintype B] {shapes : Finset Point → Point → B → Finset Site}
  {X : Set Sample} {k : ℝ≥0∞}

def Batch (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I)
    (J : Finset Edge) (a b : Point) (keep : Finset Point → Point → Bool)
    (d n : ℕ) [NeZero n] (want : Finset Point → (Point → Point ⊕ Point) → Prop)
    (shapes : Finset Point → Point → B → Finset Site) (K k : ℝ≥0∞) (X : Set Sample) :=
  ∃ (U : Finset Site → Set Sample) (L : Finset Site → Finset (Finset Site))
    (E : Finset Site → Finset Site → Set Sample),
  X ⊆ ⋃ A, ⋃ M ∈ L A, E A M ∧ 1 ≤ K ∧
  ∀ A, MeasurableSet (U A) ∧
    (∀ ξ ∈ U A,
      let R := data s D C c ξ
      Finish s D A C c J keep K d (U A) R ∧
      ∀ x, Target.affected A c x → ∃ i, shapes (keys R) x i = A) ∧
    ∃ (r : ℕ) (β : ℝ) (z : Finset Site → ℝ≥0∞), (∑ M ∈ L A, rewriteCost s M β r (z M)) ≤ k ∧
      ∀ M ∈ L A, MeasurableSet (E A M) ∧ incident A ⊆ core M ∧
      (∀ ω, fiber s (core A) (E A M) ω ≤ z M * law s (emptyClock s (core A))) ∧
      ∀ ω ζ, replace (core M) ω ζ ∈ E A M →
        RewriteAt s D A M C c a b keep d n want (U A) β r ω ζ

theorem Batch.bound (h : Batch s D C c J a b keep d n want shapes K k X) :
    law s X ≤ k * factorOf (Fintype.card B) n d K * law s (outcome s D C c want) := by
  obtain ⟨U,L,E,cover,k₀,v⟩ := h
  let Z (A) := U A ∩ resumeAt s D A C c a b keep d n want
  have z : Coverable s D C c J a b keep K d n want shapes Z := by
    intro A ξ u
    obtain ⟨t,g⟩ := (v A).2.1 ξ u.1
    refine ⟨u.2,?_,g⟩
    intro w i
    obtain ⟨G,y,r⟩ := t w i
    exact ⟨_,y,fun η m => r η m.1⟩
  have z' : ∀ A, MeasurableSet (Z A) := fun A => (v A).1.inter resume_meas
  rw [mul_assoc]
  refine ((measure_mono cover).trans (measure_iUnion_le ..)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (z.bound k₀ z') bot_le))
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro A
  obtain ⟨m,_,r,β,q,u,w⟩ := v A
  refine (measure_biUnion_finset_le ..).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right u bot_le))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun M e => ?_
  obtain ⟨j,i,p,t⟩ := w _ e
  exact rewrite_charge j m i p t


end Account
end Room
end Trace
end Toth
