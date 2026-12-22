module

public import Toth.Continue

/-! Sum all possible repair locations, including equal intermediate ledgers from distinct locations. -/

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


def Meets (D : Finset Site) (C : Set Site)
    (want : Finset Point → (Point → Point ⊕ Point) → Prop) (R : Log) :=
  want (keys R) (mapOf D C R)

def outcome (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I)
    (want : Finset Point → (Point → Point ⊕ Point) → Prop) :=
  {ω | Meets D C want (data s D C c ω)}

theorem outcome_meas : MeasurableSet (outcome s D C c want) :=
  (Set.to_countable {R | Meets D C want R}).measurableSet.preimage (data_meas s D C c)

def Finish (s : ℝ) (D A : Finset Site) (C : Set Site) (c : Site → I)
    (J : Finset Edge) (keep : Finset Point → Point → Bool) (K : ℝ≥0∞) (d : ℕ)
    (U : Set Sample) (R : Log) :=
  ∀ v : I → Bool, (∀ z, ¬Target.affected A c z → keep (keys R) z = v (unit c z)) →
    ∃ G, Longer s D C c J (Target.mask A c v) G K d ∧
      ∀ ξ ∈ U, data s D C c ξ = R → ξ ∈ G 0

variable {B : Type*} [Fintype B] {U : Finset Site → Set Sample}
  {shapes : Finset Point → Point → B → Finset Site}

def Coverable (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I)
    (J : Finset Edge) (a b : Point) (keep : Finset Point → Point → Bool) (K : ℝ≥0∞)
    (d n : ℕ) [NeZero n] (want : Finset Point → (Point → Point ⊕ Point) → Prop)
    (shapes : Finset Point → Point → B → Finset Site) (U : Finset Site → Set Sample) :=
  ∀ A ξ, ξ ∈ U A →
    let R := data s D C c ξ
    ContinueAt D A C c a b keep d n want R ∧
    Finish s D A C c J keep K d (U A) R ∧
    ∀ x, Target.affected A c x → ∃ i, shapes (keys R) x i = A

def factorOf (N n d : ℕ) (K : ℝ≥0∞) : ℝ≥0∞ :=
  ((N * (n+1)^d : ℕ) : ℝ≥0∞) * K^d

theorem Coverable.total (h : Coverable s D C c J a b keep K d n want shapes U)
    (k : 1 ≤ K) (f : Available s J ω) :
    (∑' R : Finset Site × Log, portionOf s D C c J ω (U R.1) R.2) ≤
      factorOf (Fintype.card B) n d K * ∑' T, portionOf s D C c J ω (outcome s D C c want) T := by
  unfold factorOf
  rw [mul_assoc,show n+1 = Fintype.card (Fin n)+1 by simp]
  refine account (s := s) (D := D) (C := C) (c := c) (a := a) (b := b) (O := Fin n)
    (keep := fun T => keep (keys T)) (shapes := fun T => shapes (keys T))
    (W := fun T => sockets D C d (keys T))
    (allow := fun T A => allowed c n (outsideKeys c A (keys T)))
    (idOf := fun T A => labelOf c n (outsideKeys c A (keys T))) (d := d)
    (fun _ t => realized_part t) ?_ (fun _ _ => sockets_le ..)
  rintro ⟨A,R⟩ t
  obtain ⟨ξ,u,rfl⟩ := section_exists t
  let R := data s D C c ξ
  obtain ⟨⟨L,g,z,v,e,l,j,y,w,r,α,o⟩,i,p⟩ := h A _ u
  obtain ⟨G,hg,b₁⟩ := i v e
  have ub : portionOf s D C c J ω (U A) R ≤ portionOf s D C c J ω (G 0) R :=
    measure_mono fun _ a => ⟨b₁ _ a.1 a.2,a.2⟩
  have st : portionOf s D C c J ω (G 0) R ≠ 0 := fun z => t (nonpos_iff_eq_zero.mp (ub.trans z.le))
  obtain ⟨T,b,hg,cost⟩ := hg.pay f k (Target.hidden A c v) st l j y o r
  have eT : Meets D C want T := by rw [Meets,b.domains,hg];exact w
  have q : phase s D C c J ω T ≤ portionOf s D C c J ω (outcome s D C c want) T :=
    measure_mono fun _ a => ⟨show Meets D C want _ from Eq.mpr (congrArg (Meets D C want) a) eT,a⟩
  refine ⟨T,?_⟩
  dsimp only
  rw [b.domains]
  exact ⟨α,b,p,ub.trans (cost.trans (mul_le_mul_of_nonneg_left q bot_le))⟩


theorem Coverable.bound (h : Coverable s D C c J a b keep K d n want shapes U)
    (k : 1 ≤ K) (m : ∀ A, MeasurableSet (U A)) :
    (∑' A, law s (U A)) ≤ factorOf (Fintype.card B) n d K * law s (outcome s D C c want) := by
  have t := data_meas s D C c
  have h₁ : ∀ A, Measurable (fun ω => ∑' R, sectionMass s (data s D C c) J ω (U A) R) :=
    fun A => Measurable.tsum (section_meas t (m A) s J)
  have h₂ : Measurable (fun ω => ∑' T,
      sectionMass s (data s D C c) J ω (outcome s D C c want) T) :=
    Measurable.tsum (section_meas t outcome_meas s J)
  simp_rw [fun A => section_sum t (m A) s J]
  rw [← lintegral_tsum (fun A => (h₁ A).aemeasurable),section_sum t outcome_meas s J,
    ← lintegral_const_mul _ h₂]
  apply lintegral_mono_ae
  filter_upwards [distributes s J] with ω f
  have a := h.total k f
  rw [tsum_prod (f := fun A => portionOf s D C c J ω (U A))] at a
  exact a


end Account
end Room
end Trace
end Toth
