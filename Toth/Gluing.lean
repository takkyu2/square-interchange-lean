module

public import Toth.Tie

/-! Gluing at alternating windows. The constant is uniform once the one-switch and missed-switch prices are uniform. -/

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

namespace Tube

open Planar Grid

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

  {H : Set Site} {v : I → Bool} {V : Finset Point → I → Bool}
  {J : Finset Edge} {U : Set Sample} {e : List Point}

open Ear Seal

theorem regular (s : ℝ) (D : Finset Site) (A B : Set Site) :
    Tally.Regular (law s) (stream s D A B) := by
  refine ⟨fun i => ?_,focus ..⟩
  simp_rw [member]
  exact measurableSet_setOfPred.mpr (measurable_channel ..)

theorem pair_cost (a : Disjoint A C) (f : Forces D A B C E H)
    (net : Network (region D c)) (o : OpenPrice s D ∅ c J (maskOf c V) U K)
    {k : ℝ≥0∞}
    (r : Repairs s D ∅ c p q (bothTied D A B C E p q) k (blind s D A B C E H c V U p q)) :
    law s (U ∩ Tally.pair (stream s D A B) (stream s D C E) (p,q)) ≤
      k * law s (Tally.pair (stream s D A B) (stream s D C E) (p,q)) +
      K * law s (Tally.pair (stream s D A E) (stream s D C B) (p,q)) := by
  let X := U ∩ Tally.pair (stream s D A B) (stream s D C E) (p,q)
  let Z := blind s D A B C E H c V U p q
  have h : X ⊆ Z ∪ (X \ Z) := fun _ hx => or_iff_not_imp_left.mpr fun t => ⟨hx,t⟩
  have l := r.pay
  rw [all_tied] at l
  refine ((measure_mono h).trans (measure_union_le ..)).trans
    (add_le_add l (o.bound (a := p) (b := q) ?_))
  rintro ω ⟨⟨u,i,j⟩,n⟩
  obtain ⟨P,w,w₁,w₂⟩ := through (member.mp i) c
  obtain ⟨Q,t,t₁,t₂⟩ := through (member.mp j) c
  have m : p ≠ q := by
    intro e
    subst q
    exact Set.disjoint_left.mp a w₁ t₁
  obtain ⟨F,G,e⟩ := exchange_iff.mpr (by_contra fun z =>
    n (uncover net f w t w₁ w₂ t₁ t₂ u z))
  exact ⟨u,deliver w t m e fun _ y z _ =>
    ⟨member.mpr (arrive y w₁ (e.exits.1.symm ▸ t₂)),member.mpr (arrive z t₁ (e.exits.2.symm ▸ w₂))⟩⟩

def LocalExpenses (s : ℝ) (D : Finset Site) (A B C E H : Set Site) (k : ℝ) :=
  ∃ (I : Type) (c : Site → I) (V : Finset Point → I → Bool)
    (J : Finset Edge) (U : Set Sample),
    Network (region D c) ∧ OpenPrice s D ∅ c J (maskOf c V) U (ENNReal.ofReal k) ∧
    (law s).real Uᶜ ≤ 1/4 ∧
    ∀ p q, Repairs s D ∅ c p q (bothTied D A B C E p q) (ENNReal.ofReal (1/256))
      (blind s D A B C E H c V U p q)

/-- The pair measures can be compared after summing over entrances.
This allows changes to the names of retained wall ticks. -/
def JointExpenses (s : ℝ) (D : Finset Site) (A B C E H : Set Site) (k : ℝ) :=
  Disjoint A C → Forces D A B C E H →
  (∑' i, law s (Tally.pair (stream s D A B) (stream s D C E) i)) ≤
    ENNReal.ofReal k * ∑' i, law s (Tally.pair (stream s D A E) (stream s D C B) i)

def Expenses (s : ℝ) (D : Finset Site) (A B C E H : Set Site) (k : ℝ) :=
  LocalExpenses s D A B C E H k ∨ JointExpenses s D A B C E H k

theorem glue {k : ℝ} (a : Disjoint A C) (f : Forces D A B C E H)
    (t : Expenses s D A B C E H k) (h : 0 ≤ k)
    (x : 512 ≤ mean s D A B) (y : 512 ≤ mean s D C E) :
    mean s D A B * mean s D C E / 64 ≤ k * ((mean s D A E + 8) * (mean s D C B + 8)) := by
  rcases t with t|t
  · obtain ⟨_,_,_,_,_,net,o,u,r⟩ := t
    exact Tally.compare (regular s D A B) (regular s D C E) (regular s D A E)
      (regular s D C B) x y u h fun i => pair_cost a f net o (r i.1 i.2)
  have b := Tally.lower (U := univ) (regular s D A B) (regular s D C E) x y (by simp)
  simp only [univ_inter] at b
  have u := b.trans ((t a f).trans (mul_le_mul_of_nonneg_left
    (Tally.upper (regular s D A E) (regular s D C B)) bot_le))
  have e : 0 ≤ Tally.avg (law s) (stream s D A E) := (regular ..).focus.mean_nonneg
  have v : 0 ≤ Tally.avg (law s) (stream s D C B) := (regular ..).focus.mean_nonneg
  rw [← ENNReal.ofReal_mul h,ENNReal.ofReal_le_ofReal_iff (by positivity)] at u
  refine le_trans ?_ u
  change mean s D A B * mean s D C E / 64 ≤ mean s D A B * mean s D C E / 32
  have hx : 0 ≤ mean s D A B := by linarith
  have hy : 0 ≤ mean s D C E := by linarith
  exact div_le_div_of_nonneg_left (mul_nonneg hx hy) (by norm_num) (by norm_num)

theorem connect {k a b z d : ℝ}
    (l : Disjoint A C) (f : Forces D A B C E H) (t : Expenses s D A B C E H k)
    (ak : 0 < k) (aa : 0 < a) (ab : 0 < b) (dd : 0 ≤ d) (zz : 1 ≤ z)
    (za : 512 ≤ a*z) (zb : 512 ≤ b*z) (eq : 1024 * k * (d+8) ≤ a*b*z)
    (xa : a*z ≤ mean s D A B) (yb : b*z ≤ mean s D C E) (qd : mean s D C B ≤ d*z) :
    a*b / (128*k*(d+8)) * z ≤ mean s D A E :=
  Tally.pass ak aa ab dd zz eq xa yb qd (focus s D A E).mean_nonneg
    (glue l f t ak.le (za.trans xa) (zb.trans yb))

end Tube
end Account
end Room
end Trace
end Toth
