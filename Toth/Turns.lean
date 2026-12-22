module

public import Toth.CrossLeg
public import Toth.ThinLaw

/-! Payment of a turn preserving prescribed earlier visits. Exceptional pairs are compared with unrestricted trips between the same four caps. -/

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

namespace Course

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {n : ℕ} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

open Ear Seal

variable {v : I → Bool} {V : Finset Point → I → Bool} {F G : Route}
  {a b t : List Point} {u : Point}

variable {J : Finset Edge} {Y : Set Sample} {S T : Set Site} {K δ d z α : ℝ}

def Covers (s : ℝ) (D : Finset Site) (A B C E U W : Set Site) (L : List (Set Site))
    (c : Site → I) (V : Finset Point → I → Bool) (Y : Set Sample) (δ : ℝ) :=
  ∀ p q, Repairs s D ∅ c p q (bothTied D A B C E p q) (ENNReal.ofReal δ)
    (jam s D A B C E U W L c V Y p q)

def Shade (s : ℝ) (D : Finset Site) (c : Site → I) (V : Finset Point → I → Bool)
    (L : List (Set Site)) :=
  ∀ ω p P, Starts s ω D ∅ c p P →
    Hidden (reads D c) (visibility s D ∅ c (maskOf c V) ω) L P.letters

def LocalCosts (s : ℝ) (D : Finset Site) (A B C E S T U W : Set Site)
    (M L : List (Set Site)) (K δ : ℝ) :=
  ∃ (I : Type) (c : Site → I) (V : Finset Point → I → Bool)
    (J : Finset Edge) (Y : Set Sample), Network (region D c) ∧
    OpenPrice s D ∅ c J (maskOf c V) Y (ENNReal.ofReal K) ∧ (law s).real Yᶜ ≤ 1/4 ∧
    Shade s D c V L ∧ Respects D c (S::M) (U::L) ∧ Respects D c [T] [W] ∧
    Covers s D A B C E U W L c V Y δ

def TotalCosts (s : ℝ) (D : Finset Site) (A B C E S T U W : Set Site)
    (M L : List (Set Site)) (K δ : ℝ) :=
  Disjoint A C → Forced A B C E U W L →
    ∃ ν : Measure Sample, ν ≤ law s ∧ 3/4 ≤ ν.real univ ∧
    (∑' i, ν (Tally.pair (census s D A B (S::M)) (census s D C E [T]) i)) ≤
      ENNReal.ofReal δ * (∑' i, law s (Tally.pair (stream s D A B) (stream s D C E) i)) +
      ENNReal.ofReal K *
        (∑' i, law s (Tally.pair (census s D A E (W::U::L)) (stream s D C B) i))

def Costs (s : ℝ) (D : Finset Site) (A B C E S T U W : Set Site)
    (M L : List (Set Site)) (K δ : ℝ) :=
  LocalCosts s D A B C E S T U W M L K δ ∨ TotalCosts s D A B C E S T U W M L K δ

theorem pair_pay (a : Disjoint A C) (f : Forced A B C E U W L)
    (net : Network (region D c)) (o : OpenPrice s D ∅ c J (maskOf c V) Y (ENNReal.ofReal K))
    (v : Shade s D c V L) (h : Respects D c (S::M) (U::L)) (l : Respects D c [T] [W])
    (r : Covers s D A B C E U W L c V Y δ) (p q : Point) :
    law s (Y ∩ Tally.pair (census s D A B (S::M)) (census s D C E [T]) (p,q)) ≤
      ENNReal.ofReal δ * law s (Tally.pair (stream s D A B) (stream s D C E) (p,q)) +
      ENNReal.ofReal K *
        law s (Tally.pair (census s D A E (W::U::L)) (stream s D C B) (p,q)) := by
  let X := Y ∩ Tally.pair (census s D A B (S::M)) (census s D C E [T]) (p,q)
  let Z := jam s D A B C E U W L c V Y p q
  have e : X ⊆ Z ∪ (X \ Z) := fun _ hx => or_iff_not_imp_left.mpr fun t => ⟨hx,t⟩
  have k := (r p q).pay
  rw [all_tied] at k
  refine ((measure_mono e).trans (measure_union_le ..)).trans
    (add_le_add k (o.bound (a := p) (b := q) ?_))
  rintro ω ⟨⟨u,i,j⟩,n⟩
  obtain ⟨P,w,w₁,w₂,w₃⟩ := enter_course i h
  obtain ⟨Q,t,t₁,t₂,t₃⟩ := enter_course j l
  rw [Fits] at t₃
  have m : p ≠ q := by
    intro e
    subst q
    exact Set.disjoint_left.mp a w₁ t₁
  have contact : Contact (unit c) (P.letters.filter (visibility s D ∅ c (maskOf c V) ω))
      (Q.letters.filter (visibility s D ∅ c (maskOf c V) ω)) := by
    by_contra b
    obtain ⟨e,thin,g⟩ := common (v := V (keys (data s D ∅ c ω))) net f w t
      w₁ w₂ t₁ t₂ w₃ t₃ (v _ _ _ w) b
    exact n ⟨u,P,Q,e,w,t,w₁,w₂,t₁,t₂,w₃,t₃,thin,b,g⟩
  obtain ⟨F,G,y⟩ := exchange_iff.mpr contact
  exact ⟨u,deliver w t m y fun _ e z _ =>
    ⟨leave_course e w₁ (y.exits.1.symm ▸ t₂) (append_turn w₃ (v _ _ _ w) t₃ y),
      member.mpr (arrive z t₁ (y.exits.2.symm ▸ w₂))⟩⟩

theorem transition (a : Disjoint A C) (f : Forced A B C E U W L)
    (t : Costs s D A B C E S T U W M L K δ)
    (v : 0 ≤ K) (e : 0 ≤ δ)
    (x : 512 ≤ yieldMean s D A B (S::M)) (y : 512 ≤ yieldMean s D C E [T]) :
    yieldMean s D A B (S::M) * yieldMean s D C E [T] / 32 ≤
      δ * ((mean s D A B + 8)*(mean s D C E + 8)) +
      K * ((yieldMean s D A E (W::U::L) + 8)*(mean s D C B + 8)) := by
  have l : ENNReal.ofReal (Tally.avg (law s) (census s D A B (S::M)) *
        Tally.avg (law s) (census s D C E [T])/32) ≤
      ENNReal.ofReal δ * (∑' i, law s (Tally.pair (stream s D A B) (stream s D C E) i)) +
      ENNReal.ofReal K *
        (∑' i, law s (Tally.pair (census s D A E (W::U::L)) (stream s D C B) i)) := by
    rcases t with t|t
    · obtain ⟨_,_,_,_,_,m,o,u,r,p,q,w⟩ := t
      have j (i : Point × Point) := pair_pay a f m o r p q w i.1 i.2
      have b := (Tally.lower (observed s D A B (S::M)) (observed s D C E [T]) x y u).trans
        (tsum_le_tsum j)
      rwa [tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left] at b
    obtain ⟨ν,j,h,b⟩ := t a f
    exact (Tally.thin_lower (observed s D A B (S::M)) (observed s D C E [T]) x y j h).trans b
  have h := l.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Tally.upper (regular s D A B) (regular s D C E)) bot_le)
    (mul_le_mul_of_nonneg_left (Tally.upper (observed s D A E (W::U::L)) (regular s D C B)) bot_le))
  have nonneg (X Z : Set Site) : 0 ≤ Tally.avg (law s) (stream s D X Z) :=
    (regular s D X Z).focus.mean_nonneg
  have hy : 0 ≤ Tally.avg (law s) (census s D A E (W::U::L)) :=
    (observed ..).focus.mean_nonneg
  have u₁ := nonneg A B
  have u₂ := nonneg C E
  have u₃ := nonneg C B
  rw [← ENNReal.ofReal_mul e,← ENNReal.ofReal_mul v,
    ← ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_le_ofReal_iff
      (by positivity)] at h
  exact h


def leak (d α : ℝ) := α*α/(64*(d+8)^2)

theorem leak_pos (hd : 0 ≤ d) (p : 0 < α) : 0 < leak d α := by unfold leak;positivity

theorem turn (a : Disjoint A C) (f : Forced A B C E U W L)
    (t : Costs s D A B C E S T U W M L K (leak d α)) (en : Fan.Enough K d α z)
    (x : α*z ≤ yieldMean s D A B (S::M)) (y : α*z ≤ yieldMean s D C E [T])
    (b : mean s D A B ≤ d*z) (c : mean s D C E ≤ d*z) (o : mean s D C B ≤ d*z) :
    Fan.gain K d α * z ≤ yieldMean s D A E (W::U::L) := by
  obtain ⟨k₀,d₀,a₀,hz,m,r⟩ := en
  have z₀ := zero_le_one.trans hz
  have p := (leak_pos d₀ a₀).le
  have l := transition a f t k₀.le p (m.trans x) (m.trans y)
  have e := mul_le_mul x y (mul_nonneg a₀.le z₀) ((mul_nonneg a₀.le z₀).trans x)
  have b' : mean s D A B + 8 ≤ (d+8)*z := by linarith
  have c' : mean s D C E + 8 ≤ (d+8)*z := by linarith
  have g : 0 ≤ mean s D C E := (focus ..).mean_nonneg
  have h := mul_le_mul_of_nonneg_left (mul_le_mul b' c' (by linarith) (by positivity)) p
  have t' : leak d α * ((d+8)*z*((d+8)*z)) = α*z*(α*z)/64 := by
    unfold leak
    field_simp
  rw [t'] at h
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) z₀).trans
    (Tally.pass k₀ a₀ a₀ d₀ hz r le_rfl le_rfl o (observed s D A E _).focus.mean_nonneg ?_)
  linarith only [l,e,h]


end Course
end Tube
end Account
end Room
end Trace
end Toth
