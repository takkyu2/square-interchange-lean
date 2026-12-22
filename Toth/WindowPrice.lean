module

public import Toth.Gains
public import Toth.PerRoom

/-! Alternating window bounds from the survey law, allowing entrance renumbering. -/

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

open Renewal Renewal.Layout Renewal.KeyEdit
variable {k a N M : ℕ} {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}

theorem walkAlong {S : Finset Site} {x y : S} (j : Along (joined S) x y n) :
    Walk (S : Set Site) x.val y.val := by
  induction j with
  | refl x => exact .stay x.property
  | @more x y z m t _ ih =>
    refine Walk.join (.more (.stay x.property) ?_ y.property) ih
    obtain ⟨e,u|u⟩ := t
    · rw [← u.1,← u.2]
      simp [span,tip]
      cases e.val.2 <;> decide
    rw [← u.2,← u.1]
    simp [span,tip]
    cases e.val.2 <;> decide

theorem connected_rooms (L : Lattice k D) (σ : Site → Fin (k+1)) :
    Planar.Network (region D (owner L σ)) := by
  intro i x hx y hy
  have u := (occupant.mp (show x ∈ room L σ i from hx)).2.label
  obtain ⟨_,_,j⟩ := Layout.short (σ := σ) u ⟨x,hx⟩ ⟨y,hy⟩
  exact walkAlong j

def streamPair (s : ℝ) (D : Finset Site) (A B C E : Set Site) : Event :=
  Tally.pair (stream s D A B) (stream s D C E)

theorem known_pair (s : ℝ) (D : Finset Site) (A B C E : Set Site) :
    Known (streamPair s D A B C E) :=
  fun z => ((regular s D A B).visible z.1).inter ((regular s D C E).visible z.2)

def terminals (A B C E : Set Site) : PairTest :=
  fun _ z P Q => (mirror z.1).1 ∈ A ∧ P.terminal.1 ∈ B ∧ (mirror z.2).1 ∈ C ∧ Q.terminal.1 ∈ E

theorem terminals_inv (A B C E : Set Site) : Invariant (terminals A B C E) := by
  intro H z P Q t u κ
  simpa only [terminals,transform,rewire,Prod.map_fst,Prod.map_snd,← reflect,loc] using t

theorem pair_eq (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge) (s : ℝ)
    (A B C E : Set Site) :
    streamPair s D A B C E = Layout.recorded L σ g s ∅ id (terminals A B C E) := by
  ext z ω
  constructor
  · rintro ⟨i,j⟩
    obtain ⟨_,a,b,c⟩ := through (member.mp i) (owner L σ)
    obtain ⟨_,l,m,n⟩ := through (member.mp j) (owner L σ)
    exact ⟨_,_,a,l,b,c,m,n⟩
  rintro ⟨P,Q,i,j,a,b,c,d⟩
  exact ⟨member.mpr (arrive i a b),member.mpr (arrive j c d)⟩

theorem crossing_finds (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge)
    (s : ℝ) (f : Forces D A B C E H) : Finds L σ g s ∅ (terminals A B C E) := by
  rintro ⟨p,q⟩ ω P Q i j ⟨a,b,g₀,h⟩ m
  let c := owner L σ
  let v := reveal (hidden L σ g s ω)
  have net := connected_rooms L σ
  obtain ⟨w,t⟩ := thin (unit c) v P.letters
  have y : p ∈ w := by
    obtain ⟨l,e,_⟩ := i.shape
    rw [e] at t
    cases t <;> simp
  obtain ⟨l,e,_⟩ := j.shape
  have z : q ∈ Q.letters := by simp [e]
  have l₁ := route_walk net i y (t.thread i.thread)
  have l₂ := route_walk net j z j.thread
  obtain ⟨d,⟨r,x,k⟩,⟨r',x',k'⟩,o⟩ := f _ a _ b _ g₀ _ h (mirror_out i.1)
    (by rw [i.end_eq];exact done i.1) (mirror_out j.1) (by rw [j.end_eq];exact done j.1)
    _ (fun _ j => ground j) _ (fun _ j => ground j) l₁ l₂
  obtain rfl := area_partition D c _ _ _ k k'
  exact ⟨r,by
    by_contra u
    exact m (t.compare.mpr ⟨_,x,by simp [v,reveal,u],x'⟩),w,t,x,x'⟩

theorem crossing_exchanges (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge)
    (s : ℝ) (u : Disjoint A C) :
    Exchanges L σ g s ∅ (terminals A B C E) (streamPair s D A E C B) := by
  rintro ⟨p,q⟩ ω P Q i j ⟨a,b,c,d⟩
  refine ⟨?_,fun ξ P' Q' y z v w => ?_⟩
  · change (mirror p).1 ∈ A at a
    change (mirror q).1 ∈ C at c
    exact fun e => Set.disjoint_left.mp u (show (mirror q).1 ∈ A from
      by rw [← show p = q from e];exact a) c
  exact ⟨member.mpr (arrive y a (v.symm ▸ d)),member.mpr (arrive z c (w.symm ▸ b))⟩

theorem empty_cuts (W : Group) : FewCuts ∅ W := by
  intro A _
  simp

theorem window_price (v : Layout.Family s g a k N 4) (L : Lattice k D) (A B C E H : Set Site) :
    Expenses s D A B C E H (Real.exp ((a:ℝ)^53)) := by
  right
  intro h f
  apply sum_comparison (s := s) (t := k) (h := g.h) L (known_pair s D A B C E)
    (known_pair s D A E C B)
  intro σ
  rw [pair_eq L (extend σ) g s A B C E]
  exact (switch_cost v.ready v.drops le_rfl (empty_cuts _) (terminals_inv A B C E)
    (known_pair s D A E C B) (crossing_finds L (extend σ) g s f)
    (crossing_exchanges L (extend σ) g s h)).trans
      (mul_le_mul_of_nonneg_right v.switch_le bot_le)

open Filter

theorem any_box (s : ℝ) (hs : 0 < s) :
    ∃ (k : ℕ) (K : ℝ), 0 < K ∧ ∀ D, WideBox k D → ∀ A B C E H, Expenses s D A B C E H K := by
  obtain ⟨a,v⟩ := (family_eventually s hs 4).exists
  refine ⟨a^48,Real.exp ((a:ℝ)^53),Real.exp_pos _,fun D e => ?_⟩
  obtain ⟨L⟩ := e.grid (Nat.zero_lt_of_lt (v.basic.nat.trans_le v.a_k))
  exact window_price v L

namespace Fan

theorem wide_hall {m r : ℕ} (a : 324*k+2 ≤ m) (b : 324*k+2 ≤ 2*r) (y : ℤ) :
    WideBox k (hall m r y) := by
  refine ⟨(1,y-r+1),((m:ℤ)-1,y+r-1),by dsimp;omega,by dsimp;omega,?_⟩
  ext p
  rw [hall_iff,Layout.square_mem]
  dsimp
  omega

theorem premiums (s : ℝ) (hs : 0 < s) (b l : ℕ) : Premiums s b l := by
  obtain ⟨k,K,p,e⟩ := any_box s hs
  refine ⟨K,p,?_⟩
  filter_upwards [eventually_ge_atTop (324*k+8)] with i hi
  have hn := Nat.lt_two_pow_self (n := i-6)
  have a : 324*k+2 ≤ 64*2^(i-6) := by omega
  refine ⟨⟨e _ (wide_hall a (by omega) _) _ _ _ _ _,fun r h _ =>
    e _ (wide_hall a (by omega) _) _ _ _ _ _⟩,fun j _ =>
    e _ (wide_hall a (by omega) _) _ _ _ _ _⟩

end Fan

end Tube
end Account
end Room
end Trace
end Toth
