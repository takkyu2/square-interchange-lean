module

public import Toth.WindowStep

/-! Both exchanges in the rectangular domain are charged to a common survey. -/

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

open Renewal Renewal.Layout Renewal.KeyEdit Real Filter

namespace Balance

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site}
  {k n a N M m i h : ℕ} {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}
  {μ : I → Measure Sample} {X Y Z : I → Set Sample} {P Q R : I → Event}
  {B : Sample → ℝ} {b c r δ ε κ t : ℝ}

open Ear Seal
variable {A C W : Set Site} {x y : Site} {S : Set Sample} {lab : Site → Site}
  {T T' : PairTest} {R₀ R₁ : Event} {p q : Point} {sw : Bool}
  {F G : Route} {z : Point × Point} {H : Finset Site}

variable {U V : Survey L → Set Sample} {E : Survey L → Event} {d : ℝ}

open Course.Bars (post_wide)
variable {r₀ m₀ b₀ l j : ℕ} {l₀ : List Point} {U₀ : Set Site}


open Course.Bars.Post
variable {L₁ : Lattice k (arena n)} {R' : Route} {x₁ y₁ w : Site} {d₀ : ℕ}


variable {L₂ : Lattice k (arena (2^i))}

theorem relay_meas (s : ℝ) (n : ℕ) (lab : Site → Site) (x y : Site) (j : ℕ) :
    MeasurableSet (relay s n lab x y j) := by
  apply countable_event (data_meas s (arena n) {x,y} lab)
  rintro ω ⟨P,Q,p,f,t,u,d,b,h⟩ ξ v
  exact ⟨P,Q,p,read_starts f v,t,read_starts u v,d,b,h⟩

theorem reached_meas (s : ℝ) (n : ℕ) (lab : Site → Site) (x y : Site) (j : ℕ) :
    MeasurableSet (reachedAt s n lab x y j) := by
  apply countable_event (data_meas s (arena n) {x,y} lab)
  rintro ω ⟨P,f,t,h⟩ ξ v
  exact ⟨P,read_starts f v,t,h⟩

theorem post_fine {L : Lattice k (arena n)} (j : 56*k ≤ n) (σ : Site → Fin (k+1)) :
    Fine n (owner L σ) :=
  fun _ u _ v e => (room_span (area_mem.mpr ⟨u,e⟩) (area_mem.mpr ⟨v,rfl⟩)).trans j

def stations (L : Lattice k D) (τ : Survey L) := owner L (Layout.extend τ)

def active (s : ℝ) (n : ℕ) (L : Lattice k (arena n)) (x y : Site) (j h : ℕ) (τ : Survey L) :=
  board s n (stations L τ) x y j ∩ helps s n (stations L τ) x y j h

def partly (s : ℝ) (n : ℕ) (L : Lattice k (arena n)) (x y : Site) (j : ℕ) (τ : Survey L) :=
  relay s n (stations L τ) x y j

def arrived (s : ℝ) (n : ℕ) (L : Lattice k (arena n)) (x y : Site) (j : ℕ) (τ : Survey L) :=
  reachedAt s n (stations L τ) x y j

def forwards (L : Lattice k (arena n)) (g : Garden.Gauge) (s : ℝ) (x y : Site)
    (j : ℕ) (τ : Survey L) :=
  let c := stations L τ
  triple L (Layout.extend τ) g s {x,y} (thirdContact c
    (Layout.visible c (Layout.screen (rangeAt L (floor n) n))) (forward n c x y j))

def backwards (L : Lattice k (arena n)) (g : Garden.Gauge) (s : ℝ) (x y : Site)
    (j : ℕ) (τ : Survey L) :=
  standard L (Layout.extend τ) g s {x,y} (rangeAt L (ceiling n) n) (backward x y j)

theorem enter_moves (L : Lattice k (arena (2^i))) (t : Setup s g a k N i)
    (win : Windows (2^i) x y) (j h : ℕ) :
    Moves s L g i {x,y} (rangeAt L (floor (2^i)) (2^i)) (origin x)
      (forwards L g s x y j) (active s (2^i) L x y j h) ∅ h := by
  rintro τ ω ⟨⟨P,Q,p,l,o,b,r,y',d⟩,A,m,f⟩ _ u
  let n := (2:ℕ)^i
  let σ := Layout.extend τ
  let H := Layout.hidden L σ g s ω
  let V := Layout.screen (rangeAt L (floor n) n)
  have v : 0 < n := by unfold n;positivity
  refine ⟨A.image (fun p => (base x,p)),?_,?_⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)]
    exact m
  intro z c
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp c
  obtain ⟨e,R,w,g',k',s'⟩ := f q hq
  by_cases z : Layout.blocked (owner L σ) V H P R
  · have out : P.terminal.1 ∉ around (floor n) (400*n) := fun e =>
      o (buffered v (Or.inl (radius_le (by omega) e)) (by simp [span]))
    exact .inl ⟨u,P,R,l,w,⟨rfl,e⟩,z,window_hidden t.room t.reach l w k'.1 (.inl ⟨win.1,out⟩) z⟩
  exact .inr ⟨P,R,p,Q,l,w,b,⟨rfl,e,r,y',g',k',s',d⟩,not_not.mp z⟩

theorem exit_moves (L : Lattice k (arena (2^i))) (t : Setup s g a k N i)
    (win : Windows (2^i) x y) (j : ℕ) :
    Moves s L g i {x,y} (rangeAt L (ceiling (2^i)) (2^i)) (arriving x y)
      (backwards L g s x y j) (partly s (2^i) L x y j) ∅ 1 := by
  rintro τ ω ⟨P,Q,p,l,o,b,r,y',d⟩ _ u
  let n := (2:ℕ)^i
  let σ := Layout.extend τ
  let H := Layout.hidden L σ g s ω
  let V := Layout.screen (rangeAt L (ceiling n) n)
  have v : 0 < n := by unfold n;positivity
  refine ⟨{(p,base x)},by simp,?_⟩
  intro z c
  obtain rfl := Finset.mem_singleton.mp c
  by_cases z : Layout.blocked (owner L σ) V H Q P
  · have out : p.1 ∉ around (ceiling n) (400*n) := fun e =>
      off_boundary b.1 r v (Or.inr (radius_le (by omega) e))
    exact .inl ⟨u,Q,P,b,l,⟨rfl,r,y'⟩,z,window_hidden t.room t.reach b l o
      (.inr ⟨by rw [y'];exact win.2,out⟩) z⟩
  exact .inr ⟨Q,P,b,l,⟨rfl,r,y',d⟩,not_not.mp z⟩

theorem enter_pay (L : Lattice k (arena (2^i))) (t : Setup s g a k N i)
    (win : Windows (2^i) x y) (j h : ℕ) :
    Step (surveyLaw s L g) (active s (2^i) L x y j h) (partly s (2^i) L x y j) h
      (traffic s (arena (2^i)) (2^i)) (charge a) (tolerance g) (charge a * scale s i) := by
  have h₀ : 0 < (2:ℕ)^i := by positivity
  have ins (τ : Survey L) : Inset (arena (2^i)) (stations L τ) (nearSet (2^i)) (2^i) :=
    (post_fine (L := L) t.room (Layout.extend τ)).inset h₀
  refine begin_step t (area_bound _) (fun _ => pair_cuts _ _ _) ins
    (fun _ _ h => .inl h) (fun _ => relay_meas ..) ?_ ?_ (enter_moves L t win j h)
  · intro τ
    have e := t.rates.ready
    exact third_price e.time e.lower e.base (pair_cuts _ _ _) e.tuning
      (fun _ _ p => screen_admits _ _ _ p) (fun _ _ _ _ => rfl) (track_forward _ _ _ _ _)
      (register_cap _ _ _ _ (ins τ) (relay_meas ..)).1
      (forward_settles _ _ _ _ _ (win.inside h₀).2 _)
  rw [measureReal_empty]
  exact (exp_pos _).le

theorem exit_pay (L : Lattice k (arena (2^i))) (t : Setup s g a k N i)
    (win : Windows (2^i) x y) (j : ℕ) :
    Step (surveyLaw s L g) (partly s (2^i) L x y j) (arrived s (2^i) L x y j) 1
      (traffic s (arena (2^i)) (2^i)) (charge a) (tolerance g) 1 := by
  have h₀ : 0 < (2:ℕ)^i := by positivity
  have ins (τ : Survey L) : Inset (arena (2^i)) (stations L τ) (nearSet (2^i)) (2^i) :=
    (post_fine (L := L) t.room (Layout.extend τ)).inset h₀
  refine end_step t (area_bound _) (fun _ => pair_cuts _ _ _) ins
    (fun _ => reached_meas ..) ?_ (exit_moves L t win j)
  intro τ
  exact fund t.rates (pair_cuts _ _ _) (track_backward _ _ _)
    (register_cap _ _ _ _ (ins τ) (reached_meas ..)).1 (backward_settles _ _ _ _ _ _ _)

end Balance
end Tube
end Account
end Room
end Trace
end Toth
