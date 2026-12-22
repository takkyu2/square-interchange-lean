module

public import Toth.TurnSurvey
public import Toth.Post

/-! Verifying the separations and widening of the actual alternating strips. -/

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

namespace Course

variable {S T U₀ W : Set Site} {I₀ J₀ : List (Set Site)} {m i h : ℕ} {δ : ℝ}

namespace Bars

open Filter
variable {a₀ b r u : Bar} {Z : List Bar} {j : ℕ} {p₀ q₀ : Site}

theorem lane_widens (e : i < j) (b : Bar) (n : ℕ) :
    ∀ x ∈ lane n i b, ∀ y, span x y ≤ n → y ∈ lane n j b := by
  rintro x ⟨u,v⟩ y l
  have z := mul_le_mul_of_nonneg_right (show (i:ℤ)+1 ≤ j by omega)
    (Int.natCast_nonneg n)
  rw [add_mul,one_mul] at z
  simp only [lane,mem_ofPred_eq,transverse] at *
  unfold span at l
  split_ifs at * <;> omega

theorem path_widens (Z : List Bar) (n i : ℕ) :
    Widens (footprint n i Z) (footprint n (i+1) Z) n := by
  induction Z with
  | nil => exact .nil
  | cons b l ih => exact .cons (lane_widens (by omega : i < i+1) _ _) ih

theorem parallel_gap (e : Spaced b u) (p : b.column = u.column) (h : j ≤ 64)
    (i : p₀ ∈ lane n j b) (t : q₀ ∈ lane n j u) : n < span p₀ q₀ := by
  have g := mul_le_mul_of_nonneg_right (show (j:ℤ) ≤ 64 by omega) (Int.natCast_nonneg n)
  obtain ⟨l,v⟩ := i
  obtain ⟨m,w⟩ := t
  simp only [transverse,p] at l v m w
  unfold span
  rcases e with e|e|e
  · exact (e p).elim
  all_goals
    have d := mul_le_mul_of_nonneg_right e (Int.natCast_nonneg n)
    rw [add_mul] at d
    split_ifs at * <;> omega

theorem buffers (e : (r::b::Z).Pairwise Spaced) (d : b.column ≠ r.column)
    (h : j ≤ 64) (n : ℕ) : ApartFrom (lane n j b) (lane n j r) (footprint n j Z) n := by
  intro x i t S a y v
  obtain ⟨u,g,rfl⟩ := List.mem_map.mp a
  obtain ⟨p,q⟩ := List.pairwise_cons.mp e
  by_cases f : b.column = u.column
  · exact parallel_gap ((List.pairwise_cons.mp q).1 _ g) f h i v
  have l : r.column = u.column := by
    cases hb : b.column <;> cases hr : r.column <;> cases hu : u.column <;>
      simp_all only [ne_eq,not_true_eq_false,Bool.false_eq_true,Bool.true_eq_false]
  exact parallel_gap (p _ (by simp [g])) l h t v

def distances (b r : Bar) : Bool :=
  decide (b.column ≠ r.column ∨ b.place+200 ≤ r.place ∨ r.place+200 ≤ b.place)

theorem spaced_of_check {l : List Bar} (h : l.Pairwise (fun b r => distances b r = true)) :
    l.Pairwise Spaced := h.imp (fun h => of_decide_eq_true h)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem sketch_separated : sketch.Pairwise Spaced := by
  apply spaced_of_check
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem both_separated : Post.reachBoth.Pairwise Spaced := by
  apply spaced_of_check
  decide

theorem square_wide (v : 0 < n) : WideBox (n/324) (arena n) := by
  refine ⟨(-(16384*(n:ℤ))+1,-(16384*(n:ℤ))+1),(16384*(n:ℤ)-1,16384*(n:ℤ)-1),
    by dsimp;omega,by dsimp;omega,?_⟩
  ext p
  rw [arena_iff v,Layout.square_mem]
  dsimp
  omega

theorem post_wide (v : 0 < n) : WideBox (n/324) (Post.arena n) := by
  refine ⟨(-(4096*(n:ℤ))+1,-(16384*(n:ℤ))+1),(4096*(n:ℤ)-1,16384*(n:ℤ)-1),
    by dsimp;omega,by dsimp;omega,rfl⟩

theorem price_bend (hs : 0 < s) (h : (r::b::Z).Pairwise Spaced)
    (d : b.column ≠ r.column) (l : Z.length+1 ≤ 64)
    (D : ℕ → Finset Site) (A B C E : ℕ → Set Site)
    (w : ∀ n, 0 < n → WideBox (n/324) (D n)) (t : ∀ n, D n ⊆ square (16384*n))
    (δ : ℝ) (u : 0 < δ) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ i : ℕ in atTop,
      let n := 2^i
      let j := Z.length
      Costs s (D n) (A n) (B n) (C n) (E n)
        (lane n j b) (lane n 0 r) (lane n (j+1) b) (lane n (j+1) r)
        (footprint n j Z) (footprint n (j+1) Z) K δ := by
  obtain ⟨K,p,m⟩ := budget_turns s hs 16384 u
  refine ⟨K,p,?_⟩
  filter_upwards [m] with i j
  exact j _ (w _ (by positivity)) (t _) _ _ _ _ _ _ _ _ _ _
    (path_widens (b::Z) _ _) (.cons (lane_widens (Nat.zero_lt_succ _) r _) .nil)
    (buffers h d l _)

theorem all_priced (hs : 0 < s) (h : Good a₀ (b::Z))
    (u : (b::Z).Pairwise Spaced) (l : Z.length ≤ 64) :
    Priced s a₀ (b::Z) := by
  induction Z generalizing b with
  | nil => rw [Priced];trivial
  | cons r Z ih =>
    rw [Good] at h
    rw [Priced]
    rw [List.length_cons] at l
    exact ⟨ih h.1 (List.pairwise_cons.mp u).2 (by omega),price_bend hs u h.2.2.2.1 l
      arena (fun n => input n a₀) (fun n => output n r) (fun n => input n b)
      (fun n => output n b) (fun _ => square_wide) area_bound⟩

theorem post_priced (hs : 0 < s) (h : Post.Good a₀ (b::Z))
    (u : (b::Z).Pairwise Spaced) (l : Z.length ≤ 64) :
    Post.Priced s a₀ (b::Z) := by
  induction Z generalizing b with
  | nil => rw [Post.Priced];trivial
  | cons r Z ih =>
    rw [Post.Good] at h
    rw [Post.Priced]
    rw [List.length_cons] at l
    exact ⟨ih h.1 (List.pairwise_cons.mp u).2 (by omega),price_bend hs u h.2.2.2.1 l
      Post.arena (fun n => Post.input n a₀) (fun n => Post.output n r) (fun n => Post.input n b)
      (fun n => Post.output n b) (fun _ => post_wide) Post.area_bound⟩

theorem prices (s : ℝ) (h : 0 < s) : ∃ b, Prices s 6 b := by
  obtain ⟨b,t⟩ := Fan.has_width 6
  exact ⟨b,le_rfl,t,Fan.premiums s h _ _,all_priced h checked sketch_separated (by decide)⟩

theorem long_pattern (s : ℝ) (h : 0 < s) : Post.Priced s Post.first Post.reachBoth :=
  post_priced h Post.itinerary both_separated (by decide)

end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
