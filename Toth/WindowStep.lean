module

public import Toth.ThirdPrice
public import Toth.CloseSurvey
public import Toth.Internal

/-! Two separated windows. The first exchange saves a route to the target, and the second exchange uses it. -/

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


def rangeAt (L : Lattice k D) (w : Site) (n : ℕ) :=
  {x | L.anchor x ∈ around w (500*n)}

def viewAt (L : Lattice k D) (w : Site) (n : ℕ) (H : Finset Site) :=
  fun _ : Finset Point => Layout.screen (rangeAt L w n) H

theorem window_local (L : Lattice k D) (σ : Site → Fin (k+1)) (w : Site)
    (n : ℕ) (H : Finset Site) :
    Local D (owner L σ) (viewAt L w n H) (around w (500*n)) := by
  intro E x _ e d
  exact ⟨_,seated (wins L σ e).label,(of_decide_eq_true d).1⟩

theorem range_buffer (j : 56*k ≤ n) (h : reachCap k m ≤ n)
    (d : y ∈ region D (owner L σ) x) (b : y ∈ around w (400*n)) :
    Buffered L (rangeAt L w n) m x := by
  intro p _ e
  have t := swept j h d e
  unfold span at t
  simp [rangeAt,around,square_iff] at b ⊢
  omega

theorem window_hidden (j : 56*k ≤ n) (h : reachCap k m ≤ n)
    (f : Starts s ω D C (owner L σ) p F) (q : Starts s ω D C (owner L σ) q G)
    (t : surrounds w (touched (unit (owner L σ)) (region D (owner L σ)) G.letters) (64*n) (400*n))
    (d : (p.1 ∈ around w (64*n) ∧ F.terminal.1 ∉ around w (400*n)) ∨
      (F.terminal.1 ∈ around w (64*n) ∧ p.1 ∉ around w (400*n)))
    (u : Layout.blocked (owner L σ) (Layout.screen (rangeAt L w n)) H F G) :
    ∃ i, HiddenContact (owner L σ) (Layout.screen (rangeAt L w n)) H F G i ∧
      Buffered L (rangeAt L w n) m i := by
  obtain ⟨_,P,Q,l,i,b,_,e,_,x,v,a,r,y,k,o,_⟩ :=
    collide (V := viewAt L w n H) (spec := fun _ _ => True) (connected_rooms L σ)
      f q trivial (mem_univ _) t d u
  obtain rfl := i.unique f
  obtain rfl := b.unique q
  have z := range_buffer j h k o
  exact ⟨x,⟨invisible z k a,_,e,v,r⟩,z⟩

theorem shift_double (e : Double n lab l₀) (u : Pace.Key) (κ : Rename) :
    Double n lab (l₀.map (KeyEdit.move u κ)) := by
  refine ⟨by rw [touched_move];exact e.1,?_⟩
  obtain ⟨l,r,h,b,c⟩ := e.2
  refine ⟨l.map (KeyEdit.move u κ),r.map (KeyEdit.move u κ),by rw [h,List.map_append],?_⟩
  simpa only [Hits,touched_move] using And.intro b c

def forward (n : ℕ) (lab : Site → Site) (x y : Site) (j : ℕ) : ThirdTest :=
  fun _ z P Q p R => z.1 = base x ∧ ¬timeZero z.2 ∧ ¬timeZero p ∧ R.terminal = base y ∧
    Q.terminal.1 ∉ arena n ∧ Double n lab Q.letters ∧ Q.letters.length ≤ j ∧
    P.letters.length + R.letters.length ≤ 2*j

def backward (x y : Site) (j : ℕ) : PairTest :=
  fun _ z P Q => z.2 = base x ∧ ¬timeZero z.1 ∧ P.terminal = base y ∧
    Q.letters.length + P.letters.length ≤ 3*j

theorem track_forward (n : ℕ) (lab : Site → Site) (x y : Site) (j : ℕ) :
    Tracked (forward n lab x y j) := by
  rintro H z P Q p R ⟨e,d,b,t,l,c,u,f⟩
  refine ⟨fixed_ends (by rw [e];exact ⟨rfl,rfl⟩) (by rw [t];exact ⟨rfl,rfl⟩) _ _ _,?_⟩
  intro v κ
  simp only [forward,transform,Prod.map_fst,Prod.map_snd,rewire,e,t,KeyEdit.zero,List.length_map]
  exact ⟨rfl,d,b,rfl,l,shift_double c v κ,u,f⟩

theorem track_backward (x y : Site) (j : ℕ) : Invariant (backward x y j) := by
  rintro H z P Q ⟨e,d,b,t⟩ u κ
  simp only [backward,transform,Prod.map_fst,Prod.map_snd,rewire,e,b,KeyEdit.zero,List.length_map]
  exact ⟨rfl,d,rfl,t⟩

theorem forward_settles (L : Lattice k (arena n)) (σ : Site → Fin (k+1))
    (s : ℝ) (g : Garden.Gauge) (x : Site) (e : y ∈ arena n) (j : ℕ) :
    let c := owner L σ
    ThirdSettles L σ g s {x,y} (Layout.visible c (Layout.screen (rangeAt L (Course.Bars.Post.floor n) n)))
      (forward n c x y j)
      (register false (base x) s (arena n) {x,y} c (nearSet n) (relay s n c x y j)) := by
  dsimp only
  rintro z ω P Q p R l v t ⟨a,d,b,h,o,w,j₁,j₂⟩
  have diff : z.2 ≠ p := by
    intro u
    rw [← u] at t
    obtain rfl := v.unique t
    rw [h] at o
    exact o e
  refine ⟨origin_distinct a d,?_⟩
  intro F G u ξ x' z' r _
  obtain ⟨k,y'⟩ := saved v w (window_local L σ _ _ (Layout.hidden L σ g s ω)) u
  have ee := u.perm.length_eq
  rw [List.length_append,List.length_append] at ee
  have j₄ := r.rest l.1 v.1 t (by rw [a];exact different x b) diff
  rw [a] at x'
  exact ⟨⟨F,R,p,x',k,j₄,b,h,by omega⟩,z.2,notices_mem.mpr ⟨d,G,z',y'⟩,Prod.ext a rfl⟩

theorem backward_settles (L : Lattice k (arena n)) (σ : Site → Fin (k+1))
    (s : ℝ) (g : Garden.Gauge) (x y : Site) (j : ℕ) :
    let c := owner L σ
    Settles L σ g s {x,y} (Layout.visible c (Layout.screen (rangeAt L (ceiling n) n)))
      (backward x y j)
      (register true (base x) s (arena n) {x,y} c (nearSet n) (reachedAt s n c x y j)) := by
  dsimp only
  rintro z ω P Q l v ⟨a,d,b,h⟩
  refine ⟨arriving_distinct a d,?_⟩
  intro F G u ξ x' z' r _
  have k := returns_near l (window_local L σ _ _ (Layout.hidden L σ g s ω)) u
  have ee := u.perm.length_eq
  rw [List.length_append,List.length_append] at ee
  rw [a] at z'
  exact ⟨⟨G,z',u.exits.2.trans b,by omega⟩,z.1,notices_mem.mpr ⟨d,F,x',k⟩,Prod.ext rfl a⟩

end Balance
end Tube
end Account
end Room
end Trace
end Toth
