module

public import Toth.StopTrack

/-! Turn a straight lane into a first-exit trail, then cut only at chosen, unvisited time-zero points. -/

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

namespace Sprint

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {U W C H : Set Site}
    {c : Site → I} {p q z u : Point} {x y a b : Site} {l m n j k i r h : ℕ}
    {P Q F G : Route} {d : Dir} {v : Choice}


open Course.Bars.Post Marks Marks.Arms Divider
variable {w : Site × Dir} {σ : Site → Site} {τ : Point → Point} {α t Z : ℝ}


open Pace

def players (s : ℝ) (ω : Sample) (v : Choice) (n l : ℕ) :=
  (starts s ω v n l).image fun e => landing e.1 v.1 e.2

theorem players_size (s : ℝ) (ω : Sample) (v : Choice) (n l : ℕ) :
    ((players s ω v n l).card:ℝ) = lane s v n l ω := by
  rw [players,starts_count,Finset.card_image_of_injective]
  rintro ⟨x,k⟩ ⟨y,j⟩ h
  obtain ⟨rfl,rfl⟩ := landing_injective (d := v.1) (x := x) (y := y) (k := j) (j := k) h
  rfl

theorem court_mem (g : 2 ≤ n) (a : x ∈ Dial.region v n) :
    x ∈ court v n ↔ coord v.1 x < level v n + n := by
  rw [on_court]
  exact ⟨fun t => t.2.2,fun t => ⟨square_mono (by omega) a.2,a.1,t⟩⟩

theorem entrance {k : Index} (g : 2 ≤ n) (h : x ∈ baseLine v n)
    (a : Active s ω x v.1 k) : Room.port s ω (court v n) ∅ (landing x v.1 k) := by
  have hx : x ∉ court v n := fun g => (on_line h).1.not_gt (on_court.mp g).2.1
  have hm : move x v.1 ∈ court v n :=
    (court_mem g (move_inside h)).mpr (by rw [coord_move,(on_line h).1];omega)
  refine Or.inr ⟨k.1,(leg x v.1,k.2),a.1,a.2,?_⟩
  rcases v with ⟨⟨_|_,t⟩,b⟩ <;> simp [leg,move] at hm ⊢ <;>
    simp [door,src,dst,entry,landing,leg,tip,move,hm,hx]

theorem player_trail (g : 2 ≤ n) (e : p ∈ players s ω v n l) :
    Room.port s ω (court v n) ∅ p ∧ ¬timeZero p ∧
    ∃ q L, Trail s ω (court v n) ∅ p q L ∧ q.1 ∉ court v n ∧ laps L ≤ l ∧
      traverses v n (sites L q) := by
  obtain ⟨⟨x,k⟩,m,rfl⟩ := Finset.mem_image.mp e
  obtain ⟨b,a,y,i,t,h,f⟩ := mem_starts.mp m
  have u := entrance g b a
  have o : coord v.1 (landing x v.1 k).1 = level v n + 1 := by
    change coord v.1 (move x v.1) = _
    rw [coord_move,(on_line b).1]
  have h₀ := t.end_mem (move_inside b)
  have w : ¬free (court v n) ∅ y := fun r => h.not_gt ((court_mem g h₀).mp r.1)
  have d : landing x v.1 k ≠ y := by intro v;rw [v] at o;omega
  obtain ⟨q,L,r,j,o',f'⟩ := stop_track t (move_inside b) u.inside (Or.inl d) w
  have exit : q.1 ∉ court v n := fun t => o' ⟨t,fun _ => notMem_empty _⟩
  have z : ¬timeZero (landing x v.1 k) := by simp [landing,timeZero]
  rw [show charge (landing x v.1 k) = 0 from ite_eq_right z] at f'
  refine ⟨u,z,q,L,r.mono inter_subset_right,exit,by omega,?_,_,_,traverse r,o,
    le_of_not_gt (fun x => exit ((court_mem g j).mpr x))⟩
  rintro _ (rfl|⟨z,b,rfl⟩)
  · exact j.2
  exact (r.mem b).1.2

def offer (s : ℝ) (D : Finset Site) (m k l j : ℕ) (e : Ticket) :=
  {ω | let p := e.1
       let x := e.2.1
       let y := e.2.2
       ∃ (q : Point) (L R : List Point) (w : Site × Dir),
        Room.port s ω D {x,y} p ∧ ¬timeZero p ∧ q.1 ∉ D ∧ x ≠ y ∧ x ∈ D ∧ y ∈ D ∧
        Trail s ω D {x,y} p q L ∧ laps L ≤ l ∧
        Trail s ω D {x,y} (base x) (base y) R ∧ laps R ≤ j ∧
        (∀ z ∈ R, z.1 ∈ pad w m m) ∧ x ∈ first m w ∧ y ∈ last m w ∧
        Across m w (sites L q) ∧
        ∀ z ∈ pad w m (m+m), z ∈ D ∧ Deep D k z}

variable {L : List Point}

theorem offer_at (z : 0 < m) (g : n = m*(1048576*r)) (e : i < r) (b : 64*k ≤ n)
    (p₀ : Room.port s ω (court v n) ∅ p) (p₁ : ¬timeZero p)
    (y₀ : Trail s ω (court v n) ∅ p q L) (y₁ : q.1 ∉ court v n) (l₀ : laps L ≤ l)
    (a : WindowAt v n m i (sites L q) w) (c₀ : Calm s (court v n) h ω)
    (d : pieces s * h ≤ m) (u : ∀ i, Regular (ω i))
    (f : ample s t Z (room w m) j (first m w) (last m w) ω) (b₀ : (l:ℝ) ≤ t) :
    ∃ R : Finset (Site × Site), Z/8 < t⁻¹^2 * R.card ∧ ∀ e ∈ R,
      nearLevel v n m i e.1 ∧ ω ∈ offer s (court v n) m k l j (p,e) := by
  have in_d (x) (u' : x ∈ pad w m (m+m)) : x ∈ court v n ∧ Deep (court v n) k x := by
    obtain ⟨x₀,r,w₀,r'⟩ := a.2 _ u'
    exact interior z g e b r w₀ r'
  have y (x) (a : x ∈ pad w m m) : x ∈ court v n :=
    (in_d x (by obtain ⟨u,h,t⟩ := a;exact ⟨u,h,by omega⟩)).1
  have left : (first m w : Set Site) ⊆ room w m := by
    intro x hx
    obtain ⟨x₀,l,rfl⟩ := window_member hx
    have j : Windows m x₀ (ceiling m) :=
      ⟨l,by simp [around,square]⟩
    exact mem_image_of_mem _ (j.inside z).1
  have col : Collar (room w m) (pad w m m) (pieces s*h) :=
    fun x hx y g => ⟨_,hx,g.trans d⟩
  obtain ⟨R,t₀,r₀⟩ := ample_routes c₀ u f (forbidden L)
    ((Nat.cast_le.mpr ((forbidden_size L).trans l₀)).trans b₀) left col (fun _ => y _)
  refine ⟨_,t₀,?_⟩
  rintro ⟨x,y'⟩ m'
  obtain ⟨x₀,x₁,h₀,h₁,j₀,j₁,j₂,j₃⟩ := r₀ (x,y') m'
  obtain ⟨x₂,h₂,j₄⟩ := endpoints z x₀ h₀
  obtain ⟨R',a',j'⟩ := arm_trail u j₃ (pad_contains x₂) j₂
  have p' : Room.port s ω (court v n) {x,y'} p := by
    rcases p₀ with k'|k'
    · exact k'.2.1.elim
    exact Or.inr k'
  exact ⟨a.2 _ (pad_contains x₂),q,L,R',w,p',p₁,y₁,j₄,y _ (pad_contains x₂),
    y _ (pad_contains h₂),clear_cuts y₀ x₁ h₁,l₀,a'.mono (fun _ => y _),by omega,
    fun _ => a'.mem,x₀,h₀,a.1,in_d⟩


theorem player_count (z : 0 < m) (g : n = m*(1048576*r)) (hr : 0 < r) (b : 64*k ≤ n)
    (c₀ : Calm s (court v n) h ω) (d : pieces s * h ≤ m) (u : ∀ i, Regular (ω i))
    (f : ω ∈ staffed s m (1048576*r) j t Z) (b₀ : (l:ℝ) ≤ t) (a₀ : 0 < t)
    (w : p ∈ players s ω v n l) :
    ∃ R : Finset (Site × Site), (r:ℝ) * (Z/8*t^2) ≤ R.card ∧
      ∀ e ∈ R, ω ∈ offer s (court v n) m k l j (p,e) := by
  have y : 2 ≤ n := by nlinarith
  obtain ⟨p₀,p₁,q,A,a,c,e,w⟩ := player_trail y w
  have all (i : Fin r) : ∃ R : Finset (Site × Site), Z/8*t^2 ≤ R.card ∧
      ∀ e ∈ R, nearLevel v n m i e.1 ∧ ω ∈ offer s (court v n) m k l j (p,e) := by
    obtain ⟨w,t₀,v₁⟩ := window_at z g i.isLt w
    obtain ⟨R,o,x⟩ := offer_at z g i.isLt b p₀ p₁ a c e v₁ c₀ d u (f w t₀) b₀
    exact ⟨R,by rw [inv_pow,inv_mul_eq_div] at o;exact (lt_div_iff₀ (by positivity)).mp o |>.le,x⟩
  choose R u₀ v₀ using all
  have p : (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint R := by
    intro i _ j _ d
    exact Finset.disjoint_left.mpr fun e h k =>
      d (Fin.ext (separated z (v₀ i e h).1 (v₀ j e k).1))
  refine ⟨Finset.univ.biUnion R,?_,?_⟩
  · rw [Finset.card_biUnion p,Nat.cast_sum]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => u₀ i)
  intro x hx
  obtain ⟨i,_,o⟩ := Finset.mem_biUnion.mp hx
  exact (v₀ i _ o).2

theorem offer_count (z : 0 < m) (g : n = m*(1048576*r)) (hr : 0 < r) (b : 64*k ≤ n)
    (c₀ : Calm s (court v n) h ω) (d : pieces s * h ≤ m) (u : ∀ i, Regular (ω i))
    (f : ω ∈ staffed s m (1048576*r) j t Z) (b₀ : (l:ℝ) ≤ t) (a₀ : 0 < t) :
    ∃ F : Finset Ticket, (r:ℝ) * (Z/8*t^2) * lane s v n l ω ≤ F.card ∧
      ∀ e ∈ F, ω ∈ offer s (court v n) m k l j e := by
  let A := players s ω v n l
  have all (p : Point) (w : p ∈ A) : ∃ R : Finset (Site × Site), (r:ℝ)*(Z/8*t^2) ≤ R.card ∧
      ∀ e ∈ R, ω ∈ offer s (court v n) m k l j (p,e) :=
    player_count z g hr b c₀ d u f b₀ a₀ w
  choose! R k₁ k₂ using all
  let G (p : Point) := (R p).image fun x => (p,x)
  have a : (A:Set Point).PairwiseDisjoint G := by
    intro p _ q _ h
    refine Finset.disjoint_left.mpr ?_
    intro x w y
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp w
    obtain ⟨_,_,j⟩ := Finset.mem_image.mp y
    exact h (congrArg Prod.fst j.symm)
  refine ⟨A.biUnion G,?_,?_⟩
  · rw [Finset.card_biUnion a,Nat.cast_sum,← players_size,mul_comm]
    have z (p) (w : p ∈ A) : (r:ℝ)*(Z/8*t^2) ≤ (G p).card := by
      unfold G
      rw [Finset.card_image_of_injective _ (by intro x y h;exact (Prod.mk.inj h).2)]
      exact k₁ p w
    simpa [A] using Finset.sum_le_sum z
  intro x hx
  obtain ⟨p,w,o⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨i,j,rfl⟩ := Finset.mem_image.mp o
  exact k₂ p w _ j


end Sprint
end Tube
end Account
end Room
end Trace
end Toth
