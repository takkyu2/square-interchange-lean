module

public import Toth.Bounce

/-! Counting the difference of two strip fluxes by the three separated visits of a returner. -/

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

namespace Bars

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {D' : Finset Site} {A' B' : Set Site} {f : Site → Site} {i j k h : ℕ}

variable {a b r u : Bar} {Z : List Bar} {ξ η α β x y : Site} {pos : Bool}

open Filter Toth.Dyadic
variable {u₀ v₀ : ℕ}

variable {v w t : List Site} {R : ℕ} {B₀ : Bar} {P₀ Q₀ : List Bar}

theorem west_point (h : Rim {z | z ∈ v} i j) : ∃ z ∈ v, z.1 ≤ 0 := by
  obtain ⟨_,_,_,d,_,_,_,u⟩ := h
  have h : d.1 < -(i:ℤ) := u.left.2
  exact ⟨d,u.left.1.1,by omega⟩

theorem order_coil (h : Coil (64*n) (600*n) (4096*n) (700*n) v) :
    ∃ x y z : Site, ∃ u w m t, v = u++x::(w++y::(m++z::t)) ∧
      x.1 ≤ 0 ∧ (n:ℤ) < y.1 ∧ z.1 ≤ 0 := by
  obtain ⟨⟨_,y,_,_,_,q,_⟩,⟨a,b,e,f,o⟩,⟨c,d,k,r,i⟩⟩ := h
  have yv : y ∈ v := q.left.1.1
  have ys : y ∈ square (700*n) := square_mono (by omega : 600*n ≤ 700*n) q.left.1.2
  have xy : ((64*n:ℕ):ℤ) < y.1 := q.left.2
  obtain ⟨l,u,h⟩ := List.append_of_mem yv
  obtain ⟨x,hx,le⟩ := west_point o
  obtain ⟨z,hz,ge⟩ := west_point i
  obtain ⟨p,m,y'⟩ := List.append_of_mem (sided (h.symm.trans e) (fun t => f _ t ys) x hx)
  obtain ⟨w,t,z'⟩ := List.append_of_mem (other_side (h.symm.trans k) (fun t => r _ t ys) z hz)
  exact ⟨x,y,z,p,m,w,t,by rw [h,y',z'];simp,le,by omega,ge⟩

def midway (n : ℕ) := Finset.Icc (-(16384*(n:ℤ))) (16384*(n:ℤ))

def lost (s : ℝ) (n : ℕ) (ω : Sample) (a : ℤ) :=
  Trace.passes s ω (0,a) routeDir n \ Trace.passes s ω (0,a) routeDir (16384*n)

def curling (s : ℝ) (n : ℕ) (ω : Sample) :=
  accepted s (incident (arena n)) (arena n) ∅ (winds (arena n) (64*n) (600*n) (4096*n) (700*n)) ω

theorem curls (h : g ∈ curling s n ω) (hn : 0 < n) :
    Inlet s ω (arena n) (entry (arena n) g) ∧
    ∃ a ∈ midway n, ∃ k ∈ lost s n ω a,
      Segment s ω (arena n) (entry (arena n) g) (landing (0,a) routeDir k) := by
  obtain ⟨_,t⟩ := Finset.mem_filter.mp h
  refine ⟨Dial.inlet t,?_⟩
  obtain ⟨_,_,q,t,y,j,L,e,_,w⟩ := t
  obtain ⟨l,i,f⟩ := recorded t
  have d : L.reverse.map Prod.fst = l.map Prod.fst := by
    rw [← (List.cons.inj (f.symm.trans e)).2,List.reverse_reverse,List.map_map]
    rfl
  rw [d] at w
  obtain ⟨x,z,r,u,v,a,b,o,xx,zz,rr⟩ := order_coil w
  obtain ⟨a,b,c,f,j,l,rfl,rfl,rfl⟩ := visits_three i o
  have d : ∀ x ∈ (arena n : Set Site), x.1 < ((16384*n:ℕ):ℤ) := by
    intro x hx
    have := (square_iff.mp hx).2.1
    unfold extent at this
    omega
  obtain ⟨⟨x,y⟩,hy,hx,k,t,v,e⟩ := bounce f j l d xx zz rr
  change x = 0 at hx
  subst x
  refine ⟨y,Finset.mem_Icc.mpr ?_,k,Finset.mem_sdiff.mpr ⟨mem_passes.mpr t,mt mem_passes.mp v⟩,e⟩
  have u := (square_iff.mp hy).2.2
  unfold extent at u
  simp only at u
  omega

theorem curls_le (s : ℝ) (hn : 0 < n) (ω : Sample) :
    abundance s (arena n) ∅ (64*n) (600*n) (4096*n) (700*n) ω ≤
      ∑ a ∈ midway n, (Trace.count s (0,a) routeDir n ω - Trace.count s (0,a) routeDir (16384*n) ω) := by
  let V := curling s n ω
  let B := (midway n).sigma (lost s n ω)
  let f (g : ↥V) := (curls g.prop hn).2
  choose z hz k hk e using f
  let pay : V → B := fun g => ⟨⟨z g,k g⟩,Finset.mem_sigma.mpr ⟨hz g,hk g⟩⟩
  have u : Injective pay := by
    intro x y h
    let p (g : B) := landing (0,g.val.1) routeDir g.val.2
    have j : landing (0,z x) routeDir (k x) = landing (0,z y) routeDir (k y) := congrArg p h
    obtain ⟨_,q⟩ := (e x).track
    rw [j] at q
    exact Subtype.ext (entry_inj _ (q.recover (curls x.prop hn).1
      (e y).track.choose_spec (curls y.prop hn).1).1)
  have p : V.card ≤ B.card := by simpa using Fintype.card_le_of_injective pay u
  apply le_trans (Nat.cast_le.mpr p : (V.card:ℝ) ≤ B.card)
  rw [Finset.card_sigma,Nat.cast_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have t : Trace.passes s ω (0,a) routeDir (16384*n) ⊆ Trace.passes s ω (0,a) routeDir n :=
    fun _ m => mem_passes.mpr ((mem_passes.mp m).shorten (by omega))
  rw [lost,Finset.card_sdiff_of_subset t,Nat.cast_sub (Finset.card_le_card t)]
  exact le_rfl

end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
