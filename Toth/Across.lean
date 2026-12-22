module

public import Toth.Placement

/-! Thin collars and a transverse path crossing in any of the four local frames. -/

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


open Course.Bars.Post Marks Marks.Arms
variable {w : Site × Dir} {σ : Site → Site} {τ : Point → Point} {α t Z : ℝ}


def pad (w : Site × Dir) (m h : ℕ) := {x | ∃ y ∈ room w m, span y x ≤ h}

def localFrame (w : Site × Dir) (x : Site) := (Frame.site w.2 true).symm (x-w.1)

theorem local_coordinates (w : Site × Dir) (x : Site) :
    localFrame w x = (coord w.2 (x-w.1),along w.2 (x-w.1)) := rfl

theorem local_span (w : Site × Dir) (x y : Site) :
    span (localFrame w x) (localFrame w y) = span x y := by
  rcases w with ⟨z,a,b⟩
  cases a <;> cases b <;> simp [local_coordinates,coord,along,axis,span] <;> omega

theorem local_injective (w : Site × Dir) : Injective (localFrame w) :=
  (Frame.site w.2 true).symm.injective.comp (by intro a b h;exact sub_left_injective h)

theorem local_position (w : Site × Dir) (m : ℕ) (x : Site) :
    localFrame w (position w m x) = x + (5500*(m:ℤ),0) := by
  simp [position,localFrame]

theorem pad_widen {i j : ℕ} (a : x ∈ pad w m i) (b : span x y ≤ j) :
    y ∈ pad w m (i+j) := by
  obtain ⟨z,h,r⟩ := a
  exact ⟨z,h,by unfold span at r b ⊢; omega⟩

theorem pad_contains (h : x ∈ room w m) : x ∈ pad w m i :=
  ⟨x,h,by simp [span]⟩

theorem pad_ends (h : 0 < m) (e : x ∈ pad w m (m+m)) :
    1300*(m:ℤ) < (localFrame w x).1 ∧ (localFrame w x).1 < 9700*(m:ℤ) ∧
    span w.1 x ≤ 30000*m := by
  obtain ⟨y,⟨z,hz,rfl⟩,t⟩ := e
  rw [← local_span w,local_position] at t
  rw [← local_span w,show localFrame w w.1 = 0 by simp [local_coordinates,coord,along,axis]]
  have k := (arena_iff h).mp hz
  simp only [span,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] at t ⊢
  omega

theorem height_first (a : x ∈ first m w) : (localFrame w x).2 ≤ -(11999*(m:ℤ)) := by
  obtain ⟨z,e,rfl⟩ := Finset.mem_image.mp a
  rw [local_position]
  simp [square] at e
  simp [floor,originAt,south]
  omega

theorem height_last (a : x ∈ last m w) : 11999*(m:ℤ) ≤ (localFrame w x).2 := by
  obtain ⟨z,e,rfl⟩ := Finset.mem_image.mp a
  rw [local_position]
  simp [square] at e
  simp [ceiling,originAt,north]
  omega

def Across (m : ℕ) (w : Site × Dir) (U : Set Site) :=
  ∃ a b, (localFrame w a).1 ≤ m ∧ 11000*(m:ℤ) ≤ (localFrame w b).1 ∧
    Walk (U ∩ {x | x-w.1 ∈ square (11000*m+1)}) a b

theorem Across.meet (e : Across m w U) (h : 0 < m) (k : Walk W x y)
    (a : x ∈ first m w) (b : y ∈ last m w) (t : W ⊆ pad w m (m+m)) :
    ∃ p ∈ W, p ∈ U := by
  obtain ⟨x₀,y₀,d,g,l⟩ := e
  have v (x y : Site) (b : span x y ≤ 1) : span (localFrame w x) (localFrame w y) ≤ 1 :=
    by rwa [local_span]
  have i := k.map (localFrame w) v (fun _ e => mem_image_of_mem _ e)
  have j := l.map (localFrame w) v (fun _ e => mem_image_of_mem _ e)
  have r (p) (u : p ∈ localFrame w '' W) :
      (localFrame w x₀).1 < p.1 ∧ p.1 ≤ (localFrame w y₀).1 := by
    obtain ⟨z,o,rfl⟩ := u
    obtain ⟨u₁,u₂,_⟩ := pad_ends h (t o)
    omega
  have s (p) (u : p ∈ localFrame w '' (U ∩ {x | x-w.1 ∈ square (11000*m+1)})) :
      (localFrame w x).2 ≤ p.2 ∧ p.2 < (localFrame w y).2 := by
    obtain ⟨z,⟨_,q⟩,rfl⟩ := u
    have f := Finset.mem_Icc.mp (along_mem q w.2)
    have r₁ := height_first a
    have r₂ := height_last b
    change _ ≤ along w.2 (z-w.1) ∧ along w.2 (z-w.1) < _
    omega
  obtain ⟨_,⟨z,o,rfl⟩,u,k',f⟩ := cross i j r s
  obtain rfl := local_injective w f
  exact ⟨_,o,k'.1⟩


theorem leave_pad {o : Site} (h : Walk U a b) (k : a-o ∈ square n) (e : b-o ∉ square n) :
    ∃ z, z-o ∉ square n ∧ Walk (U ∩ {x | x-o ∈ square (n+1)}) a z := by
  suffices t : (b-o ∈ square n ∧ Walk (U ∩ {x | x-o ∈ square (n+1)}) a b) ∨
      ∃ z, z-o ∉ square n ∧ Walk (U ∩ {x | x-o ∈ square (n+1)}) a z from
    t.resolve_left fun h => e h.1
  clear e
  induction h with
  | stay h => exact Or.inl ⟨k,.stay ⟨h,square_mono (Nat.le_succ _) k⟩⟩
  | @more u v _ z t ih =>
    rcases ih with ⟨w,m⟩|f
    · have b : v-o ∈ square (n+1) := by
        simp [square] at w ⊢
        unfold span at z
        omega
      have q := m.more z (show v ∈ U ∩ {x | x-o ∈ square (n+1)} from ⟨t,b⟩)
      by_cases d : v-o ∈ square n
      · exact .inl ⟨d,q⟩
      exact .inr ⟨v,d,q⟩
    exact .inr f

theorem across {o : Site} (h : Walk U a b) (k : a-o ∈ square m)
    (e : b-o ∉ square (11000*m)) : ∃ d, Across m (o,d) U := by
  obtain ⟨z,g,r⟩ := leave_pad h (square_mono (by omega) k) e
  obtain ⟨d,t⟩ := coord_out g
  exact ⟨d,a,z,coord_mem k d,by simpa [local_coordinates] using t.le,r⟩


end Sprint
end Tube
end Account
end Room
end Trace
end Toth
