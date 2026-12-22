module

public import Toth.Waypoint

/-! Insert a round trip immediately after one specified entrance. It changes no final pairing. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

namespace Cue

open Slots Slots.Cuts

variable {s : ℝ} {ω ξ : Sample} {A : Finset Site} {C : Set Site}
  {i n : ℕ} {p q : Point} {g : Pin} {t : Tick} {j : Option Pin}
open Named
variable {M : Finset Site} {ζ η : Sample}
open Filter MeasureTheory
open scoped ENNReal

variable {b : ℝ} {h d r : ℕ} {I : Type*} [Fintype I] {X Y : I → Point}

variable {F : Finset Site} {x : Site} {w : Code A}

theorem detour (k : p ∈ gates s ω A C) (short : Short A d)
    (a : x ∈ A) (w : Code A) :
    ∃ z, lengthOn (schedule s A ω) z ≤ 4*d + lengthOn (schedule s A ω) w ∧
      (∀ j, runWord (contact A (gates s ω A C)) (z j) = runWord (contact A (gates s ω A C)) (w j)) ∧
      ∀ ξ, Applied s A C ω ξ z → Visits s ξ A C p x := by
  let P := gates s ω A C
  let i := (⟨_,(mem_gates.mp k).inside⟩ : A)
  let y := (⟨x,a⟩ : A)
  obtain ⟨v,b,e⟩ := ((short.net P).connected.swap (onBoard i) (onBoard y)).word
  let j := anchor p
  let z (l) := patch j j v v l ++ w l
  refine ⟨z,(lengthOn_prefix ..).trans (Nat.add_le_add_right (by omega) _),?_,?_⟩
  · intro l
    by_cases h : l = j
    · have g : z l = v ++ v ++ w l := by simp [h,z,patch]
      rw [g,run_append,run_append,e]
      ext t
      simp
    simp [z,patch,h]
  intro ξ u
  have l : v <+: z (anchor p) := by
    refine ⟨v ++ w j,?_⟩
    simp [z,patch,j]
  refine u.visits k l ?_
  have t := run_inside A P v (.inl i)
  rw [e] at t
  simp only [Equiv.swap_apply_def,ite_true] at t
  exact t.symm

theorem Requests.via (a : Requests s ω A C X Y) (r : Short A d) (inside : F ⊆ A)
    (b : ∀ x ∈ F, Vacant s ω C x) (size : Fintype.card I ≤ F.card)
    (p' : p ∈ gates s ω A C) (hx : x ∈ A) :
    ∃ w : Code A, lengthOn (schedule s A ω) w ≤ 4*d*(Fintype.card I+1) ∧
      ∀ ξ, Applied s A C ω ξ w → (∀ i, dest s ξ A C (X i) = mirror (Y i)) ∧
        Visits s ξ A C p x := by
  obtain ⟨w,l,k⟩ := a.control r inside b size
  obtain ⟨z,t,c,e⟩ := detour p' r hx w
  exact ⟨z,by rw [Nat.mul_succ];omega,fun ξ v => ⟨k ξ z v c,e _ v⟩⟩

theorem through_bound (a : Fair s ω M) {E G : Set Sample}
    (t : ∀ᵐ ζ ∂law s, ζ ∈ E → ∃ A C, ∃ F : Finset Site, ∃ n h d p x, ∃ X Y : I → Point,
      Paper s ω ζ A M b n h r ∧ Short A d ∧ F ⊆ A ∧
      (∀ x ∈ F, Vacant s (replace (core M) ω ζ) C x) ∧ Fintype.card I ≤ F.card ∧
      Requests s (replace (core M) ω ζ) A C X Y ∧ 4*d*(Fintype.card I+1) ≤ r ∧
      p ∈ gates s (replace (core M) ω ζ) A C ∧ x ∈ A ∧
      ∀ η, Met s (replace (core M) ω ζ) (replace (core M) ω η) A M C X Y r →
        Visits s (replace (core M) ω η) A C p x → η ∈ G) :
    law s E ≤ (Named.value (Finset.univ : Finset (Block s × core M)) b)^r * law s G := by
  refine written_bound (b := b) (r := r) a ?_
  filter_upwards [t] with ζ hζ
  intro e
  obtain ⟨A,C,F,n,h,d,p,x,X,Y,k,f,i,v,u,z,g,j,q,w⟩ := hζ e
  obtain ⟨a,t,l⟩ := z.via f i v u j q
  exact ⟨A,C,n,h,a,k,t.trans g,fun η b => w η ⟨b.silent,(l _ b.applied).1,b.fixed,b.counts⟩
    (l _ b.applied).2⟩

end Cue
end Room
end Trace
end Toth
