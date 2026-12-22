module

public import Toth.Assigned
public import Toth.Recipe

/-! A family of connections through a physical room using silent sites in the room. -/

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

variable {F : Finset Site} {d : ℕ} {x : Site}

def Vacant (s : ℝ) (ω : Sample) (C : Set Site) (x : Site) : Prop :=
  x ∉ C ∧ ∀ i < pieces s, ∀ t, occurs (ω i) t → ¬adjacent x t.1

theorem unused (a : Vacant s ω C x) (hx : x ∈ A)
    (h : j ∈ schedule s A ω) :
    fire s A ω C j (.inl ⟨x,hx⟩) = .inl ⟨x,hx⟩ := by
  apply val_inj
  rw [fire_val h C]
  change action A C j (.inl x) = .inl x
  cases j with
  | none => exact ite_eq_right (fun u => a.1 u.2)
  | some g =>
    obtain ⟨i,_,f⟩ := member.mp h
    exact ring_far (a.2 _ i _ f)

variable {I : Type*} [Fintype I] {X Y : I → Point}

structure Requests (s : ℝ) (ω : Sample) (A : Finset Site) (C : Set Site)
    (X Y : I → Point) : Prop where
  key : ∀ i, X i ∈ gates s ω A C
  endKey : ∀ i, Y i ∈ gates s ω A C
  inj : Injective X
  ends : Injective Y

theorem Requests.control (a : Requests s ω A C X Y) (r : Short A d) (inside : F ⊆ A)
    (b : ∀ x ∈ F, Vacant s ω C x) (size : Fintype.card I ≤ F.card) :
    ∃ w : Code A, lengthOn (schedule s A ω) w ≤ 4*d*Fintype.card I ∧
      ∀ ξ z, Applied s A C ω ξ z →
      (∀ j, runWord (contact A (gates s ω A C)) (z j) = runWord (contact A (gates s ω A C)) (w j)) →
      ∀ i, dest s ξ A C (X i) = mirror (Y i) := by
  let v : I → Board s A ω C := fun i => .inr ⟨_,a.key i⟩
  let u : I → Board s A ω C := fun i => .inr ⟨_,a.endKey i⟩
  let t : F → Board s A ω C := fun z => .inl ⟨_,inside z.property⟩
  have iv : Injective v := fun _ _ e => a.inj (congrArg Subtype.val (Sum.inr.inj e))
  have iu : Injective u := fun _ _ e => a.ends (congrArg Subtype.val (Sum.inr.inj e))
  have it : Injective t := by
    intro x y e
    have h : (⟨_,inside x.property⟩ : A) = ⟨_,inside y.property⟩ := Sum.inl.inj e
    exact Subtype.ext (congrArg (fun z : A => z.val) h)
  have vt (x : F) : t x ∉ ribbon s A ω C ∧ ∀ j ∈ schedule s A ω, fire s A ω C j (t x) = t x :=
    ⟨onBoard _,fun _ m => unused (b _ x.property) _ m⟩
  obtain ⟨w,h,k⟩ := Panel.indexed (traced s A ω C) (r.net _) (unique ..)
    (fun _ => mem_exits.mpr ⟨_,rfl⟩) (fun _ => mem_exits.mpr ⟨_,rfl⟩) iv iu vt it
    (by simpa)
  refine ⟨w,h,fun ξ z f e i => ?_⟩
  have eq (x) : x ∈ gates s ω A C ↔ port s ξ A C x := by rw [f.1,mem_gates]
  have same (l : List (Option Pin)) :
      chain (contact A (gates s ω A C)) (fire s A ω C) z l =
      chain (contact A (gates s ω A C)) (fire s A ω C) w l := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [chain,chain,e,ih]
  have f' := f.exec
  rw [same] at f'
  exact (dest_realized f' eq ⟨_,a.key i⟩ ⟨_,a.endKey i⟩).mp (k i)

theorem Requests.plan (a : Requests s ω A C X Y) (r : Short A d) (inside : F ⊆ A)
    (b : ∀ x ∈ F, Vacant s ω C x) (size : Fintype.card I ≤ F.card) :
    ∃ w : Code A, lengthOn (schedule s A ω) w ≤ 4*d*Fintype.card I ∧
      ∀ ξ, Applied s A C ω ξ w → ∀ i, dest s ξ A C (X i) = mirror (Y i) := by
  obtain ⟨w,h,k⟩ := a.control r inside b size
  exact ⟨w,h,fun ξ f => k ξ w f fun _ => rfl⟩

end Cue
end Room
end Trace
end Toth
