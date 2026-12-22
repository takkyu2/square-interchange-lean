module

public import Toth.ArcSet

/-! Recover the active portion of the shortened arm and the length of its detached loop. -/

@[expose] public section
noncomputable section

open Classical Function Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace Toth
namespace Marks
namespace Bands
namespace Cover

open Cycles Trace Trace.Room Excursion Transit
open Trace.Room.Account Trace.Room.Account.Tube.Passage

variable {s : ℝ} {ω ξ : Sample} {D W I J : Finset Site} {A B U V : Set Site}
  {p q z : Point} {x y v a b u w : Site} {m i n j k r h d l N H : ℕ}
  {P Q R : List Point} {f g σ : Site → Site} {φ : Point → Point}
  {F G : Point → Point → Prop} {Y : ℕ → Set Sample} {η : Mask} {α β δ : ℝ}

variable {T : Finset Loop} {C : Loop} {b₀ b₁ stop : ℕ}

theorem arm_later (c : ArcSet W x y f η n b₀ α a l)
    (t : Models v W x y f F) (t' : Models v W x y (plane s ξ) G)
    (r : Injective f) (r' : Proper s (ξ,η)) (u : η ∈ dark W)
    (h : Arm v F η a b P) (h' : Arm v G η a b Q)
    (e : Corridor.Shorter (fun z => z = stamp v x ∨ z = stamp v y)
      (observe v W ((cell n).erase a)) d P Q) :
    α/d ≤ percentage s (cell n) x (ξ,η) := by
  obtain ⟨k,g⟩ := t'.completed u c.first.1.1 h'
  have x₀ := t.in_arm u c.first h (show x ∈ ports W x y from .inr (.inl rfl)) r c.mem
  have x₁ := t'.arm_mem u g h' (.inr (.inl rfl)) (mid_ne c.first c.mem)
    (e.2.1 _ x₀ (.inl rfl))
  have j : starts s a x (ξ,η) := (starts_iff r').mpr ⟨_,g,x₁⟩
  have m := e.2.2
  rw [t.arm_score u c.first h r,t'.arm_score u g h' r'.1.injective] at m
  rw [percentage,ite_eq_left j.1,j.2,crew_card,cell_vol,le_div_iff₀ (vol_pos n)]
  apply (sampled_bound c.score c.obs m).2.trans
  apply Nat.cast_le.mpr
  refine Finset.card_le_card fun z hz => ?_
  obtain ⟨i,_⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨s₀,b₀⟩ := Finset.mem_inter.mp i
  exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp b₀).2,(starts_iff r').mpr ⟨_,g,s₀⟩⟩

theorem ArcSet.guide (c : ArcSet (slide v D) x y f η n b₀ α a l)
    (t : Models v (slide v D) x y f (beforeCut s D v x y ω))
    (r : Injective f) (u : η ∈ dark (slide v D))
    (w : b₀ + (slide v D).card ≤ b₁)
    (o : ∀ ξ (d : ℕ), ((∀ i, Regular (ξ i)) → Proper s (shift (-v) ξ,η) →
      0 < d ∧ Divides s (shift (-v) ξ,η) x y (α/d) n b₁) → ξ ∈ Y d) :
    Guided s D (x-v) (y-v) univ (Equiv.swap (stamp v x) (stamp v y)) Y 1 ω := by
  let W := slide v D
  let b := f^[l+1] a
  have y₀ : y ∈ ports W x y := .inr (.inr rfl)
  obtain ⟨P,h⟩ := t.arm u c.first
  obtain ⟨Q,k⟩ := t.lap y₀ c.closed
  let J : Itineraries := ⟨Bool,inferInstance,by simp,
    fun i => if i then checkpoints v {y} else checkpoints v (markedBy η),
    fun i => if i then stamp v y else stamp v a,
    fun i => if i then stamp v y else stamp v b,
    observe v W ((cell n).erase a)⟩
  let L : Bool → List Point := fun i => if i then Q else P
  have f₀ := t.disjoint_arm u c.first h k c.darkLoop
  have f₁ : Corridor.Separate L := by
    constructor
    · rintro (_|_)
      · exact Corridor.Trip.nodup h
      exact Corridor.Trip.nodup k
    rintro (_|_) (_|_) d <;> first | exact (d rfl).elim | exact f₀ | exact f₀.symm
  have f₂ : J.follows s D (x-v) (y-v) univ (Equiv.swap (stamp v x) (stamp v y)) ω L := by
    rintro (_|_)
    · exact h
    exact k
  refine ⟨J,L,fun _ => observe_exterior,f₁,f₂,?_⟩
  intro ξ d M h₀ h₁
  rw [one_mul]
  apply o
  intro g g₀
  have t' := models_after g s D v x y
  have k' : Lap v (afterCut s D v x y ξ) y (M true) := h₁ true
  have h' : Arm v (afterCut s D v x y ξ) η a b (M false) := h₁ false
  have v₀ : α * vol n ≤ (Corridor.score (observe v W ((cell n).erase a)) Q:ℝ) := by
    rw [t.score y₀ k]
    exact c.pts
  obtain ⟨d₀,h₂,_⟩ := later_loop t t' y₀ k k' c.score v₀ (h₀ true).1 (h₀ true).2.2
    c.small w (Finset.erase_subset ..)
  exact ⟨d₀,h₂,arm_later c t t' r g₀ u h h' (h₀ false)⟩

end Cover
end Bands
end Marks
end Toth
