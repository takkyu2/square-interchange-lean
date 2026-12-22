module

public import Toth.RankSet

/-! Turn the simultaneous return itineraries into a lower bound on the next rank. -/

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

theorem distinct_after (t : Models v W x y g G)
    {K : Type} {r : K → Site} {M : K → List Point}
    (u : ∀ i, r i ∈ ports W x y) (m : ∀ i, Lap v G (r i) (M i)) (e : Corridor.Separate M) :
    Injective (fun i => loop g (r i)) := by
  intro i j w
  by_contra k
  change loop g (r i) = loop g (r j) at w
  have h : r i ∈ loop g (r j) := w ▸ mem_self (t.period (u i) (m i))
  exact List.disjoint_left.mp (e.2 i j k) (Corridor.Trip.begin (m i))
    ((t.member (u j) (m j) (u i)).mpr h)

theorem RankSet.guide (t : RankSet (slide v D) x y f n b₀ k α T)
    (m : Models v (slide v D) x y f (beforeCut s D v x y ω))
    (w : b₀ + (slide v D).card ≤ b₁) (hk : k < 64)
    (o : ∀ ξ (d : ℕ), ((∀ i, Regular (ξ i)) → 0 < d ∧
        Raises (plane s (shift (-v) ξ)) x y (α/d) n b₁ k) → ξ ∈ Y d) :
    Guided s D (x-v) (y-v) univ (Equiv.swap (stamp v x) (stamp v y)) Y 1 ω := by
  obtain ⟨r,e,⟨i,hi⟩,⟨j,hj⟩⟩ := t.roots
  let J : Itineraries := ⟨T,inferInstance,by rw [Fintype.card_coe,t.size];exact hk,
    fun i => checkpoints v {r i},fun i => stamp v (r i),fun i => stamp v (r i),
    observe v (slide v D) (cell n)⟩
  have z (u : T) := about (Finset.mem_filter.mp (t.sub u.property)).1 (e u).1
  choose L a using fun u : T => m.lap (e u).2.2 (z u).2.1
  have h : Corridor.Separate L := by
    refine ⟨fun u => Corridor.Trip.nodup (a u),?_⟩
    intro u v b
    exact m.distinct (e u).2.2 (e v).2.2 (a u) (a v) fun k =>
      b (Subtype.ext ((z u).1.symm.trans (k.trans (z v).1)))
  refine ⟨J,L,fun _ => observe_exterior,h,a,?_⟩
  intro ξ d M k₀ r₀
  rw [one_mul]
  apply o
  intro g₀
  let g := plane s (shift (-v) ξ)
  have m' := models_after g₀ s D v x y
  have t₀ (u : T) : Lap v (afterCut s D v x y ξ) (r u) (M u) := r₀ u
  have t₁ (u : T) : 0 < d ∧ contains g (r u) (α/d) n b₁ ∧
      α/d * vol n ≤ Cycles.count (cell n) (loop g (r u)) := by
    refine later_loop (I := cell n) m m' (e u).2.2 (a u) (t₀ u) t.score ?_
      (k₀ u).1 (k₀ u).2.2 (z u).2.2 w (Finset.Subset.refl _)
    rw [m.score (e u).2.2 (a u),(z u).1]
    exact (Finset.mem_filter.mp (t.sub u.property)).2
  let P := Finset.univ.image (fun u : T => loop g (r u))
  refine ⟨(t₁ i).1,hi ▸ (t₁ i).2.1,hj ▸ (t₁ j).2.1,P,?_,?_,?_⟩
  · intro C hC
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hC
    exact (present (e u).2.1).mpr ⟨(t₁ u).2.1.1,(t₁ u).2.1.2.2,mem_univ _⟩
  · have t₂ : Corridor.Separate M := h.reduce (fun u => (k₀ u).1)
    have a' := distinct_after m' (r := r) (fun u => (e u).2.2) t₀ t₂
    unfold P
    rw [Finset.card_image_of_injective _ a',Finset.card_univ,Fintype.card_coe,t.size]
  intro C hC
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hC
  exact (t₁ u).2.2

end Cover
end Bands
end Marks
end Toth
