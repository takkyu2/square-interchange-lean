module

public import Toth.ArcSplit

/-! The induced permutation on the set of marks in infinite volume. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

variable {π ρ : Site → Site} {ξ : Mask} {x y a : Site} {i j n : ℕ}
  {s t : ℝ} {w : World}

theorem arc_exists (h : ξ x = true) (a : Seen π ξ (π x)) : ∃ n, Arc π ξ x n := by
  unfold Seen at a
  exact ⟨Nat.find a,⟨h,fun i hi => Bool.eq_false_iff.mpr (Nat.find_min a hi)⟩,Nat.find_spec a⟩

def Marked (π : Site → Site) (ξ : Mask) := ∀ x, ξ x = true → ∃ n, Arc π ξ x n

theorem marked_law (ht : 1 ≤ t) (h : Injective π) : ∀ᵐ ξ ∂fieldLaw t, Marked π ξ := by
  apply ae_all_iff.mpr
  intro x
  by_cases e : InfiniteAt π x
  · have i : InfiniteAt π (π x) := by
      intro n hn
      apply e n
      exact h (by rwa [← iterate_succ_apply' π (n+1) x,iterate_succ_apply])
    filter_upwards [seen_infinite ht h i] with ξ k
    exact fun u => arc_exists u k
  simp only [InfiniteAt,not_forall,not_not] at e
  obtain ⟨n,hn⟩ := e
  exact ae_of_all _ fun ξ u => arc_exists u ⟨n,by rw [← iterate_succ_apply,hn,u]⟩

theorem marked_plane (hs : 0 < s) (ht : 1 ≤ t) :
    ∀ᵐ w ∂joint s t, Marked (plane s w.1) w.2 := by
  have m : Measurable (fun w : World => Marked (plane s w.1) w.2) :=
    Measurable.forall fun x => (measurable_snd.eval.eq_const true).imp
      (Measurable.exists fun n => arc_meas (fun y => (measurable_plane s y).comp measurable_fst)
        measurable_snd x n)
  refine (Measure.ae_prod_iff_ae_ae m.setOf).mpr ?_
  filter_upwards [(construction s hs).2.2] with ω h
  exact marked_law ht h.1.1

theorem Arc.reverse (k : Arc π ξ x n) (h : LeftInverse ρ π) :
    Arc ρ ξ (π^[n+1] x) n := by
  refine ⟨⟨k.2,fun j hj => ?_⟩,by rw [h.iterate _ _]; exact k.1.1⟩
  rw [past_of_image h x (by omega),show n+1-(j+1) = n-j-1+1 by omega]
  exact k.1.2 _ (by omega)

theorem Marked.left (k : Marked π ξ) (h : LeftInverse ρ π) :
    LeftInverse (fun a => point ρ ξ a true) (fun a => point π ξ a true) := by
  intro a
  dsimp only
  by_cases e : ξ a = true
  · obtain ⟨n,p⟩ := k a e
    rw [p.end_eq,(p.reverse h).end_eq,h.iterate _ _]
  have b (f : Site → Site) : point f ξ a true = a := by
    by_contra v
    obtain ⟨_,l⟩ := moved_iff.mp v
    exact e l.2.1
  rw [b,b]

structure Complete (s : ℝ) (w : World) : Prop where
  inv : Proper s w
  forward_ok : Marked (plane s w.1) w.2
  backward_ok : Marked (plane s (flip s w).1) w.2

theorem complete (hs : 0 < s) (ht : 1 ≤ t) : ∀ᵐ w ∂joint s t, Complete s w := by
  filter_upwards [proper hs t,marked_plane hs ht,
    (measure_flip s t).quasiMeasurePreserving.ae (marked_plane hs ht)] with w a b c
  exact ⟨a,b,c⟩

theorem Complete.bij (h : Complete s w) : Bijective fun x => forward s true x w :=
  ⟨(h.forward_ok.left h.inv.1).injective,(h.backward_ok.left h.inv.2).surjective⟩

theorem Uses.matching (h : Uses π ξ a n) (hf : Injective π)
    (hi : i ≤ n) (hj : j ≤ n) (eq : π^[i] a = π^[j] a) : i = j :=
  long_distinct hf h.long (show i ∈ Finset.range (n+1) from Finset.mem_range.mpr (by omega))
    (show j ∈ Finset.range (n+1) from Finset.mem_range.mpr (by omega)) eq

def switched (π : Site → Site) (x y : Site) := π ∘ Equiv.swap x y

theorem not_touched (h : ∀ j < n, π^[j] a ≠ x ∧ π^[j] a ≠ y) :
    (switched π x y)^[n] a = π^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih (fun _ l => h _ (by omega)),iterate_succ_apply' π,switched,
      comp_apply,Equiv.swap_apply_of_ne_of_ne (h n (by omega)).1 (h n (by omega)).2]

theorem Arc.unchanged (h : Arc π ξ a n) (hx : ξ x = false) (hy : ξ y = false)
    (kx : x ∉ middle π a n) (ky : y ∉ middle π a n) :
    point (switched π x y) ξ a true = point π ξ a true := by
  have e (i : ℕ) (hi : i ≤ n+1) : (switched π x y)^[i] a = π^[i] a := by
    apply not_touched
    rintro (_|j) hj
    · exact ⟨fun u => Bool.false_ne_true (hx.symm.trans
        ((congrArg ξ u).symm.trans h.1.1)),fun u => Bool.false_ne_true (hy.symm.trans
        ((congrArg ξ u).symm.trans h.1.1))⟩
    exact ⟨fun u => kx (mem_middle.mpr ⟨j,by omega,u⟩),
      fun u => ky (mem_middle.mpr ⟨j,by omega,u⟩)⟩
  have k : Arc (switched π x y) ξ a n :=
    ⟨⟨h.1.1,fun j hj => by rw [e _ (by omega),h.1.2 j hj]⟩,by rw [e _ le_rfl,h.2]⟩
  rw [k.end_eq,h.end_eq,e _ le_rfl]

theorem Arc.swap_end {b : Site} {m : ℕ} (h : Arc π ξ a n) (k : Arc π ξ b m)
    (hp : Injective π) (ha : a ≠ b) (px : x ∈ middle π a n) (py : y ∈ middle π b m) :
    point (switched π x y) ξ a true = point π ξ b true := by
  obtain ⟨i,hi,rfl⟩ := mem_middle.mp px
  obtain ⟨j,hj,rfl⟩ := mem_middle.mp py
  let τ := switched π (π^[i+1] a) (π^[j+1] b)
  have pre (u : ℕ) (hu : u ≤ i+1) : τ^[u] a = π^[u] a := by
    apply not_touched
    intro l hl
    exact ⟨fun e => (show l ≠ i+1 by omega) (h.1.matching hp (by omega) hi e),
      fun e => ha ((h.1.mono (by omega : l ≤ n)).disjoint (k.1.mono hj) hp e)⟩
  have post (u : ℕ) (hu : u ≤ m-j-1) : τ^[i+1+u+1] a = π^[j+1+u+1] b := by
    induction u with
    | zero =>
      rw [Nat.add_zero,Nat.add_zero,iterate_succ_apply',pre _ le_rfl,
        iterate_succ_apply' π (j+1) b]
      exact congrArg π (Equiv.swap_apply_left _ _)
    | succ u ih =>
      rw [show i+1+(u+1) = i+1+u+1 by omega,show j+1+(u+1) = j+1+u+1 by omega,
        iterate_succ_apply',ih (by omega),iterate_succ_apply' π (j+1+u+1) b]
      have r : j+1+u+1 ≤ m := by omega
      have e : π^[j+1+u+1] b ≠ π^[i+1] a :=
        fun v => ha ((h.1.mono hi).disjoint (k.1.mono r) hp v.symm)
      have f : π^[j+1+u+1] b ≠ π^[j+1] b :=
        fun v => (show j+1+u+1 ≠ j+1 by omega) (k.1.matching hp r hj v)
      exact congrArg π (Equiv.swap_apply_of_ne_of_ne e f)
  have last : τ^[i+1+(m-j-1)+1] a = π^[m+1] b := by
    rw [post _ le_rfl,show j+1+(m-j-1) = m by omega]
  have t : Arc τ ξ a (i+1+(m-j-1)) := by
    refine ⟨⟨h.1.1,fun l hl => ?_⟩,by rw [last,k.2]⟩
    by_cases he : l ≤ i
    · rw [pre _ (by omega),h.1.2 l (by omega)]
    rw [show l = i+1+(l-i-1) by omega,post _ (by omega),k.1.2 _ (by omega)]
  exact t.end_eq.trans (last.trans k.end_eq.symm)

end Marks
end Toth
