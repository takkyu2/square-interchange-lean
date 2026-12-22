module

public import Toth.MarkedTrips

/-! After cutting a marked interval, the detached cycle is dark and both pieces have large exterior counts. -/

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

theorem dark_split (c : Cutting f a x y i j n) (k : Arc f η a n) :
    ∀ z ∈ loop (switched f x y) y, η z = false := by
  intro z e
  obtain ⟨b,t,rfl⟩ := Finset.mem_image.mp e
  rw [Finset.mem_range,c.period] at t
  have := c.stop
  cases b with
  | zero =>
    rw [iterate_zero_apply,← c.right,show j = j-1+1 by omega]
    exact k.1.2 _ (by omega)
  | succ b =>
    rw [c.round _ (by omega)]
    exact k.1.2 _ (by omega)

theorem visible.erase (t : visible W I α C) (h : a ∉ C) : visible W (I.erase a) α C := by
  apply t.trans
  refine Nat.cast_le.mpr (Finset.card_le_card (Finset.sdiff_subset_sdiff ?_ (Finset.Subset.refl _)))
  intro z e
  obtain ⟨k,l⟩ := Finset.mem_inter.mp e
  exact Finset.mem_inter.mpr ⟨k,Finset.mem_erase.mpr ⟨by rintro rfl;contradiction,l⟩⟩

structure ArcSet (W : Finset Site) (x y : Site) (f : Site → Site) (η : Mask)
    (n b : ℕ) (α : ℝ) (a : Site) (l : ℕ) : Prop where
  score : 0 < α * vol n
  first : Arc f η a l
  mem : x ∈ Marks.middle f a l
  obs : visible W ((cell n).erase a) (α * vol n) (Marks.middle f a l)
  closed : 0 < minimalPeriod f y
  small : minimalPeriod f y ≤ b
  darkLoop : ∀ z ∈ loop f y, η z = false
  pts : visible W ((cell n).erase a) (α * vol n) (loop f y)

theorem arc_set (kW : covered m i W) (hx : x ∈ W) (hy : y ∈ W)
    (p : Proper s (ω,η)) (e : (ω,η) ∉ banned s x W b₀)
    (r : ArcRequest s m i x y (ω,η)) :
    ∃ a l, ArcSet W x y (switched (plane s ω) x y) η (m+i) b₀
      (percentage s (cell (m+i)) x (ω,η)/penalty i) a l := by
  let I := cell (m+i)
  obtain ⟨a,t,g₁,g₂,_,o,both⟩ := r
  let K := crew s a I (ω,η)
  have j : starts s a x (ω,η) := (Finset.mem_filter.mp g₁).2
  have xp : percentage s I x (ω,η) = K.card/vol (m+i) := by
    rw [percentage,ite_eq_left j.1,j.2,crew_card,cell_vol]
  have v : (ω,η) ∉ far s x b₀ := fun k => e (.inr k)
  obtain ⟨n,ha,hx'⟩ := (starts_iff p).mp j
  have u : K ⊆ Marks.middle (plane s ω) a n := crew_in p ha
  have c := cut_middle ha p.1.injective hx' (u g₂) o
  have ep (z) (m : z ∈ K) := pos_middle ha (u m)
  have hs := c.short (ep _ g₁).1 rfl ha v
  obtain ⟨t₁,t₂⟩ := both W (t.small kW)
  have py := inside_count hx c (fun _ hz => (ep _ hz).2.2) t₁ t.member xp.le
  have h₀ := dark_split c ha
  have l₀ := ep _ g₁
  have px := c.exterior l₀.2.1 l₀.1 (.inl le_rfl)
  rw [l₀.2.2] at px
  have d : 0 < percentage s I x (ω,η) := by
    rw [xp]
    exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x,g₁⟩)) (vol_pos _)
  refine ⟨a,_,mul_pos (div_pos d (penalty_pos i)) (vol_pos _),c.arc ha,px,?_,
    by rw [c.period];exact Nat.sub_pos_of_lt o,c.period.le.trans hs,h₀,
    py.erase (fun t => Bool.false_ne_true ((h₀ _ t).symm.trans ha.1.1))⟩
  refine visible.erase ?_ (fun h => mid_ne (c.arc ha) h rfl)
  apply (enough.dilute t₂ xp.le).trans
  apply Nat.cast_le.mpr
  refine Finset.card_le_card fun z hz => ?_
  obtain ⟨gz,l⟩ := out_right hy c (fun _ h => (ep _ h).2.2) hz
  obtain ⟨b₀,b₁,u⟩ := ep z gz
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨u ▸ c.exterior b₁ b₀ l,t.member gz⟩,
    (Finset.mem_sdiff.mp hz).2⟩

end Cover
end Bands
end Marks
end Toth
