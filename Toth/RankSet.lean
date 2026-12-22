module

public import Toth.LapCount

/-! Select the two split cycles together with the unchanged cycles of the rank witness. -/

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

structure RankSet (W : Finset Site) (x y : Site) (f : Site → Site)
    (n b k : ℕ) (α : ℝ) (T : Finset Loop) : Prop where
  score : 0 < α * vol n
  sub : T ⊆ pool f (cell n) W b (α * vol n)
  size : T.card = k+1
  left : loop f x ∈ T
  right : loop f y ∈ T
  diff : x ∉ loop f y
  hx : x ∈ cell n
  hy : y ∈ cell n
  px : 0 < minimalPeriod f x
  py : 0 < minimalPeriod f y

theorem rank_set (kW : covered m i W) (hx : x ∈ W) (hy : y ∈ W)
    (hk : 1 ≤ k) (r : RankRequest s m i b₀ k x y ω) :
    ∃ T, RankSet W x y (switched (plane s ω) x y) (m+i) b₀ k
      (rankShare s (m+i) b₀ k ω / penalty i) T := by
  let p := plane s ω
  let f := switched p x y
  let d := rankShare s (m+i) b₀ k ω
  let v := d/penalty i * vol (m+i)
  obtain ⟨L,u,e,w,C,fC,a,ha,g⟩ := r
  obtain ⟨g₁,g₂,_,o,both⟩ := g
  obtain ⟨xC,xi⟩ := Finset.mem_inter.mp g₁
  obtain ⟨yC,yi⟩ := Finset.mem_inter.mp g₂
  obtain ⟨hb,hp,ht⟩ := about (u fC) ha
  obtain ⟨N,mN⟩ : ∃ N : ℕ, minimalPeriod p a = N+1 := ⟨minimalPeriod p a-1,by
    change 0 < minimalPeriod p a at hp;omega⟩
  have z : C ⊆ loop p a := hb.ge
  have c := cut_loop mN (z xC) (z yC) o
  have S := (w _ fC).1
  have t := (w _ fC).2
  rw [weight_eq,cell_vol] at t
  obtain ⟨t₁,t₂⟩ := both W (S.small kW)
  have py := inside_count hx c
    (fun _ hz => (pos_loop (z (Finset.mem_inter.mp hz).1)).2) t₁ S.member t
  have px := outside_count hy mN c (fun _ hz => z (Finset.mem_inter.mp hz).1) t₂ S.member t
  obtain ⟨_,x₀,x₁⟩ := c.remaining (period_iff.mp mN).2
  have xb : minimalPeriod f x ≤ b₀ := x₁.trans (mN.ge.trans ht)
  have y₀ : 0 < minimalPeriod f y := by unfold f;rw [c.period];exact Nat.sub_pos_of_lt o
  have yb : minimalPeriod f y ≤ b₀ := by
    unfold f
    rw [c.period]
    exact (Nat.sub_le _ _).trans (c.stop.trans ((Nat.le_succ _).trans (mN.ge.trans ht)))
  let X := loop f x
  let Y := loop f y
  let T := insert X (insert Y (L.erase C))
  have xt : X ∈ T := Finset.mem_insert_self ..
  have yt : Y ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have low : L.card + 1 ≤ T.card :=
    pair_extra fC xC yC u
      (fun _ k n => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨n,k⟩)))
      (mem_self x₀) (mem_self y₀) c.misses xt yt
  have high : T.card ≤ L.card + 1 := by
    have b := (Finset.card_insert_le X (insert Y (L.erase C))).trans
      (Nat.succ_le_succ (Finset.card_insert_le Y (L.erase C)))
    rw [Finset.card_erase_of_mem fC] at b
    exact b.trans (by omega)
  refine ⟨T,mul_pos (div_pos (rank_pos u e hk) (penalty_pos _)) (vol_pos _),?_,
    by rw [← e];exact le_antisymm high low,xt,yt,c.misses,xi,yi,x₀,y₀⟩
  intro D hD
  rcases Finset.mem_insert.mp hD with rfl|g
  · exact Finset.mem_filter.mpr ⟨(present xi).mpr ⟨x₀,xb,Set.mem_univ _⟩,px⟩
  rcases Finset.mem_insert.mp g with rfl|z
  · exact Finset.mem_filter.mpr ⟨(present yi).mpr ⟨y₀,yb,Set.mem_univ _⟩,py⟩
  obtain ⟨kD,hD⟩ := Finset.mem_erase.mp z
  have v' {z : Site} (k : z ∈ C) (l : z ∈ D) : False :=
    kD ((about (u hD) l).1.symm.trans (about (u fC) k).1)
  exact preserved (v' xC) (v' yC) (u hD) (w _ hD).1 kW (w _ hD).2

theorem RankSet.roots (h : RankSet W x y f n b₀ k α T) :
    ∃ r : T → Site, (∀ i : T, r i ∈ i.val ∧ r i ∈ cell n ∧ r i ∈ ports W x y) ∧
      (∃ i, r i = x) ∧ ∃ i, r i = y := by
  let r (i : T) := if x ∈ i.val then x else if y ∈ i.val then y else
    Classical.choose (extract_root h.score (h.sub i.property))
  refine ⟨r,?_,⟨⟨_,h.left⟩,?_⟩,⟨⟨_,h.right⟩,?_⟩⟩
  · intro i
    unfold r
    split
    · exact ⟨by assumption,h.hx,.inr (.inl rfl)⟩
    split
    · exact ⟨by assumption,h.hy,.inr (.inr rfl)⟩
    obtain ⟨a,b,c⟩ := Classical.choose_spec (extract_root h.score (h.sub i.property))
    exact ⟨a,b,.inl c⟩
  · exact ite_eq_left (mem_self h.px)
  simp [r,h.diff,mem_self h.py]

theorem sampled_bound (r : 0 < α * vol n) (m : α * vol n ≤ (k:ℝ))
    (e : k ≤ d*l) : 0 < d ∧ α / d * vol n ≤ (l:ℝ) := by
  have t : 0 < k := Nat.cast_pos.mp (r.trans_le m)
  have g := Nat.pos_of_mul_pos_right (t.trans_le e)
  have b : 0 < (d:ℝ) := Nat.cast_pos.mpr g
  refine ⟨g,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ b,mul_comm (l:ℝ),← Nat.cast_mul]
  exact m.trans (Nat.cast_le.mpr e)

theorem later_loop (t : Models v W x y f F) (t' : Models v W x y g G)
    (u : a ∈ ports W x y) (h : Lap v F a P) (h' : Lap v G a Q)
    (m : 0 < α * vol n) (e : α * vol n ≤ (Corridor.score (observe v W I) P:ℝ))
    (z : Q.Sublist P) (w : Corridor.score (observe v W I) P ≤
      d * Corridor.score (observe v W I) Q)
    (k : minimalPeriod f a ≤ b₀) (l : b₀ + W.card ≤ b₁) (i : I ⊆ cell n) :
    0 < d ∧ contains g a (α/d) n b₁ ∧ α/d * vol n ≤ count (cell n) (loop g a) := by
  obtain ⟨r,e⟩ := sampled_bound m e w
  rw [t'.score u h'] at e
  have f : α/d * vol n ≤ count (cell n) (loop g a) := e.trans (Nat.cast_le.mpr
    (Finset.card_le_card (Finset.sdiff_subset.trans (Finset.inter_subset_inter (Finset.Subset.refl _) i))))
  refine ⟨r,⟨t'.period u h',f.trans ?_,(later_card t t' u h h' z).trans
    ((Nat.add_le_add_right k _).trans l)⟩,f⟩
  rw [Cycles.count,← loop_card]
  exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)

end Cover
end Bands
end Marks
end Toth
