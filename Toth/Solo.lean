module

public import Toth.Cycles

/-! One reader per singly marked loop. The calculation uses only the marks in the window. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Cycles


def solo (I C : Finset Site) (x : Site) (ξ : Mask) :=
  ξ x = true ∧ ∀ y ∈ C ∩ I, y ≠ x → ξ y = false

def readPay (E : Set Loop) (G : Loop → ℝ) : Pay :=
  fun x _ y M => if y = x ∧ insert x M ∈ E then G (insert x M) else 0

def test (π : Site → Site) (I : Finset Site) (b : ℕ) (E : Set Loop) (G : Loop → ℝ)
    (x : Site) (ξ : Mask) :=
  reward (Iio b) (readPay E G) π (select I ξ) x

variable {π : Site → Site} {I C : Finset Site} {x y : Site} {n b : ℕ}
    {ξ : Mask} {E : Set Loop} {s t : ℝ}

theorem self_iff (hx : x ∈ I) :
    (Arc π (select I ξ) x n ∧ π^[n+1] x = x) ↔
      minimalPeriod π x = n+1 ∧ solo I (loop π x) x ξ := by
  constructor
  · rintro ⟨h,e⟩
    have he := period_iff.mpr ⟨h.1.long,e⟩
    refine ⟨he,by simpa [select,hx] using h.1.1,?_⟩
    intro y hy hne
    obtain ⟨hc,hm⟩ := Finset.mem_inter.mp hy
    rw [loop_eq he] at hc
    obtain ⟨i,hi,rfl⟩ := mem_middle.mp ((Finset.mem_insert.mp hc).resolve_left hne)
    have hk := h.1.2 i hi
    unfold select at hk
    rwa [ite_eq_left (show π^[i+1] x ∈ (↑I : Set Site) from hm)] at hk
  rintro ⟨h,k⟩
  have he := period_iff.mp h
  refine ⟨⟨⟨by simp [select,hx,k.1],?_⟩,by simp [select,he.2,hx,k.1]⟩,he.2⟩
  intro i hi
  by_cases hm : π^[i+1] x ∈ I
  · have hc : π^[i+1] x ∈ loop π x := by
      rw [loop_eq h]
      exact Finset.mem_insert_of_mem (mem_middle.mpr ⟨i,hi,rfl⟩)
    exact (ite_eq_left hm).trans (k.2 _ (Finset.mem_inter.mpr ⟨hc,hm⟩) (he.1 i hi))
  exact ite_eq_right hm

theorem read_value (π : Site → Site) (b : ℕ) (E : Set Loop) (G : Loop → ℝ)
    (hx : x ∈ I) (ξ : Mask) : test π I b E G x ξ =
      if loop π x ∈ loops π I b E ∧ solo I (loop π x) x ξ then G (loop π x) else 0 := by
  unfold test
  split
  · rename_i h
    obtain ⟨a,k,d⟩ := (present hx).mp h.1
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
    obtain ⟨hu,hv⟩ := (self_iff (π := π) (n := n) hx).mpr ⟨hn,h.2⟩
    rw [hu.reward_eq (show n ∈ Iio b from by change n < b; omega),readPay,← loop_eq hn,
      ite_eq_left ⟨hv,d⟩]
  rename_i h
  unfold reward
  split
  · rename_i he
    obtain ⟨hb,hk⟩ := he.choose_spec
    change he.choose < b at hb
    unfold readPay
    refine ite_eq_right fun ⟨e,d⟩ => ?_
    obtain ⟨hu,hv⟩ := (self_iff hx).mp ⟨hk,e⟩
    exact h ⟨(present hx).mpr ⟨by omega,by omega,by rwa [loop_eq hu]⟩,hv⟩
  rfl

def perLoop (I C : Finset Site) (G : Loop → ℝ) (ξ : Mask) : ℝ :=
  ∑ x ∈ C ∩ I, if solo I C x ξ then G C else 0

def wins (s : ℝ) (I : Finset Site) (b : ℕ) (E : Set Loop) (G : Loop → ℝ) (w : World) :=
  ∑ x : ↥I, test (plane s w.1) I b E G x.val w.2

theorem sum_test (π : Site → Site) (I : Finset Site) (b : ℕ) (E : Set Loop)
    (G : Loop → ℝ) (ξ : Mask) :
    (∑ x : ↥I, test π I b E G x.val ξ) =
      ∑ C ∈ loops π I b E, perLoop I C G ξ := by
  let L := loops π I b E
  let S := L.biUnion fun C => C ∩ I
  let f := fun x => test π I b E G x ξ
  have sub : S ⊆ I := by
    intro x hx
    obtain ⟨_,_,k⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp k).2
  rw [Finset.sum_coe_sort I f,← Finset.sum_subset sub (f := f) (by
    intro x hx he
    unfold f
    rw [read_value π b E G hx,ite_eq_right]
    rintro ⟨hm,_⟩
    exact he (Finset.mem_biUnion.mpr ⟨_,hm,Finset.mem_inter.mpr
      ⟨mem_self ((present hx).mp hm).1,hx⟩⟩))]
  unfold S L
  rw [Finset.sum_biUnion (separate_inside ..)]
  refine Finset.sum_congr rfl fun C hC => Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨he,hx⟩ := Finset.mem_inter.mp hx
  unfold f
  rw [read_value π b E G hx,(about hC he).1]
  simp only [hC,true_and]

theorem wins_eq (s : ℝ) (I : Finset Site) (b : ℕ) (E : Set Loop)
    (G : Loop → ℝ) (w : World) :
    wins s I b E G w = ∑ C ∈ loops (plane s w.1) I b E, perLoop I C G w.2 :=
  sum_test ..

theorem solo_meas (I C : Finset Site) (x : Site) : Measurable (solo I C x) :=
  ((measurable_pi_apply x).eq_const true).and (Measurable.forall fun y => measurable_const.imp
    (measurable_const.imp ((measurable_pi_apply y).eq_const false)))

theorem solo_unique (hx : x ∈ C ∩ I) (a : solo I C x ξ) (d : solo I C y ξ) : y = x :=
  by_contra fun h => Bool.false_ne_true ((d.2 _ hx (Ne.symm h)).symm.trans a.1)

theorem solo_prob (ht : 1 ≤ t) (hx : x ∈ C ∩ I) :
    (fieldLaw t).real {ξ | solo I C x ξ} = t⁻¹ * (1-t⁻¹)^((C ∩ I).card - 1) := by
  let V := C ∩ I
  let u := fun y : Site => if y = x then true else false
  have eq : {ξ | solo I C x ξ} = (↑V : Set Site).pi (fun y => {u y}) := by
    ext ξ
    simp only [Set.mem_pi,Finset.mem_coe,mem_singleton_iff,mem_ofPred_eq]
    constructor
    · intro h y hy
      by_cases e : y = x
      · simp [u,e,h.1]
      simp [u,e,h.2 y hy e]
    intro h
    exact ⟨by simpa [u] using h x hx,fun y hy e => by simpa [u,e] using h y hy⟩
  rw [eq,measureReal_def,fieldLaw,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    ENNReal.toReal_prod,← Finset.mul_prod_erase V _ hx]
  have a (y : Site) : ((coin t) {u y}).toReal = prob t (u y) := coin_prob ht _
  have e : ∏ y ∈ V.erase x, ((coin t) {u y}).toReal = ∏ _ ∈ V.erase x, (1-t⁻¹) :=
    Finset.prod_congr rfl fun y hy => by rw [a]; simp [prob,u,(Finset.mem_erase.mp hy).1]
  rw [e,Finset.prod_const,Finset.card_erase_of_mem hx,a]
  simp [u,prob]


def chance (t : ℝ) (I C : Finset Site) :=
  count I C * t⁻¹ * (1-t⁻¹)^((C ∩ I).card-1)

theorem perLoop_mean (ht : 1 ≤ t) (G : Loop → ℝ) (I C : Finset Site) :
    Integrable (perLoop I C G) (fieldLaw t) ∧
      (∫ ξ, perLoop I C G ξ ∂fieldLaw t) = chance t I C * G C := by
  have hi (x : Site) : Integrable (fun ξ => if solo I C x ξ then G C else 0)
      (fieldLaw t) := (integrable_const (G C)).indicator (solo_meas I C x).setOf
  refine ⟨integrable_finsetSum _ fun x _ => hi x,?_⟩
  unfold perLoop
  rw [integral_finsetSum _ fun x _ => hi x]
  have e (x) (hx : x ∈ C ∩ I) :
      (∫ ξ, (if solo I C x ξ then G C else 0) ∂fieldLaw t) =
        t⁻¹ * (1-t⁻¹)^((C ∩ I).card-1) * G C := by
    change (∫ ξ, {ξ | solo I C x ξ}.indicator (fun _ => G C) ξ ∂fieldLaw t) = _
    rw [integral_indicator_const _ (solo_meas ..).setOf,smul_eq_mul,solo_prob ht hx]
  rw [Finset.sum_congr rfl e,Finset.sum_const,nsmul_eq_mul]
  simp only [chance,count,mul_assoc]

theorem mean_wins (s : ℝ) (ht : 1 ≤ t) (I : Finset Site) (b : ℕ) (E : Set Loop)
    (G : Loop → ℝ) (ω : Sample) :
    (∫ ξ, wins s I b E G (ω,ξ) ∂fieldLaw t) =
      ∑ C ∈ loops (plane s ω) I b E, chance t I C * G C := by
  simp only [wins_eq]
  rw [integral_finsetSum _ (fun C _ => (perLoop_mean ht G I C).1)]
  exact Finset.sum_congr rfl fun C _ => (perLoop_mean ht G I C).2


theorem wins_concentrated (hs : 0 < s) (ht : 1 ≤ t) (I : Finset Site)
    (b : ℕ) (E : Set Loop) : Concentrated (joint s t) (wins s I b E (fun _ => 1)) := by
  let W := fun x : ↥I => payout s I (Iio b) (readPay E (fun _ => 1)) x.val
  refine Concentrated.of_bits (X := W) (fun _ => payout_meas ..) ?_
    (reader_volume hs ht b I I zero_le_one ?_)
  · intro x w
    change test (plane s w.1) I b E (fun _ => 1) x.val w.2 = 0 ∨
      test (plane s w.1) I b E (fun _ => 1) x.val w.2 = 1
    rw [read_value _ _ _ _ x.prop]
    split <;> simp
  intro x n y M
  unfold readPay
  split <;> simp

def marks (s t : ℝ) (I : Finset Site) (b : ℕ) (E : Set Loop) (ω : Sample) :=
  ∑ C ∈ loops (plane s ω) I b E, chance t I C

theorem marks_concentrated (hs : 0 < s) (ht : 1 ≤ t) (I : Finset Site)
    (b : ℕ) (E : Set Loop) : Concentrated (law s) (marks s t I b E) := by
  have eq : marks s t I b E = fun ω =>
      ∫ ξ, wins s I b E (fun _ => 1) (ω,ξ) ∂fieldLaw t := by
    funext ω
    simp only [marks,mean_wins s ht,mul_one]
  rw [eq]
  exact Concentrated.marginal (ν := fieldLaw t) (wins_concentrated hs ht I b E)

theorem mean_unmark (hs : 0 < s) (ht : 1 ≤ t) (I : Finset Site)
    (b : ℕ) (E : Set Loop) :
    (∫ w, wins s I b E (fun _ => 1) w ∂joint s t) =
      ∫ ω, marks s t I b E ω ∂law s := by
  rw [joint,integral_prod _ (wins_concentrated hs ht I b E).finite]
  simp only [marks,mean_wins s ht,mul_one]


end Cycles
end Marks
end Toth
