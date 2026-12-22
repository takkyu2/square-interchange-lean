module

public import Toth.Segments

/-! Records of the open intervals between marks, including returns to the starting mark. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

variable {π ρ : Site → Site} {ξ η : Mask} {x y z : Site} {n m : ℕ}

/-- The vertex at step n uses its outgoing row. -/
def Uses (π : Site → Site) (ξ : Mask) (x : Site) (n : ℕ) : Prop :=
  ξ x = true ∧ ∀ j < n, ξ (π^[j+1] x) = false

def Arc (π : Site → Site) (ξ : Mask) (x : Site) (n : ℕ) : Prop :=
  Uses π ξ x n ∧ ξ (π^[n+1] x) = true

theorem Uses.mono (h : Uses π ξ x n) (hm : m ≤ n) : Uses π ξ x m :=
  ⟨h.1,fun _ hj => h.2 _ (hj.trans_le hm)⟩

theorem Uses.long (h : Uses π ξ x n) : Long π x n := by
  intro i hi e
  have q := h.2 i hi
  rw [e,h.1] at q
  contradiction

theorem Uses.back (h : Uses π ξ x n) (k : Uses π ξ y m)
    (hf : Injective π) (e : π^[n] x = π^[m] y) (hm : m ≤ n) : n = m := by
  by_contra l
  have eq : n = m + (n-m-1+1) := by omega
  rw [eq,iterate_add_apply] at e
  have u := h.2 (n-m-1) (by omega)
  rw [hf.iterate m e,k.1] at u
  contradiction

theorem Uses.disjoint (h : Uses π ξ x n) (k : Uses π ξ y m)
    (hf : Injective π) (e : π^[n] x = π^[m] y) : x = y := by
  have l : n = m := (le_total m n).elim (h.back k hf e) (fun a => (k.back h hf e.symm a).symm)
  subst m
  exact hf.iterate n e

theorem Arc.unique (h : Arc π ξ x n) (k : Arc π ξ x m) : n = m := by
  rcases lt_trichotomy n m with e|e|e
  · exact (Bool.false_ne_true ((k.1.2 _ e).symm.trans h.2)).elim
  · exact e
  exact (Bool.false_ne_true ((h.1.2 _ e).symm.trans k.2)).elim

theorem Arc.end_eq (h : Arc π ξ x n) : point π ξ x true = π^[n+1] x := by
  by_cases e : π^[n+1] x = x
  · rw [e]
    by_contra u
    obtain ⟨m,a⟩ := moved_iff.mp u
    obtain rfl := h.unique (m := m) ⟨⟨a.2.1,a.2.2.1⟩,a.2.2.2⟩
    exact a.1 _ (by omega) e
  exact (of_marked h.1.1 h.1.2 h.2 e).point_eq

theorem First.arc (h : First π ξ x true n) : Arc π ξ x n :=
  ⟨⟨h.2.1,h.2.2.1⟩,h.2.2.2⟩

def middle (π : Site → Site) (x : Site) (n : ℕ) : Finset Site :=
  (Finset.range n).image fun j => π^[j+1] x

theorem mem_middle : y ∈ middle π x n ↔ ∃ i < n, π^[i+1] x = y := by
  simp [middle]

/-- A statistic may examine the length, the two endpoints and the unmarked interior. -/
abbrev Pay := Site → ℕ → Site → Finset Site → ℝ

def reward (B : Set ℕ) (X : Pay) (π : Site → Site) (ξ : Mask) (x : Site) :=
  if h : ∃ n ∈ B, Arc π ξ x n then X x h.choose (π^[h.choose+1] x) (middle π x h.choose)
  else 0

variable {B : Set ℕ} {X : Pay}

theorem Arc.reward_eq (h : Arc π ξ x n) (hn : n ∈ B) (X : Pay) :
    reward B X π ξ x = X x n (π^[n+1] x) (middle π x n) := by
  have e : ∃ j ∈ B, Arc π ξ x j := ⟨n,hn,h⟩
  rw [reward,dite_eq_left e,e.choose_spec.2.unique h]

theorem reward_zero (h : ¬∃ n ∈ B, Arc π ξ x n) (X : Pay) : reward B X π ξ x = 0 :=
  dite_eq_right h

theorem reward_bound {c : ℝ} (hc : 0 ≤ c) (h : ∀ a n b M, |X a n b M| ≤ c)
    (B : Set ℕ) (π : Site → Site) (ξ : Mask) (x : Site) : |reward B X π ξ x| ≤ c := by
  unfold reward
  split
  · exact h _ _ _ _
  simpa using hc

theorem reward_unique (e : ∀ n ∈ B, (Arc ρ η x n ↔ Arc π ξ x n) ∧
    (Arc π ξ x n → ∀ i ≤ n+1, ρ^[i] x = π^[i] x)) (X : Pay) :
    reward B X ρ η x = reward B X π ξ x := by
  by_cases k : ∃ n ∈ B, Arc π ξ x n
  · obtain ⟨n,hn,h⟩ := k
    obtain ⟨u,v⟩ := e n hn
    rw [h.reward_eq hn,(u.mpr h).reward_eq hn,v h _ le_rfl]
    have he : middle ρ x n = middle π x n :=
      Finset.image_congr fun i hi => v h (i+1) (Nat.succ_le_succ (Finset.mem_range.mp hi).le)
    rw [he]
  have l : ¬∃ n ∈ B, Arc ρ η x n := fun ⟨n,hn,h⟩ => k ⟨n,hn,(e n hn).1.mp h⟩
  rw [reward_zero k,reward_zero l]

theorem reward_stable {P : ℕ → Site → Site} {A : ℕ → Mask}
    (hp : ∀ y, ∀ᶠ l in atTop, P l y = π y) (ha : ∀ y, ∀ᶠ l in atTop, A l y = ξ y)
    (N : ℕ) (X : Pay) (x : Site) :
    ∀ᶠ l in atTop, reward (Iio N) X (P l) (A l) x = reward (Iio N) X π ξ x := by
  have eq (i : ℕ) : ∀ᶠ l in atTop, (P l)^[i] x = π^[i] x := by
    induction i with
    | zero => simp
    | succ i ih =>
      filter_upwards [ih,hp (π^[i] x)] with l he hm
      rw [iterate_succ_apply',he,hm,iterate_succ_apply']
  have all : ∀ᶠ l in atTop, ∀ i : Fin (N+1), (P l)^[i.val] x = π^[i.val] x ∧
      A l ((P l)^[i.val] x) = ξ (π^[i.val] x) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eq i,ha (π^[i.val] x)] with l hl hm
    exact ⟨hl,hl ▸ hm⟩
  filter_upwards [all] with l he
  apply reward_unique
  intro n hn
  change n < N at hn
  have b (i : ℕ) (hi : i ≤ n+1) : A l ((P l)^[i] x) = ξ (π^[i] x) :=
    (he ⟨i,by omega⟩).2
  refine ⟨?_,fun _ i hi => (he ⟨i,by omega⟩).1⟩
  have e : A l x = ξ x := b 0 (by omega)
  simp only [Arc,Uses,e,b (n+1) le_rfl]
  exact and_congr (and_congr_right fun _ => forall_congr' fun i =>
    forall_congr' fun hi => by rw [b (i+1) (by omega)]) Iff.rfl

variable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Site → Site} {α : Ω → Mask}

theorem arc_meas (mf : ∀ x, Measurable fun ω => f ω x) (ma : Measurable α)
    (x : Site) (n : ℕ) : Measurable (fun ω => Arc (f ω) (α ω) x n) :=
  ((ma.eval.eq_const true).and (Measurable.forall fun i => measurable_const.imp
    ((measurable_bit ma (measurable_iterate mf x (i+1))).eq_const false))).and
      ((measurable_bit ma (measurable_iterate mf x (n+1))).eq_const true)

theorem middle_meas (mf : ∀ x, Measurable fun ω => f ω x) (x : Site) (n : ℕ) :
    Measurable (fun ω => middle (f ω) x n) := by
  apply measurable_to_countable'
  intro U
  change MeasurableSet {ω | middle (f ω) x n = U}
  simp only [show ∀ s : Finset Site, s = U ↔ ∀ y, y ∈ s ↔ y ∈ U from fun _ => Finset.ext_iff,
    mem_middle]
  exact (Measurable.forall fun y => (Measurable.exists fun i =>
    measurable_const.and ((measurable_iterate mf x (i+1)).eq_const y)).iff measurable_const).setOf

theorem reward_meas (mf : ∀ x, Measurable fun ω => f ω x) (ma : Measurable α)
    (B : Set ℕ) (X : Pay) (x : Site) : Measurable fun ω => reward B X (f ω) (α ω) x := by
  let D := fun n ω => if n ∈ B ∧ Arc (f ω) (α ω) x n then
    X x n ((f ω)^[n+1] x) (middle (f ω) x n) else 0
  have md (n : ℕ) : Measurable (D n) :=
    Measurable.ite (measurable_const.and (arc_meas mf ma x n)).setOf
      ((measurable_of_countable (fun v : Site × Finset Site => X x n v.1 v.2)).comp
        ((measurable_iterate mf x (n+1)).prodMk (middle_meas mf x n))) measurable_const
  intro U hu
  have eq (w : Ω) : reward B X (f w) (α w) x ∈ U ↔
      ((¬∃ n ∈ B, Arc (f w) (α w) x n) ∧ (0:ℝ) ∈ U) ∨
      ∃ n ∈ B, Arc (f w) (α w) x n ∧ D n w ∈ U := by
    constructor
    · intro h
      by_cases e : ∃ n ∈ B, Arc (f w) (α w) x n
      · obtain ⟨n,hb,ha⟩ := e
        exact .inr ⟨n,hb,ha,by simpa [D,ha,hb,ha.reward_eq hb] using h⟩
      exact .inl ⟨e,by rwa [reward_zero e] at h⟩
    rintro (⟨e,k⟩|⟨n,hb,ha,h⟩)
    · rwa [reward_zero e]
    simpa [D,ha,hb,ha.reward_eq hb] using h
  change MeasurableSet {w | reward B X (f w) (α w) x ∈ U}
  simp_rw [eq]
  exact (((Measurable.exists fun n => measurable_const.and (arc_meas mf ma x n)).not.and
    measurable_const).or (Measurable.exists fun n => measurable_const.and
    ((arc_meas mf ma x n).and (measurableSet_setOfPred.mp (md n hu))))).setOf

end Marks
end Toth
