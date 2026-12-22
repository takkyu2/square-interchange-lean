module

public import Toth.Insertion
public import Toth.Translation
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Incompatible directions between two distant finite sets (AO1). -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

def Reach (π : Site → Site) (x y : Site) : Prop := ∃ n : ℕ, π^[n] x = y

def Via (π : Site → Site) (x y z : Site) : Prop := Reach π x y ∧ Reach π y z

variable {π : Site → Site} {x y z : Site}

theorem Reach.refl (π : Site → Site) (x : Site) : Reach π x x := ⟨0,rfl⟩

theorem Reach.trans (a : Reach π x y) (b : Reach π y z) : Reach π x z := by
  obtain ⟨n,rfl⟩ := a
  obtain ⟨m,rfl⟩ := b
  exact ⟨m+n, Function.iterate_add_apply ..⟩

theorem Reach.le {n m : ℕ} (h : n ≤ m) : Reach π (π^[n] x) (π^[m] x) :=
  ⟨m-n, (Function.iterate_add_apply ..).symm.trans (by rw [Nat.sub_add_cancel h])⟩

theorem Reach.comparable (a : Reach π x y) (b : Reach π x z) :
    Reach π y z ∨ Reach π z y := by
  obtain ⟨n,rfl⟩ := a
  obtain ⟨m,rfl⟩ := b
  exact (le_total n m).imp Reach.le Reach.le

theorem finite_via (π : Site → Site) (x z : Site) : {y | Via π x y z}.Finite := by
  by_cases h : ∃ a b : ℕ, a < b ∧ π^[a] x = π^[b] x
  · obtain ⟨a,b,lt,eq⟩ := h
    have bound (n : ℕ) : ∃ k ≤ b, π^[k] x = π^[n] x := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases hn : n ≤ b
        · exact ⟨n,hn,rfl⟩
        obtain ⟨k,hk,e⟩ := ih (n-b+a) (by omega)
        exact ⟨k,hk,by rw [e, Function.iterate_add_apply, eq,
          ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]⟩
    refine ((Set.finite_Iic b).image (fun k => π^[k] x)).subset ?_
    rintro y ⟨⟨n,rfl⟩,_⟩
    exact bound n
  by_cases hva : Reach π x z
  · obtain ⟨t,rfl⟩ := hva
    refine ((Set.finite_Iic t).image (fun k => π^[k] x)).subset ?_
    rintro y ⟨⟨m,rfl⟩,⟨n,e⟩⟩
    refine ⟨m,?_,rfl⟩
    change m ≤ t
    by_contra ht
    exact h ⟨t,n+m,by omega, e.symm.trans (Function.iterate_add_apply ..).symm⟩
  exact Set.finite_empty.subset fun y hy => (hva (hy.1.trans hy.2)).elim

theorem unchanged {σ : Site → Site} {n : ℕ}
    (h : ∀ k < n, σ (π^[k] x) = π (π^[k] x)) : σ^[n] x = π^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih (fun k hk => h k (by omega)), h _ (by omega)]

theorem opposed {i j u v : Site} (a : Reach π i u) (b : Reach π v j) :
    Via π i u i ∨ Via π v i u ∨ Via π v j u ∨ Via (π ∘ Equiv.swap i j) v j u := by
  by_cases ai : u = i
  · subst u; exact .inl ⟨a,a⟩
  by_cases bi : Reach π v i
  · exact .inr (.inl ⟨bi,a⟩)
  by_cases aj : Reach π j u
  · exact .inr (.inr (.inl ⟨b,aj⟩))
  right; right; right
  have e := Nat.find_spec a
  have f := Nat.find_spec b
  obtain ⟨m,hm⟩ : ∃ m, Nat.find a = m + 1 := by
    cases h : Nat.find a with
    | zero => rw [h] at e; exact (ai e.symm).elim
    | succ m => exact ⟨m,rfl⟩
  rw [hm] at e
  refine ⟨⟨Nat.find b, (unchanged ?_).trans f⟩,⟨m+1,?_⟩⟩
  · intro k hk
    exact congrArg π (Equiv.swap_apply_of_ne_of_ne (fun h => bi ⟨k,h⟩) (Nat.find_min b hk))
  · rw [Function.iterate_succ_apply, Function.comp_apply, Equiv.swap_apply_right]
    rw [Function.iterate_succ_apply] at e
    refine (unchanged ?_).trans e
    intro k hk
    refine congrArg π (Equiv.swap_apply_of_ne_of_ne ?_ ?_)
    · intro he
      have ek : π^[m-k] (π^[k] (π i)) = u := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk.le, e]
      rw [he] at ek
      have := Nat.find_min' a ek
      omega
    · intro he
      apply aj
      exact ⟨m-k,by rw [← he, ← Function.iterate_add_apply, Nat.sub_add_cancel hk.le, e]⟩

def Rare (s : ℝ) (A : ℕ → (Site → Site) → Prop) : Prop :=
  Tendsto (fun n => (law s).real {ω | A n (plane s ω)}) atTop (𝓝 0)

variable {s : ℝ} {A B : ℕ → (Site → Site) → Prop}

theorem Rare.mono (h : Rare s A) (le : ∀ n π, B n π → A n π) : Rare s B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => measureReal_nonneg) (fun n => measureReal_mono fun _ he => le n _ he)

theorem Rare.or (a : Rare s A) (b : Rare s B) : Rare s (fun n π => A n π ∨ B n π) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using (show Tendsto _ _ _ from a.add b))
    (fun _ => measureReal_nonneg) (fun n => measureReal_union_le {ω | A n (plane s ω)} {ω | B n (plane s ω)})

theorem Rare.swap (hs : 0 < s) (h : Rare s A) (i j : Site)
    (me : ∀ n, MeasurableSet {ω | A n (plane s ω ∘ Equiv.swap i j)}) :
    Rare s (fun n π => A n (π ∘ Equiv.swap i j)) := by
  let E (n : ℕ) := {ω | A n (plane s ω)}
  let F (n : ℕ) := {ω | A n (plane s ω ∘ Equiv.swap i j)}
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun _ =>
    lt_of_lt_of_le hb measureReal_nonneg, ?_⟩
  intro ε hε
  by_contra hf
  have freq : ∃ᶠ n in atTop, ¬ (law s).real (F n) < ε := by simpa [Filter.Frequently,F] using hf
  have near (k : ℕ) : ∀ᶠ n in atTop, (law s).real (E n) < (1/2:ℝ)^k :=
    (tendsto_order.mp h).2 _ (by positivity)
  choose n hi lo using fun k => (freq.and_eventually (near k)).exists
  have sm : Summable (fun k => (law s).real (E (n k))) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun k => (lo k).le)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have fin : ∑' k, law s (E (n k)) ≠ ∞ := by
    have e := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) sm
    simp only [ofReal_measureReal (measure_ne_top _ _)] at e
    rw [← e]
    exact ENNReal.ofReal_ne_top
  have tr := Insertion.allowed s hs i j (fun π => ∀ᶠ k in atTop, ¬ A (n k) π)
    (ae_eventually_notMem (s := E ∘ n) fin)
  have t : Tendsto (fun k => (law s).real (F (n k))) atTop (𝓝 ((law s).real ∅)) := by
    refine tendsto_prob_of_stable (fun k => me (n k)) MeasurableSet.empty ?_
    filter_upwards [tr] with ω hω
    filter_upwards [hω] with k hk
    exact iff_of_false hk (notMem_empty _)
  rw [measureReal_empty] at t
  exact hε.not_ge (ge_of_tendsto' t (fun k => le_of_not_gt (hi k)))


theorem measurable_reach {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Site → Site}
    (hf : ∀ i, Measurable fun ω => f ω i) (i j : Site) :
    Measurable fun ω => Reach (f ω) i j :=
  Measurable.exists fun n => (measurable_iterate hf i n).eq_const _

theorem measurable_via {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Site → Site}
    (hf : ∀ i, Measurable fun ω => f ω i) (i j k : Site) :
    MeasurableSet {ω | Via (f ω) i j k} :=
  ((measurable_reach hf i j).and (measurable_reach hf j k)).setOf

def Escapes (v : ℕ → Site) : Prop := ∀ x, ∀ᶠ n in atTop, v n ≠ x

variable {v : ℕ → Site}

theorem Escapes.avoids (h : Escapes v) {D : Set Site} (hd : D.Finite) :
    ∀ᶠ n in atTop, v n ∉ D := by
  have a := (eventually_all_finset hd.toFinset (p := fun x n => v n ≠ x)).mpr
    (fun x _ => h x)
  filter_upwards [a] with n hn
  exact fun he => hn _ (hd.mem_toFinset.mpr he) rfl

theorem Escapes.add (h : Escapes v) (x : Site) : Escapes (fun n => x + v n) :=
  fun y => (h (y-x)).mono fun _ hn e => hn (by rw [← e, add_sub_cancel_left])

theorem Escapes.sub (h : Escapes v) (x : Site) : Escapes (fun n => x - v n) :=
  fun y => (h (x-y)).mono fun _ hn e => hn (by rw [← e, sub_sub_cancel])

theorem rare_via (s : ℝ) (h : Escapes v) (x z : Site) :
    Rare s (fun n π => Via π x (v n) z) := by
  have a : Tendsto (fun n => (law s).real {ω | Via (plane s ω) x (v n) z}) atTop
      (𝓝 ((law s).real ∅)) := by
    refine tendsto_prob_of_stable (fun n => measurable_via (measurable_plane s) x (v n) z)
      MeasurableSet.empty (ae_of_all _ fun ω => ?_)
    filter_upwards [h.avoids (finite_via (plane s ω) x z)] with n hn
    exact iff_of_false hn (notMem_empty _)
  rwa [measureReal_empty] at a

theorem translated_reach {v : Site} {ω : Sample} (s : ℝ)
    (h : ∀ i, Regular (shift v ω i)) (x y : Site) :
    Reach (plane s (shift v ω)) x y ↔ Reach (plane s ω) (x+v) (y+v) := by
  unfold Reach
  exact exists_congr fun n => by rw [← translated_iterate h, add_left_inj]

theorem rare_remote (hs : 0 < s) (h : Escapes v) (x y z : Site) :
    Rare s (fun n π => Via π (x + v n) y (z + v n)) := by
  refine (show Tendsto _ _ _ from rare_via s (h.sub y) x z).congr (fun n => ?_)
  rw [measureReal_def, measureReal_def, ← (measure_shift s (v n)).measure_preimage
    (measurable_via (measurable_plane s) x (y-v n) z).nullMeasurableSet]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [(measure_shift s (v n)).quasiMeasurePreserving.ae (ae_regular s hs)] with ω ho
  change Via (plane s (shift (v n) ω)) x (y-v n) z ↔ _
  rw [Via, translated_reach s ho, translated_reach s ho, sub_add_cancel]
  rfl

theorem rare_opposed (hs : 0 < s) (h : Escapes v) (i j u w : Site) :
    Rare s (fun n π => Reach π i (u+v n) ∧ Reach π (w+v n) j) := by
  have a := rare_via s (h.add u) i i
  have b := rare_remote hs h w i u
  have c := rare_remote hs h w j u
  have d := c.swap hs i j (fun n => measurable_via
    (f := fun ω => plane s ω ∘ Equiv.swap i j)
    (fun x => measurable_plane s _) _ _ _)
  exact (a.or (b.or (c.or d))).mono fun _ _ e => opposed e.1 e.2

theorem Rare.finite_union {I : Type*} (D : Finset I) {P : I → ℕ → (Site → Site) → Prop}
    (h : ∀ i ∈ D, Rare s (P i)) : Rare s (fun n π => ∃ i ∈ D, P i n π) := by
  induction D using Finset.induction_on with
  | empty =>
    simp [Rare]
  | @insert a t _ ih =>
    exact ((h a (by simp)).or (ih fun i hi => h i (by simp [hi]))).mono
      (by simp only [Finset.mem_insert, exists_eq_or_imp]; tauto)

/-- No restriction to infinite orbits is needed. -/
theorem separation (hs : 0 < s) (h : Escapes v) (D E : Finset Site) :
    Rare s (fun n π => ∃ i ∈ D, ∃ j ∈ D, ∃ u ∈ E, ∃ w ∈ E,
      Reach π i (u + v n) ∧ Reach π (w + v n) j) :=
  .finite_union D fun i _ => .finite_union D fun j _ =>
    .finite_union E fun u _ => .finite_union E fun w _ => rare_opposed hs h i j u w

end Toth
