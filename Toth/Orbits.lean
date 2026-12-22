module

public import Toth.Separation

/-! Finite representatives of infinite orbits and finite intervals of a permutation. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


open Function

variable {π : Site → Site} {a b c : Site} {A B S : Finset Site}

theorem Reach.step (π : Site → Site) (a : Site) : Reach π a (π a) := ⟨1,rfl⟩

theorem Reach.fork (hi : Injective π) (h : Reach π a c) (k : Reach π b c) :
    Reach π a b ∨ Reach π b a := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := k
  rcases le_total n m with e|e
  · exact .inl ⟨m-n,hi.iterate n (by rw [← iterate_add_apply,Nat.add_sub_of_le e,hm,hn])⟩
  exact .inr ⟨n-m,hi.iterate m (by rw [← iterate_add_apply,Nat.add_sub_of_le e,hn,hm])⟩

theorem infinite_iff : InfiniteAt π a ↔ ¬ Reach π (π a) a := by
  simp only [InfiniteAt, Reach, iterate_succ_apply, not_exists]

theorem InfiniteAt.along (h : InfiniteAt π a) (hi : Injective π) (hab : Reach π a b) :
    InfiniteAt π b := by
  obtain ⟨n,rfl⟩ := hab
  intro k he
  apply h k
  apply hi.iterate n
  rw [← iterate_add_apply,add_comm,iterate_add_apply]
  exact he

theorem InfiniteAt.unique (h : InfiniteAt π a) {m n : ℕ} (e : π^[m] a = π^[n] a)
    (hi : Injective π) : m = n := by
  rcases lt_trichotomy m n with l|l|l
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le l
    have he : n = m+(k+1) := by omega
    rw [he,iterate_add_apply] at e
    exact (h k (hi.iterate m e.symm)).elim
  · exact l
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le l
  have he : m = n+(k+1) := by omega
  rw [he,iterate_add_apply] at e
  exact (h k (hi.iterate n e)).elim

structure Reps (π : Site → Site) (A : Finset Site) : Prop where
  live : ∀ x ∈ A, InfiniteAt π x
  unique : ∀ x ∈ A, ∀ y ∈ A, Reach π x y → x = y
  covers : ∀ x, InfiniteAt π x → ∃ y ∈ A, Reach π x y ∨ Reach π y x

structure OrderPair (π : Site → Site) (A B : Finset Site) : Prop where
  first : Reps π A
  second : Reps π B
  present : A.Nonempty
  directed : ∀ b ∈ B, ∀ a ∈ A, ¬ Reach π b a

theorem OrderPair.later (h : OrderPair π A B) (ha : a ∈ A) :
    ∃ b ∈ B, Reach π (π a) b := by
  obtain ⟨b,hb,e⟩ := h.second.covers a (h.first.live a ha)
  obtain ⟨n,hn⟩ := e.resolve_right (h.directed b hb a ha)
  refine ⟨b,hb,?_⟩
  cases n with
  | zero =>
    have he : a = b := hn
    exact (h.directed b hb a ha ⟨0,he.symm⟩).elim
  | succ n => exact ⟨n,hn⟩

theorem OrderPair.ne (h : OrderPair π A B) : ¬ OrderPair π B A := by
  intro h'
  obtain ⟨a,ha⟩ := h.present
  obtain ⟨b,hb,e⟩ := h.later ha
  exact h'.directed _ ha _ hb ((Reach.step ..).trans e)

theorem OrderPair.disjoint (h : OrderPair π A B) : Disjoint A B :=
  Finset.disjoint_left.mpr fun _ ha hb => h.directed _ hb _ ha (.refl ..)

theorem OrderPair.no_more (h : OrderPair π A B) (hb : b ∈ B) {z : Site} (hz : z ∈ A ∪ B) :
    ¬ Reach π (π b) z := by
  intro he
  have h' := (Reach.step ..).trans he
  rcases Finset.mem_union.mp hz with ha|hc
  · exact h.directed _ hb _ ha h'
  have eq := h.second.unique _ hb _ hc h'
  exact infinite_iff.mp (h.second.live _ hb) (eq.symm ▸ he)

theorem measurable_inf {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Site → Site}
    (hf : ∀ i, Measurable fun ω => f ω i) (i : Site) :
    Measurable fun ω => InfiniteAt (f ω) i :=
  Measurable.forall fun n => ((measurable_iterate hf i (n+1)).eq_const i).not

theorem measurable_reps {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Site → Site}
    (hf : ∀ i, Measurable fun ω => f ω i) (A : Finset Site) :
    Measurable fun ω => Reps (f ω) A := by
  have eq (π : Site → Site) : Reps π A ↔ (∀ x ∈ A, InfiniteAt π x) ∧
      (∀ x ∈ A, ∀ y ∈ A, Reach π x y → x = y) ∧
      (∀ x, InfiniteAt π x → ∃ y ∈ A, Reach π x y ∨ Reach π y x) :=
    ⟨fun h => ⟨h.live,h.unique,h.covers⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  simp_rw [eq]
  exact (Measurable.forall fun x => measurable_const.imp (measurable_inf hf x)).and
    ((Measurable.forall fun x => measurable_const.imp (Measurable.forall fun y =>
      measurable_const.imp ((measurable_reach hf x y).imp measurable_const))).and
      (Measurable.forall fun x => (measurable_inf hf x).imp (Measurable.exists fun y =>
        measurable_const.and ((measurable_reach hf x y).or (measurable_reach hf y x)))))

theorem measurable_orderPair {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Site → Site}
    (hf : ∀ i, Measurable fun ω => f ω i) (A B : Finset Site) :
    Measurable fun ω => OrderPair (f ω) A B := by
  have eq (π : Site → Site) : OrderPair π A B ↔ Reps π A ∧ Reps π B ∧ A.Nonempty ∧
      (∀ b ∈ B, ∀ a ∈ A, ¬ Reach π b a) :=
    ⟨fun h => ⟨h.first,h.second,h.present,h.directed⟩,fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩
  simp_rw [eq]
  exact (measurable_reps hf A).and ((measurable_reps hf B).and (measurable_const.and
    (Measurable.forall fun x => measurable_const.imp (Measurable.forall fun y =>
      measurable_const.imp (measurable_reach hf x y).not))))

/-- A path which has left this finite region can never return to it. -/
def Intervals (π : Site → Site) (S : Finset Site) : Prop :=
  ∀ x ∈ S, ∀ y, ∀ z ∈ S, Via π x y z → y ∈ S

theorem intervals_exist (π : Site → Site) (A : Finset Site) :
    ∃ S : Finset Site, A ⊆ S ∧ Intervals π S := by
  let D := ⋃ x ∈ A, ⋃ z ∈ A, {y | Via π x y z}
  have hd : D.Finite := A.finite_toSet.biUnion fun x _ =>
    A.finite_toSet.biUnion fun z _ => finite_via π x z
  have eq (y : Site) : y ∈ hd.toFinset ↔ ∃ x ∈ A, ∃ z ∈ A, Via π x y z := by
    simp [D]
  refine ⟨hd.toFinset,fun x hx => (eq _).mpr ⟨x,hx,x,hx, .refl ..,.refl ..⟩,?_⟩
  intro x hx y z hz h
  obtain ⟨u,hu,_,_,h₁,_⟩ := (eq x).mp hx
  obtain ⟨_,_,v,hv,_,h₂⟩ := (eq z).mp hz
  exact (eq y).mpr ⟨u,hu,v,hv,h₁.trans h.1,h.2.trans h₂⟩

theorem same_image {σ : Site → Site} (p : Bijective π) (q : Bijective σ)
    (he : ∀ x ∉ S, π x = σ x) : S.image π = S.image σ := by
  have mem {f : Site → Site} (h : Bijective f) (y : Site) :
      y ∈ S.image f ↔ ¬ ∃ x ∉ S, f x = y := by
    obtain ⟨x,rfl⟩ := h.2 y
    simp [h.1.eq_iff]
  ext y
  rw [mem p,mem q]
  exact not_congr (exists_congr fun x => and_congr_right fun hx => by rw [he x hx])

theorem Intervals.transfer {σ : Site → Site} (h : Intervals π S)
    (p : Bijective π) (q : Bijective σ)
    (he : ∀ x ∉ S, π x = σ x) : Intervals σ S := by
  intro x hx y z hz hxyz
  obtain ⟨m,rfl⟩ := hxyz.1
  have hback : Reach σ (σ^[m] x) z := hxyz.2
  clear hxyz
  induction m generalizing z with
  | zero => exact hx
  | succ m ih =>
    rw [iterate_succ_apply'] at hback ⊢
    have hm := ih z hz ((Reach.step ..).trans hback)
    have hm' : σ (σ^[m] x) ∈ S.image π := by
      rw [same_image p q he]
      exact Finset.mem_image_of_mem _ hm
    obtain ⟨u,hu,eu⟩ := Finset.mem_image.mp hm'
    by_contra ho
    let v := σ (σ^[m] x)
    have goal (i : ℕ) : σ^[i] v = π^[i] v ∧ π^[i] v ∉ S := by
      induction i with
      | zero => exact ⟨rfl,ho⟩
      | succ i ih =>
        rw [iterate_succ_apply',iterate_succ_apply',ih.1,← he _ ih.2]
        refine ⟨rfl,fun hn => ho (h u hu v _ hn ⟨⟨1,eu⟩,?_⟩)⟩
        exact ⟨i+1,iterate_succ_apply' ..⟩
    obtain ⟨i,hi⟩ := hback
    exact (goal i).2 (((goal i).1.symm.trans hi).symm ▸ hz)


theorem Reach.after (h : Reach π a b) (hne : a ≠ b) : Reach π (π a) b := by
  obtain ⟨n,hn⟩ := h
  cases n with
  | zero => exact (hne hn).elim
  | succ n => exact ⟨n,hn⟩

theorem Intervals.start (h : Intervals π S) (ha : a ∈ S) (ho : a ∉ S.image π) :
    ∀ b ∈ S, ¬ Reach π (π b) a := by
  rintro b hb ⟨n,e⟩
  have hi : π^[n] b ∈ S := h b hb _ a ha
    ⟨⟨_,rfl⟩,⟨1,by simpa only [iterate_one, ← iterate_succ_apply',
      ← iterate_succ_apply] using e⟩⟩
  apply ho
  exact Finset.mem_image.mpr ⟨_,hi,by simpa only [← iterate_succ_apply',
    ← iterate_succ_apply] using e⟩

theorem Intervals.outer (h : Intervals π S) (ha : a ∈ S) (ho : a ∉ S.image π)
    (hu : Reps π A) (hs : A ⊆ S) (hne : a ∉ A) : ∃ u ∈ A, Reach π (π a) u := by
  obtain ⟨u,hua,he⟩ := hu.covers _ (infinite_iff.mpr (h.start ha ho a ha))
  have hau : a ≠ u := fun e => hne (e ▸ hua)
  have hr := he.resolve_right (fun e => h.start ha ho _ (hs hua) (e.after hau.symm))
  exact ⟨u,hua,hr.after hau⟩

theorem InfiniteAt.not_closed (h : InfiniteAt π a) (hi : Injective π)
    (ha : a ∈ S) : ¬ S ⊆ S.image π := by
  intro he
  have eq := Finset.eq_of_subset_of_card_le he Finset.card_image_le
  have hm (n : ℕ) : π^[n] a ∈ S := by
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [iterate_succ_apply',eq]
      exact Finset.mem_image_of_mem _ ih
  obtain ⟨m,_,n,_,hne,heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (S.card+1)) (t := S) (f := fun n => π^[n] a)
    (by simp) (fun n _ => hm n)
  exact hne (h.unique heq hi)

/-- Between cuts we only need that any reachable cut is downstream of the exit. -/
structure Flow (π : Site → Site) (U : Finset Site) (x y : Site) : Prop where
  reached : Reach π (π x) y
  before : ∀ z ∈ U, Reach π (π x) z → Reach π y z

theorem Flow.swap {x y : Site} (h : Flow π (A ∪ B) x y) : Flow π (B ∪ A) x y :=
  Finset.union_comm A B ▸ h

theorem OrderPair.flow {x y : Site}
    (h : OrderPair π A B) (cl : Intervals π S)
    (hs : A ∪ B ⊆ S) (hx : x ∈ S) (hxi : x ∉ A ∪ B → x ∉ S.image π)
    (hy : y ∈ S → y ∈ A ∪ B) (hf : Flow π (A ∪ B) x y) :
    (x ∈ A → y ∈ B) ∧ (x ∈ B → y ∉ A ∪ B) ∧ (x ∉ A ∪ B → y ∈ A) := by
  have downstream {z : Site} (hz : z ∈ A ∪ B) (hr : Reach π (π x) z) : y ∈ A ∪ B :=
    hy (cl x hx y z (hs hz) ⟨(Reach.step ..).trans hf.reached, hf.before z hz hr⟩)
  refine ⟨fun ha => ?_,fun hb he => h.no_more hb he hf.reached,fun hn => ?_⟩
  · obtain ⟨b,hb,he⟩ := h.later ha
    rcases Finset.mem_union.mp (downstream (Finset.mem_union_right A hb) he) with ha'|hb'
    · have eq := h.first.unique _ ha _ ha' ((Reach.step ..).trans hf.reached)
      exact (infinite_iff.mp (h.first.live _ ha) (eq.symm ▸ hf.reached)).elim
    exact hb'
  · obtain ⟨a,ha,he⟩ := cl.outer hx (hxi hn) h.first
      (fun _ h => hs (Finset.mem_union_left _ h)) (fun h => hn (Finset.mem_union_left _ h))
    have hu := Finset.mem_union_left B ha
    exact (Finset.mem_union.mp (downstream hu he)).resolve_right
      (fun hyb => h.directed y hyb a ha (hf.before a hu he))

end Toth
