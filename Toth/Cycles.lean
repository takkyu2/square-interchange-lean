module

public import Toth.Marginal
public import Mathlib.Dynamics.PeriodicPts.Defs

/-! Finite cycles in a fixed window, counted once even if many of their sites are in it. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Cycles


abbrev Loop := Finset Site

def loop (π : Site → Site) (x : Site) : Loop :=
  (Finset.range (minimalPeriod π x)).image fun i => π^[i] x

def loops (π : Site → Site) (I : Finset Site) (b : ℕ) (E : Set Loop) :=
  (I.image (loop π)).filter fun C => C.Nonempty ∧ C.card ≤ b ∧ C ∈ E

variable {π : Site → Site} {x y : Site} {i n b : ℕ} {I C D : Finset Site} {E : Set Loop}

@[simp] theorem loop_card (π : Site → Site) (x : Site) :
    (loop π x).card = minimalPeriod π x := by
  rw [loop,Finset.card_image_of_injOn,Finset.card_range]
  exact iterate_injOn_Iio_minimalPeriod.mono fun _ h => Finset.mem_range.mp h

theorem mem_loop (x y : Site) (π : Site → Site) :
    y ∈ loop π x ↔ 0 < minimalPeriod π x ∧ Reach π x y := by
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
    exact ⟨Nat.zero_lt_of_lt (Finset.mem_range.mp hi),i,e⟩
  rintro ⟨h,i,rfl⟩
  exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (Nat.mod_lt i h),
    (isPeriodicPt_minimalPeriod π x).iterate_mod_apply i⟩

theorem mem_self (h : 0 < minimalPeriod π x) : x ∈ loop π x :=
  (mem_loop ..).mpr ⟨h,0,rfl⟩

theorem root_eq (h : y ∈ loop π x) : loop π y = loop π x := by
  have hp := ((mem_loop ..).mp h).1
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  have he := minimalPeriod_apply_iterate (minimalPeriod_pos_iff_mem_periodicPts.mp hp) i
  have hb : Reach π (π^[i] x) x :=
    ⟨minimalPeriod π x-i,by rw [← iterate_add_apply,
      Nat.sub_add_cancel (Finset.mem_range.mp hi).le]; exact iterate_minimalPeriod⟩
  ext z
  rw [mem_loop,mem_loop,he]
  exact and_congr Iff.rfl ⟨fun e => Reach.trans ⟨i,rfl⟩ e,hb.trans⟩

theorem disappear (h : minimalPeriod π x = 0) : loop π x = ∅ := by simp [loop,h]

theorem period_iff :
    minimalPeriod π x = n+1 ↔ Long π x n ∧ π^[n+1] x = x := by
  constructor
  · intro h
    refine ⟨fun i hi he => ?_,by rw [← h]; exact iterate_minimalPeriod⟩
    have k : IsPeriodicPt π (i+1) x := he
    have := k.minimalPeriod_le (by omega)
    omega
  rintro ⟨a,e⟩
  have k : IsPeriodicPt π (n+1) x := e
  have ht := k.minimalPeriod_le (by omega)
  have hp := k.minimalPeriod_pos (by omega)
  by_contra h
  exact a (minimalPeriod π x-1) (by omega) (by
    rw [Nat.sub_add_cancel hp]; exact iterate_minimalPeriod)

theorem loop_eq (h : minimalPeriod π x = n+1) :
    loop π x = insert x (middle π x n) := by
  ext y
  rw [loop,h,Finset.mem_image,Finset.mem_insert,mem_middle]
  constructor
  · rintro ⟨_|i,hi,rfl⟩
    · exact .inl rfl
    exact .inr ⟨i,Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hi),rfl⟩
  rintro (rfl|⟨i,hi,rfl⟩)
  · exact ⟨0,by simp,rfl⟩
  exact ⟨i+1,Finset.mem_range.mpr (Nat.succ_lt_succ hi),rfl⟩

theorem mem_loops :
    C ∈ loops π I b E ↔ (∃ x ∈ I, loop π x = C) ∧ C.Nonempty ∧ C.card ≤ b ∧ C ∈ E := by
  rw [loops,Finset.mem_filter,Finset.mem_image]

theorem about (h : C ∈ loops π I b E) (hx : x ∈ C) :
    loop π x = C ∧ 0 < minimalPeriod π x ∧ minimalPeriod π x ≤ b := by
  obtain ⟨⟨y,_,rfl⟩,_,a,_⟩ := mem_loops.mp h
  refine ⟨root_eq hx,?_,?_⟩
  · rw [← loop_card,root_eq hx]
    exact Finset.card_pos.mpr ⟨_,hx⟩
  rwa [← loop_card,root_eq hx]

theorem overlap (h : C ∈ loops π I b E) : (C ∩ I).Nonempty := by
  obtain ⟨⟨x,hx,rfl⟩,hp,_⟩ := mem_loops.mp h
  exact ⟨x,Finset.mem_inter.mpr ⟨mem_self (by rw [← loop_card]; exact Finset.card_pos.mpr hp),hx⟩⟩

theorem separate (π : Site → Site) (I : Finset Site) (b : ℕ) (E : Set Loop) :
    (↑(loops π I b E) : Set Loop).PairwiseDisjoint id := by
  intro C hC D hD ne
  exact Finset.disjoint_left.mpr fun x h k => ne
    ((about hC h).1.symm.trans (about hD k).1)

theorem separate_inside (π : Site → Site) (I : Finset Site) (b : ℕ) (E : Set Loop) :
    (↑(loops π I b E) : Set Loop).PairwiseDisjoint (fun C => C ∩ I) := by
  intro C hC D hD ne
  exact (separate _ _ _ _ hC hD ne).mono Finset.inter_subset_left Finset.inter_subset_left

theorem present (hx : x ∈ I) :
    loop π x ∈ loops π I b E ↔ 0 < minimalPeriod π x ∧ minimalPeriod π x ≤ b ∧ loop π x ∈ E := by
  rw [mem_loops,← Finset.card_pos,loop_card]
  exact and_iff_right ⟨x,hx,rfl⟩

def count (I C : Finset Site) : ℝ := (C ∩ I).card

def total (I : Finset Site) (L : Finset Loop) := ∑ C ∈ L, count I C

theorem union_card (π : Site → Site) (I : Finset Site) (b : ℕ) (E : Set Loop) :
    total I (loops π I b E) =
      (((loops π I b E).biUnion fun C => C ∩ I).card:ℝ) := by
  rw [Finset.card_biUnion (separate_inside ..),Nat.cast_sum]
  rfl

theorem total_bound (π : Site → Site) (I : Finset Site) (b : ℕ) (E : Set Loop) :
    total I (loops π I b E) ≤ I.card := by
  rw [union_card]
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro x hx
  obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp hx
  exact (Finset.mem_inter.mp h).2

theorem total_eq (π : Site → Site) (I : Finset Site) (b : ℕ) (E : Set Loop) :
    total I (loops π I b E) =
      ∑ x ∈ I, if loop π x ∈ loops π I b E then (1:ℝ) else 0 := by
  rw [union_card,Finset.sum_boole]
  congr 2
  ext x
  rw [Finset.mem_biUnion,Finset.mem_filter]
  constructor
  · rintro ⟨C,hC,hx⟩
    obtain ⟨h,h'⟩ := Finset.mem_inter.mp hx
    exact ⟨h',by rwa [(about hC h).1]⟩
  rintro ⟨h,h'⟩
  exact ⟨_,h',Finset.mem_inter.mpr ⟨mem_self ((present h).mp h').1,h⟩⟩

theorem period_meas (s : ℝ) (x : Site) :
    Measurable fun ω => minimalPeriod (plane s ω) x := by
  apply measurable_to_countable'
  rintro (_|n)
  · have e : {ω | minimalPeriod (plane s ω) x = 0} = {ω | InfiniteAt (plane s ω) x} := by
      ext ω
      simp only [mem_ofPred_eq,minimalPeriod_eq_zero_iff_notMem_periodicPts,
        mem_periodicPts,InfiniteAt]
      constructor
      · exact fun h i k => h ⟨i+1,by omega,k⟩
      rintro h ⟨_|i,hi,hk⟩
      · omega
      exact h i hk
    exact (measurable_infinite s x).congr e.symm
  have t := (measurable_long (measurable_plane s) x n).inter
    ((measurable_iterate (measurable_plane s) x (n+1)).eq_const x).setOf
  exact t.congr (by ext; simp [period_iff])

theorem loop_meas (s : ℝ) (x : Site) : Measurable fun ω => loop (plane s ω) x := by
  apply measurable_to_countable'
  intro C
  have e : (fun ω => loop (plane s ω) x) ⁻¹' {C} =
      {ω | minimalPeriod (plane s ω) x = C.card} ∩
        {ω | (Finset.range C.card).image (fun i => (plane s ω)^[i] x) = C} := by
    ext ω
    simp only [mem_preimage,mem_singleton_iff,mem_inter_iff,mem_ofPred_eq]
    constructor
    · intro h
      rw [← h,loop_card]
      exact ⟨rfl,rfl⟩
    rintro ⟨h,k⟩
    rwa [loop,h]
  rw [e]
  have h : Measurable fun ω => (Finset.range C.card).image
      (fun i => (plane s ω)^[i] x) := by
    let f := fun u : Fin C.card → Site => Finset.univ.image u
    have h := (Measurable.of_discrete (f := f)).comp
      (Measurable.of_eval fun i : Fin C.card => measurable_iterate (measurable_plane s) x i.val)
    convert h using 1
    funext ω
    ext y
    simp [comp,f,Fin.exists_iff]
  exact ((period_meas s x).eq_const _).setOf.inter (h.eq_const C).setOf


theorem loops_meas (s : ℝ) (I : Finset Site) (b : ℕ) (E : Set Loop) :
    Measurable fun ω => loops (plane s ω) I b E := by
  let f := fun u : ↥I → Loop =>
    (Finset.univ.image u).filter fun C => C.Nonempty ∧ C.card ≤ b ∧ C ∈ E
  have h := (Measurable.of_discrete (f := f)).comp
    (Measurable.of_eval fun i : I => loop_meas s i.val)
  convert h using 1
  funext ω
  change loops (plane s ω) I b E = f (fun i => loop (plane s ω) i.val)
  ext C
  rw [mem_loops]
  simp [f]

theorem measurable_observation {α : Type*} [MeasurableSpace α]
    (s : ℝ) (I : Finset Site) (b : ℕ) (E : Set Loop) (g : Finset Loop → α) :
    Measurable fun ω => g (loops (plane s ω) I b E) :=
  (Measurable.of_discrete (f := g)).comp (loops_meas ..)


end Cycles
end Marks
end Toth
