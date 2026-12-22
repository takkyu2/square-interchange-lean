module

public import Toth.InsertionLaw

/-! Insert a ring at the front of a finite closed component of the first layer. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Insertion

open Function

def change (c : Layer) (e : Edge) (a : unitInterval) : Layer := modify e extra (c,a)

def fresh (c : Layer) (e : Edge) : Tick := (e,(c e).1)

theorem change_mem {c : Layer} {e : Edge} {a : unitInterval} {t : Tick} :
    t.2 < (change c e a t.1).1 ↔ t = fresh c e ∨ t.2 < (c t.1).1 := by
  rcases t with ⟨f,j⟩
  by_cases h : f = e
  · subst f
    simp [fresh,change,modify,extra]
    omega
  simp [fresh,change,modify,extra,h]

theorem change_key {c : Layer} {e : Edge} {a : unitInterval} {t : Tick}
    (ht : t.2 < (c t.1).1) : key (change c e a) t = key c t := by
  rcases t with ⟨f,j⟩
  by_cases h : f = e
  · subst f
    change j < (c e).1 at ht
    simp [key,change,modify,extra,update_of_ne ht.ne]
  simp [key,change,modify,update_of_ne h]

theorem changed_sorted (c : Layer) (e : Edge) (a : unitInterval) (F : Finset Edge) :
    (word F c).Pairwise (tickOrder (change c e a)).le := by
  apply (pairwise_word F c).imp_of_mem
  intro t u ht hu he
  change key (change c e a) t ≤ key (change c e a) u
  rw [change_key (mem_word.mp ht).2,change_key (mem_word.mp hu).2]
  exact he

theorem word_first {F : Finset Edge} {c : Layer} {e : Edge} {a : unitInterval}
    (he : e ∈ F) (ha : ∀ u ∈ ticks F c, a < Slots.time c u) :
    word F (change c e a) = fresh c e :: word F c := by
  apply word_iff.mpr
  refine ⟨List.nodup_cons.mpr ⟨by simp [fresh], nodup_word _ _⟩,?_,
    List.pairwise_cons.mpr ⟨?_, changed_sorted c e a F⟩⟩
  · intro t
    rw [List.mem_cons,mem_word,change_mem]
    by_cases h : t = fresh c e
    · simp [h,fresh,he]
    simp [h]
  intro u hu
  change key (change c e a) (fresh c e) ≤ key (change c e a) u
  rw [change_key (mem_word.mp hu).2]
  apply Prod.Lex.le_iff.mpr
  left
  simpa [key,change,modify,fresh,extra,Slots.time] using ha u (mem_ticks.mpr (mem_word.mp hu))

theorem word_out {F : Finset Edge} {c : Layer} {e : Edge} {a : unitInterval}
    (he : e ∉ F) : word F (change c e a) = word F c := by
  refine word_iff.mpr ⟨nodup_word _ _,?_,changed_sorted c e a F⟩
  intro t
  rw [mem_word,change_mem]
  by_cases h : t = fresh c e
  · simp [h,fresh,he]
  simp [h]

theorem change_closed {S : Finset Site} {c : Layer} {e : Edge} (a : unitInterval)
    (hc : ClosedLayer c S) (he : e.1 ∈ S ↔ tip e ∈ S) :
    ClosedLayer (change c e a) S := by
  intro f hf
  by_cases h : f = e
  · exact h.symm ▸ he
  exact hc f (by simpa [change,modify,update_of_ne h] using hf)

theorem early_slab {c : Layer} (hc : Regular c)
    {S : Finset Site} (cl : ClosedLayer c S) {e : Edge}
    (he : e.1 ∈ S) (ht : tip e ∈ S) {a : unitInterval}
    (ha : ∀ u ∈ ticks (localEdges S) c, a < Slots.time c u) (x : Site) :
    ∀ᶠ L in atTop, slab L (change c e a) x =
      slab L c (Equiv.swap e.1 (tip e) x) := by
  by_cases h : x ∈ S
  · have hm : Equiv.swap e.1 (tip e) x ∈ S := by
      rw [Equiv.swap_apply_def]
      split_ifs <;> assumption
    have cl' := change_closed a cl (iff_of_true he ht)
    filter_upwards [(cl'.stable h).1,(cl.stable hm).1] with L eq eq'
    rw [eq,eq',localRun,word_first (by simp [localEdges,he]) ha]
    rfl
  obtain ⟨n,hn⟩ := hc x
  obtain ⟨T,clT,hx,_⟩ := hn.closed
  have cl₁ : ClosedLayer c (T \ S) := by
    intro f hf
    simp only [Finset.mem_sdiff,clT f hf,cl f hf]
  have cl₂ : ClosedLayer (change c e a) (T \ S) := change_closed a cl₁ (by simp [he,ht])
  have hxt := Finset.mem_sdiff.mpr ⟨hx,h⟩
  rw [Equiv.swap_apply_of_ne_of_ne (show x ≠ e.1 from fun he' => h (he' ▸ he))
    (show x ≠ tip e from fun he' => h (he' ▸ ht))]
  filter_upwards [(cl₁.stable hxt).1,(cl₂.stable hxt).1] with L eq eq'
  rw [eq,eq',localRun,word_out (by simp [localEdges,he])]
  rfl

theorem early_plane {s : ℝ} {ω : Sample} (hω : ∀ i, Regular (ω i))
    {S : Finset Site} (cl : ClosedLayer (ω 0) S) {e : Edge}
    (he : e.1 ∈ S) (ht : tip e ∈ S) {a : unitInterval}
    (ha : ∀ u ∈ ticks (localEdges S) (ω 0), a < Slots.time (ω 0) u) :
    plane s (add e (ω,a)) = plane s ω ∘ Equiv.swap e.1 (tip e) := by
  funext x
  apply eq_plane_of_eventually
  filter_upwards [early_slab (hω 0) cl he ht ha x,
    (stable_plane (s := s) hω).2 (Equiv.swap e.1 (tip e) x)] with L eq eq'
  rw [comp_apply,← eq']
  unfold box
  change (List.range (pieces s)).foldl (fun y i => slab L (add e (ω,a) i) y) x =
    (List.range (pieces s)).foldl (fun y i => slab L (ω i) y) _
  have h0 : add e (ω,a) 0 = change (ω 0) e a := by simp [add,modify,change]
  have hsucc (i : ℕ) : add e (ω,a) i.succ = ω i.succ := by simp [add,modify]
  simp only [pieces,List.range_succ_eq_map,List.foldl_cons,List.foldl_map,h0,hsucc,eq]

theorem positive_time (s : ℝ) :
    ∀ᵐ ω ∂law s, ∀ t, 0 < (Slots.time (ω 0) t : ℝ) := by
  have hu : ∀ᵐ a : unitInterval ∂volume, 0 < (a:ℝ) := by
    have h : ∀ᵐ a : unitInterval ∂volume, a ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [h] with a ha
    exact lt_of_le_of_ne a.property.1 (fun e => ha (Subtype.ext e.symm))
  refine ae_all_iff.mpr fun t => ?_
  have h := (Slots.clock_stamp s t.2).quasiMeasurePreserving.ae hu
  have g := (measurePreserving_eval_infinitePi
    (fun _ : Edge => clockLaw s) t.1).quasiMeasurePreserving.ae h
  exact (measurePreserving_eval_infinitePi
    (fun _ : ℕ => layerLaw s) 0).quasiMeasurePreserving.ae g

theorem choose_early {c : Layer} (h : ∀ t, 0 < (Slots.time c t : ℝ))
    (F : Finset Edge) {P : unitInterval → Prop} (hp : ∀ᵐ a ∂volume, P a) :
    ∃ a, P a ∧ ∀ t ∈ ticks F c, a < Slots.time c t := by
  by_cases hh : (ticks F c).Nonempty
  · obtain ⟨t,ht,hmin⟩ := (ticks F c).exists_min_image (Slots.time c) hh
    have hn : volume (Iio (Slots.time c t)) ≠ 0 := by
      rw [unitInterval.volume_Iio]
      exact (ENNReal.ofReal_pos.mpr (h t)).ne'
    obtain ⟨a,ha,hpa⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn (ae_restrict_of_ae hp)
    exact ⟨a,hpa,fun u hu => lt_of_lt_of_le ha (hmin u hu)⟩
  obtain ⟨a,ha⟩ := hp.exists
  exact ⟨a,ha,fun t ht => (hh ⟨t,ht⟩).elim⟩

/-- Null events of the plane permutation stay null under right composition. -/
def Allowed (s : ℝ) (x y : Site) : Prop :=
  ∀ P : (Site → Site) → Prop, (∀ᵐ ω ∂law s, P (plane s ω)) →
    ∀ᵐ ω ∂law s, P (plane s ω ∘ Equiv.swap x y)

theorem edge_allowed (s : ℝ) (hs : 0 < s) (e : Edge) : Allowed s e.1 (tip e) := by
  intro P hp
  have h := Measure.ae_ae_of_ae_prod ((add_qmp s hs e).ae hp)
  filter_upwards [h,ae_regular s hs,positive_time s] with ω hω reg pos
  obtain ⟨n,hn⟩ := reg 0 e.1
  obtain ⟨m,hm⟩ := reg 0 (tip e)
  obtain ⟨S,cl₁,hS,_⟩ := hn.closed
  obtain ⟨T,cl₂,hT,_⟩ := hm.closed
  have cl : ClosedLayer (ω 0) (S ∪ T) :=
    fun f hf => by simp only [Finset.mem_union,cl₁ f hf,cl₂ f hf]
  obtain ⟨a,hp',ha⟩ := choose_early pos (localEdges (S ∪ T)) hω
  rwa [early_plane reg cl (Finset.mem_union_left _ hS) (Finset.mem_union_right _ hT) ha] at hp'

variable {s : ℝ} {x y z : Site}

theorem Allowed.refl (s : ℝ) (x : Site) : Allowed s x x := by
  intro P hp
  simpa using hp

theorem Allowed.symm (h : Allowed s x y) : Allowed s y x := by
  unfold Allowed
  rw [Equiv.swap_comm]
  exact h

theorem Allowed.trans (h : Allowed s x y) (k : Allowed s y z) : Allowed s x z := by
  by_cases hx : x = z
  · subst z; exact .refl _ _
  by_cases hy : y = z
  · subst z; exact h
  have he := Equiv.swap_apply_apply (Equiv.swap x y) y z
  rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (Ne.symm hx) (Ne.symm hy)] at he
  intro P hp
  have h₁ := h P hp
  have h₂ := k (fun π => P (π ∘ Equiv.swap x y)) h₁
  have h₃ := h (fun π => P (π ∘ Equiv.swap y z ∘ Equiv.swap x y)) h₂
  rw [he]
  exact h₃

theorem allowed (s : ℝ) (hs : 0 < s) (x y : Site) : Allowed s x y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  apply Allowed.trans (y := (c,b))
  · refine Int.inductionOn' c a (.refl _ _) ?_ ?_
    · intro i _ h
      exact h.trans (by simpa [tip,step] using edge_allowed s hs ((i,b),false))
    intro i _ h
    exact h.trans (by simpa [tip,step] using
      (edge_allowed s hs ((i-1,b),false)).symm)
  refine Int.inductionOn' d b (.refl _ _) ?_ ?_
  · intro i _ h
    exact h.trans (by simpa [tip,step] using edge_allowed s hs ((c,i),true))
  intro i _ h
  exact h.trans (by simpa [tip,step] using
    (edge_allowed s hs ((c,i-1),true)).symm)

end Insertion
end Toth
