module

public import Toth.Resampling

/-! A fixed finite set contains all the changed gates of one layer. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


open Function

structure Frozen (J : Finset Edge) (c : Layer) where
  S : Finset Site
  post : Site → Site
  bij : Bijective post
  agrees : ∀ c' : Layer, (∀ e ∉ J, c' e = c e) →
    StableLimit (fun L => slab L c') (post ∘ localRun S c')

variable {c c' : Layer} {S : Finset Site}

theorem word_congr {F : Finset Edge} (h : ∀ e ∈ F, c' e = c e) :
    word F c' = word F c := by
  refine word_iff.mpr ⟨nodup_word _ _,?_,?_⟩
  · intro t
    rw [mem_word]
    exact and_congr_right fun h' => by rw [h _ h']
  apply (pairwise_word F c).imp_of_mem
  intro t u ht hu he
  change key c' t ≤ key c' u
  simp only [key,h _ (mem_word.mp ht).1,h _ (mem_word.mp hu).1]
  exact he

theorem ClosedLayer.avoids (h : ClosedLayer c S) {x : Site} (hx : x ∉ S) :
    localRun S c x = x := by
  have he (t : Tick) (ht : t ∈ word (localEdges S) c) :
      Equiv.swap t.1.1 (tip t.1) x = x := by
    have hm := (Finset.mem_product.mp (mem_word.mp ht).1).1
    have hn := (h _ (Nat.zero_lt_of_lt (mem_word.mp ht).2)).mp hm
    exact Equiv.swap_apply_of_ne_of_ne (fun eq => hx (eq ▸ hm)) (fun eq => hx (eq ▸ hn))
  unfold localRun run
  generalize word (localEdges S) c = w at *
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [List.foldl_cons,he _ (.head _)]
    exact ih fun _ hu => he _ (.tail _ hu)

theorem Regular.grow (h : Regular c) (D : Finset Site) :
    ∃ S, D ⊆ S ∧ ClosedLayer c S := by
  induction D using Finset.induction_on with
  | empty => exact ⟨∅,Finset.empty_subset _,fun _ _ => by simp⟩
  | @insert a D _ ih =>
    obtain ⟨S,hs,hc⟩ := ih
    obtain ⟨k,hk⟩ := h a
    obtain ⟨U,hu,ha,_⟩ := hk.closed
    exact ⟨U ∪ S,Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ ha,
      hs.trans Finset.subset_union_right⟩,
      fun e he => by simp only [Finset.mem_union,hu e he,hc e he]⟩

theorem Regular.freeze (h : Regular c) (J : Finset Edge) : Nonempty (Frozen J c) := by
  obtain ⟨S,hS,cl⟩ := h.grow (J.image Prod.fst ∪ J.image tip)
  have he (e : Edge) (h : e ∈ J) : e.1 ∈ S ∧ tip e ∈ S :=
    ⟨hS (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)),
     hS (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))⟩
  obtain ⟨g,hg⟩ := h.limit
  have hi : Bijective (localRun S c) := run_bijective _ _
  let f := Equiv.ofBijective (localRun S c) hi
  refine ⟨S,g ∘ f.symm,hg.1.comp f.symm.bijective,?_⟩
  intro c' eq
  have cl' : ClosedLayer c' S := by
    intro e ha
    by_cases h : e ∈ J
    · exact iff_of_true (he e h).1 (he e h).2
    exact cl e (by rwa [eq e h] at ha)
  refine ⟨(hg.1.comp f.symm.bijective).comp (run_bijective _ _),fun x => ?_⟩
  have inside (y : Site) (hy : y ∈ S) : g (f.symm y) = y := by
    have hf : f.symm y ∈ S := by
      by_contra hn
      have heq : f (f.symm y) = f.symm y := cl.avoids hn
      exact hn ((f.apply_symm_apply y).symm.trans heq ▸ hy)
    obtain ⟨L,hl,hl'⟩ := ((hg.2 (f.symm y)).and (cl.stable hf).1).exists
    exact (hl.symm.trans hl').trans (f.apply_symm_apply _)
  by_cases hx : x ∈ S
  · filter_upwards [(cl'.stable hx).1] with L heq
    exact heq.trans (inside _ (cl'.stable hx).2).symm
  obtain ⟨n,hn⟩ := h x
  obtain ⟨T,hT,ht,_⟩ := hn.closed
  have ho : ClosedLayer c (T \ S) := by
    intro e ha
    simp only [Finset.mem_sdiff,hT e ha,cl e ha]
  have ho' : ClosedLayer c' (T \ S) := by
    intro e ha
    by_cases h : e ∈ J
    · simp [(he e h).1,(he e h).2]
    exact ho e (by rwa [eq e h] at ha)
  have w : word (localEdges (T \ S)) c' = word (localEdges (T \ S)) c :=
    word_congr fun e h' => eq _ (fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_product.mp h').1).2 (he _ h).1)
  have hm := Finset.mem_sdiff.mpr ⟨ht,hx⟩
  have hf : f.symm x = x := f.symm_apply_eq.mpr (cl.avoids hx).symm
  filter_upwards [(ho.stable hm).1,(ho'.stable hm).1,hg.2 x] with L hl hl' hL
  simp only [comp_apply,cl'.avoids hx,hf,← hL,hl,hl']
  rw [localRun,localRun,w]

end Toth
