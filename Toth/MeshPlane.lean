module

public import Toth.MeshRouting
public import Toth.Frozen

/-! Approximate the whole permutation, for fixed finitely many random edges, by routed switches. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Slots

open Readers Function

def parts (s : ℝ) : List (Part s) :=
  (List.range (pieces s)).attachWith (fun n => n ∈ Finset.range (pieces s))
    (by simp)

theorem parts_nodup (s : ℝ) : (parts s).Nodup := List.nodup_attachWith.mpr List.nodup_range

theorem parts_val (s : ℝ) : (parts s).map Subtype.val = List.range (pieces s) := by
  simp [parts]

variable {s : ℝ} {J : Finset Edge} {ω : Sample} {n : ℕ}
  (d : ∀ i : ℕ, Frozen J (ω i))

def localWiring (i : Part s) (b : Assign s J n) : Site → Site :=
  (d i).post ∘ switches tip ω i (localEdges (d i).S) b

def meshPerm (is : List (Part s)) (b : Assign s J n) (a : Site) :=
  is.foldl (fun x i => localWiring d i b x) a

def patchPerm (is : List (Part s)) (ζ : Sample) (a : Site) :=
  is.foldl (fun x (i : Part s) => (d i).post (localRun (d i).S (replace J ω ζ i) x)) a

theorem mesh_routing (is : List (Part s)) (hn : is.Nodup) (n : ℕ) :
    ∃ F : Finset (Variable s J n),
      (∀ g ∈ F, g.1 ∈ is) ∧ Nonempty (Routing F (meshPerm d is)) := by
  induction is with
  | nil => exact ⟨∅,by simp,⟨Routing.const (π := id) bijective_id⟩⟩
  | cons i is ih =>
    obtain ⟨hi,h⟩ := List.nodup_cons.mp hn
    obtain ⟨F,hf,⟨p⟩⟩ := ih h
    obtain ⟨r⟩ := switches_routing tip s J (localEdges (d i).S) n ω i
    let q : Routing (onPart s J n i ∪ ∅) (localWiring d i) :=
      r.thenDo (Routing.const (d i).bij) (by simp)
    have hd : Disjoint (onPart s J n i ∪ ∅) F := by
      refine Finset.disjoint_left.mpr ?_
      intro g hg hg'
      rw [Finset.union_empty] at hg
      exact hi ((Finset.mem_filter.mp hg).2 ▸ hf _ hg')
    refine ⟨_,?_,⟨q.thenDo p hd⟩⟩
    intro g hg
    rw [Finset.union_empty] at hg
    rcases Finset.mem_union.mp hg with he|he
    · exact List.mem_cons.mpr (.inl (Finset.mem_filter.mp he).2)
    exact List.mem_cons.mpr (.inr (hf _ he))

theorem frozen_limit (is : List (Part s)) (ζ : Sample) :
    StableLimit (fun L x => is.foldl (fun a (i : Part s) => slab L (replace J ω ζ i) a) x)
      (patchPerm d is ζ) := by
  induction is using List.reverseRecOn with
  | nil => exact ⟨bijective_id,fun _ => Eventually.of_forall fun _ => rfl⟩
  | append_singleton is i ih =>
    have ha := (d i).agrees (replace J ω ζ i) (by intro e he; simp [replace,he])
    unfold patchPerm
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact ha.comp ih

theorem frozen_plane (s : ℝ) (ζ : Sample) :
    patchPerm d (parts s) ζ = plane s (replace J ω ζ) := by
  funext x
  symm
  apply eq_plane_of_eventually
  unfold box
  rw [← parts_val]
  simp only [List.foldl_map]
  exact (frozen_limit d (parts s) ζ).2 x

theorem full_match (s : ℝ) (J : Finset Edge) (ζ : Sample)
    (h : ∀ F, ∀ᶠ n in atTop, approx s F n (input s F (bin n) (replace J ω ζ)) =
      record s F (replace J ω ζ)) (d : ∀ i : ℕ, Frozen J (ω i)) :
    ∀ᶠ n in atTop, meshPerm d (parts s) (input s J (bin n) ζ) = plane s (replace J ω ζ) := by
  have step (i : Part s) : ∀ᶠ n in atTop, localWiring d i (input s J (bin n) ζ) =
      (d i).post ∘ localRun (d i).S (replace J ω ζ i) := by
    filter_upwards [h (localEdges (d i).S)] with n hn
    rw [localWiring,switches_eq,hn,record,play_word]
    rfl
  filter_upwards [eventually_all.mpr step] with n hn
  rw [← frozen_plane d s ζ]
  funext x
  simp only [meshPerm,patchPerm,hn,comp_apply]

theorem routed_approximation (s : ℝ) (hs : 0 < s) (J : Finset Edge) :
    ∀ᵐ ω ∂law s, ∃ P : (n : ℕ) → Assign s J n → Site → Site,
      (∀ n, ∃ F, Nonempty (Routing F (P n))) ∧
      ∀ᵐ ζ ∂law s, ∀ᶠ n in atTop, P n (input s J (bin n) ζ) = plane s (replace J ω ζ) := by
  have he : ∀ᵐ ζ ∂law s, ∀ F, ∀ᶠ n in atTop,
      approx s F n (input s F (bin n) ζ) = record s F ζ := ae_all_iff.mpr (eventual_record s)
  filter_upwards [ae_regular s hs,Measure.ae_ae_of_ae_prod
    ((measure_replace s J).quasiMeasurePreserving.ae he)] with ω hr hu
  let k : ∀ i : ℕ, Frozen J (ω i) := fun i => Classical.choice ((hr i).freeze J)
  refine ⟨fun _ => meshPerm k (parts s),fun n => ?_,?_⟩
  · obtain ⟨F,_,hp⟩ := mesh_routing k (parts s) (parts_nodup s) n
    exact ⟨F,hp⟩
  filter_upwards [hu] with ζ hm
  exact full_match s J ζ hm k

end Slots
end Toth
