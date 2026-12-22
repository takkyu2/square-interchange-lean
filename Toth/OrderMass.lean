module

public import Toth.ClockFactors
public import Mathlib.Data.Fin.Tuple.Sort

/-! The joint order volume for arbitrary finite measurable time classes, with distinct labelled ticks. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Slots
namespace Cuts

open Real Function

abbrev iid (A : Type*) := Measure.infinitePi fun _ : A => (volume : Measure unitInterval)

theorem extract {A B : Type*} {f : A → B} (e : Injective f) :
    MeasurePreserving (fun x : B → unitInterval => x ∘ f) (iid B) (iid A) := by
  have hm : Measurable (fun x : B → unitInterval => x ∘ f) :=
    .of_eval (fun _ => measurable_pi_apply _)
  refine ⟨hm,Measure.eq_infinitePi _ ?_⟩
  intro F D hd
  let U := Function.extend f D (fun _ => ∅)
  have val (i) : U (f i) = D i := e.extend_apply _ _ _
  have h (b) (_ : b ∈ F.image f) : MeasurableSet (U b) := by
    by_cases k : ∃ a, f a = b
    · obtain ⟨a,rfl⟩ := k
      rw [val]; exact hd _
    simp [U,k]
  have t : (fun x : B → unitInterval => x ∘ f) ⁻¹' (F : Set A).pi D =
      ((F.image f : Finset B) : Set B).pi U := by
    ext x
    simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,comp_apply,Finset.mem_image]
    constructor
    · rintro g _ ⟨a,ha,rfl⟩
      rw [val]; exact g a ha
    exact fun g a ha => by rw [← val]; exact g _ ⟨_,ha,rfl⟩
  rw [Measure.map_apply hm ((measurableSet_pi (Finset.countable_toSet _)).mpr
    (.inl fun i _ => hd i)),t,iid,Measure.infinitePi_pi _ h,Finset.prod_image e.injOn]
  exact Finset.prod_congr rfl fun i _ => by rw [val]

theorem distinct {A : Type*} [Countable A] : ∀ᵐ x ∂iid A, Injective x := by
  have m (i j : A) : ∀ᵐ x ∂iid A, x i = x j → i = j := by
    by_cases e : i = j
    · exact ae_of_all _ (fun _ _ => e)
    have a := no_collision (hf := measurable_id)
      (MeasurePreserving.id (volume : Measure unitInterval))
    filter_upwards [(eval_pair volume e).quasiMeasurePreserving.ae a] with x hx
    exact fun h => (hx h).elim
  exact ae_all_iff.mpr fun i => ae_all_iff.mpr (m i)

variable {J : Type*} [Fintype J] {D : J → Set unitInterval} {n : J → ℕ}

abbrev Pos (n : J → ℕ) := (j : J) × Fin (n j)
abbrev Reorder (n : J → ℕ) := (j : J) → Equiv.Perm (Fin (n j))

def row (x : Pos n → unitInterval) (j : J) (i : Fin (n j)) := x ⟨j,i⟩

def sorted (D : J → Set unitInterval) (n : J → ℕ) : Set (Pos n → unitInterval) :=
  {x | (∀ i, x i ∈ D i.1) ∧ ∀ j, StrictMono (row x j)}

theorem measurable_sorted (m : ∀ j, MeasurableSet (D j)) (n : J → ℕ) :
    MeasurableSet (sorted D n) := by
  refine (Measurable.and (Measurable.forall fun i : Pos n =>
    measurableSet_setOfPred.mp ((m i.1).preimage (measurable_pi_apply i))) ?_).setOf
  exact Measurable.forall fun j => Measurable.forall fun i => Measurable.forall fun k =>
    Measurable.forall fun _ => measurableSet_setOfPred.mp (measurableSet_lt
      (measurable_pi_apply (Sigma.mk (β := fun j => Fin (n j)) j i)) (measurable_pi_apply (Sigma.mk (β := fun j => Fin (n j)) j k)))

def sortBy (p : Reorder n) (x : Pos n → unitInterval) :=
  x ∘ (Equiv.sigmaCongrRight (fun i => p i))

omit [Fintype J] in
theorem ordered_unique {x : Pos n → unitInterval} {p q : Reorder n}
    (h : sortBy p x ∈ sorted D n) (k : sortBy q x ∈ sorted D n) : p = q := by
  funext j
  have hp : StrictMono (row x j ∘ p j) := h.2 j
  have hq : StrictMono (row x j ∘ q j) := k.2 j
  have hi : Injective (row x j) := by
    intro a b e
    obtain ⟨a,rfl⟩ := (p j).surjective a
    obtain ⟨b,rfl⟩ := (p j).surjective b
    rw [hp.injective e]
  apply Equiv.ext
  intro i
  exact hi (congrFun (Tuple.unique_monotone hp.monotone hq.monotone) i)

theorem order_mass (m : ∀ j, MeasurableSet (D j)) (n : J → ℕ) :
    (iid (Pos n)).real (sorted D n) =
      ∏ j, (volume.real (D j))^(n j) / (n j).factorial := by
  let A (p : Reorder n) := sortBy p ⁻¹' sorted D n
  have mp (p : Reorder n) : MeasurePreserving (sortBy p) (iid (Pos n)) (iid (Pos n)) :=
    extract (Equiv.sigmaCongrRight (fun i => p i)).injective
  have ma (p) : MeasurableSet (A p) := (measurable_sorted m n).preimage (mp p).measurable
  have pa (p) : (iid (Pos n)).real (A p) = (iid (Pos n)).real (sorted D n) :=
    (mp p).measureReal_preimage (measurable_sorted m n).nullMeasurableSet
  have dj : Pairwise (onFun Disjoint A) :=
    fun _ _ e => Set.disjoint_left.mpr fun _ h k => e (ordered_unique h k)
  let T := {x : Pos n → unitInterval | ∀ i, x i ∈ D i.1}
  have he : (iid (Pos n)).real (⋃ p, A p) = (iid (Pos n)).real T := by
    apply measureReal_congr
    filter_upwards [distinct] with x h
    rw [mem_iUnion]
    constructor
    · rintro ⟨p,f⟩ ⟨j,i⟩
      obtain ⟨i,rfl⟩ := (p j).surjective i
      exact f.1 ⟨j,i⟩
    intro d
    let p : Reorder n := fun j => Tuple.sort (row x j)
    refine ⟨p,fun i => d (Equiv.sigmaCongrRight (fun j => p j) i),?_⟩
    intro j
    have e : Injective (row x j) := fun _ _ t => eq_of_heq (Sigma.mk.inj (h t)).2
    exact (Tuple.monotone_sort (row x j)).strictMono_of_injective (e.comp (p j).injective)
  have me : (iid (Pos n)).real T = ∏ j, volume.real (D j) ^ (n j) := by
    have eq : T = ((Finset.univ : Finset (Pos n)) : Set (Pos n)).pi (fun i => D i.1) := by
      ext; simp [T,Set.mem_pi]
    rw [eq,measureReal_def,iid,Measure.infinitePi_pi _ (fun _ _ => m _),
      ENNReal.toReal_prod,Fintype.prod_sigma (fun i : Pos n => (volume (D i.1)).toReal)]
    simp [measureReal_def]
  rw [measureReal_iUnion_fintype dj ma,Finset.sum_congr rfl (fun p _ => pa p),
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_pi,me] at he
  simp only [Fintype.card_perm,Fintype.card_fin,Nat.cast_prod] at he
  rw [Finset.prod_div_distrib,eq_div_iff (by positivity),mul_comm]
  exact he

end Cuts
end Slots
end Toth
