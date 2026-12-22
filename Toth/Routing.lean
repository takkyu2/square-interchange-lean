module

public import Toth.Separation
public import Toth.Endpoints

/-! Composition of adaptive one-period permutations with disjoint sets of switches. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Readers

open Function Finset

variable {G V : Type*} [DecidableEq G]

structure Routing (F : Finset G) (P : (G → V) → Site → Site) where
  bij : ∀ x, Bijective (P x)
  read : (G → V) → Site → Finset G
  subset : ∀ x a, read x a ⊆ F
  fixed : ∀ x a i, i ∉ read x a → ∀ v, read (update x i v) a = read x a ∧
    P (update x i v) a = P x a
  ports : ∀ x i, ∃ u : Finset Site, u.card ≤ 2 ∧ ∀ a, i ∈ read x a → a ∈ u

variable {F H : Finset G} {P Q : (G → V) → Site → Site}

namespace Routing

def const {π : Site → Site} (h : Bijective π) : Routing (V := V) F (fun _ => π) where
  bij _ := h
  read _ _ := ∅
  subset _ _ := empty_subset _
  fixed _ _ _ _ _ := ⟨rfl,rfl⟩
  ports _ _ := ⟨∅,by simp⟩

def one (i : G) (a b : Site) (f : V → Bool) :
    Routing {i} (fun x => if f (x i) then ⇑(Equiv.swap a b) else id) where
  bij x := by split <;> [exact (Equiv.swap a b).bijective; exact bijective_id]
  read _ z := if z = a ∨ z = b then {i} else ∅
  subset _ _ := by split <;> simp
  fixed x z j hj v := by
    refine ⟨rfl,?_⟩
    by_cases hi : i = j
    · subst j
      have hn : ¬ (z = a ∨ z = b) := by intro he; simp [he] at hj
      simp only [ite_apply,Equiv.swap_apply_of_ne_of_ne (not_or.mp hn).1 (not_or.mp hn).2]
      simp
    rw [update_of_ne hi]
  ports x j := by
    refine ⟨{a,b},by by_cases h : a = b <;> simp [h],?_⟩
    intro z hz
    split at hz
    next h => simpa using h
    contradiction

def weaken (d : Routing F P) (h : F ⊆ H) : Routing H P :=
  { d with subset := fun x a => (d.subset x a).trans h }

def thenDo (d : Routing F P) (e : Routing H Q) (h : Disjoint F H) :
    Routing (F ∪ H) (fun x => Q x ∘ P x) where
  bij x := (e.bij x).comp (d.bij x)
  read x a := d.read x a ∪ e.read x (P x a)
  subset x a := union_subset_union (d.subset x a) (e.subset x _)
  fixed x a i hi b := by
    obtain ⟨h₁,h₂⟩ := not_or.mp (mt mem_union.mpr hi)
    obtain ⟨r₁,p₁⟩ := d.fixed x a i h₁ b
    obtain ⟨r₂,p₂⟩ := e.fixed x (P x a) i h₂ b
    simp only [comp_apply,r₁,p₁,r₂,p₂,and_self]
  ports x i := by
    by_cases hi : i ∈ F
    · obtain ⟨u,hc,hu⟩ := d.ports x i
      exact ⟨u,hc,fun a ha => hu a ((mem_union.mp ha).resolve_right fun h' =>
        disjoint_left.mp h hi (e.subset _ _ h'))⟩
    obtain ⟨u,hc,hu⟩ := e.ports x i
    refine ⟨u.image (invFun (P x)),card_image_le.trans hc,fun a ha => ?_⟩
    have hm := (mem_union.mp ha).resolve_left fun h' => hi (d.subset _ _ h')
    exact mem_image.mpr ⟨_,hu _ hm,leftInverse_invFun (d.bij x).1 a⟩

variable [Fintype G]

theorem support (d : Routing F P) (x : G → V) :
    ∃ D : Finset Site, ∀ y a, a ∉ D → P x a = P y a := by
  choose u _ hu using d.ports x
  refine ⟨univ.biUnion u,?_⟩
  intro y a ha
  have hem : d.read x a = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    exact ha (mem_biUnion.mpr ⟨i,mem_univ _,hu _ _ hi⟩)
  classical
  suffices ∀ E : Finset G, ∀ z, (∀ i ∉ E, z i = x i) → d.read z a = ∅ ∧ P x a = P z a from
    (this univ y (by simp)).2
  intro E
  induction E using Finset.induction_on with
  | empty =>
    intro z hz
    rw [show z = x from funext fun i => hz i (notMem_empty _)]
    exact ⟨hem,rfl⟩
  | @insert i E _ ih =>
    intro z hz
    have ho (j : G) (hj : j ∉ E) : update z i (x i) j = x j := by
      by_cases h : j = i
      · simp [h]
      simp [update_of_ne h,hz j (by simp [h,hj])]
    obtain ⟨r,p⟩ := ih _ ho
    have h := d.fixed (update z i (x i)) a i (by simp [r]) (z i)
    rw [update_idem,update_eq_self] at h
    exact ⟨h.1.trans r,p.trans h.2.symm⟩

end Routing
end Readers
end Toth
