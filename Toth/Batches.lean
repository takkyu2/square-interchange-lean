module

public import Toth.Courses

/-! A bounded family of disjoint itineraries gives a single matching between modified entrances. -/

@[expose] public section
noncomputable section
open Classical Function Set
namespace Toth
namespace Corridor

open Wiring.Ear
variable {A : Type*} {B : Type*} {P H W : A → Prop} {x y z q : A}
  {l m u v t w e : List A} {a b c : List (A × A)}
  {i j k n : ℕ} {f g : A → A → Prop}


variable {I : Type} [Fintype I] {L M : I → List A} {T : I → List (A × A)} {F : Finset (A × A)}

def Separate (L : I → List A) :=
  (∀ i, (L i).Nodup) ∧ ∀ i j, i ≠ j → (L i).Disjoint (L j)

def Partial (H : A → Prop) (F : Finset (A × A)) : Prop :=
  (∀ z ∈ F, H z.1 ∧ H z.2) ∧ Set.InjOn (@Prod.fst A A) (↑F : Set (A × A)) ∧ Set.InjOn (@Prod.snd A A) (↑F : Set (A × A))

def join (T : I → List (A × A)) := Finset.univ.biUnion fun i => (T i).toFinset

theorem join_mem {d : A × A} : d ∈ join T ↔ ∃ i, d ∈ T i := by simp [join]

theorem join_inj (h : Separate L) {p : A × A → A}
    (u : ∀ i, ((T i).map p).Sublist (L i)) : Set.InjOn p (join T) := by
  intro a ma b mb e
  obtain ⟨i,t⟩ := join_mem.mp ma
  obtain ⟨j,v⟩ := join_mem.mp mb
  by_cases k : i = j
  · subst j
    exact List.inj_on_of_nodup_map ((h.1 _).sublist (u i)) t v e
  exact (List.disjoint_left.mp (h.2 i j k) ((u _).subset (List.mem_map_of_mem (f := p) t))
    (e.symm ▸ (u _).subset (List.mem_map_of_mem (f := p) v))).elim

theorem join_partial (h : Separate L) (f : ∀ i, Fold H P (L i) (M i) (T i)) :
    Partial H (join T) := by
  refine ⟨?_,join_inj h (fun i => (f i).input),join_inj h (fun i => (f i).output)⟩
  intro z m
  obtain ⟨i,k⟩ := join_mem.mp m
  exact (f i).endpoints _ k

theorem join_card (h : ∀ i, (T i).length ≤ n) :
    (join T).card ≤ Fintype.card I * n := by
  unfold join
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ => n)
    fun i _ => (List.toFinset_card_le _).trans (h i)).trans (by simp))

omit [Fintype I] in
theorem Separate.reduce (h : Separate L) (v : ∀ i, (M i).Sublist (L i)) : Separate M :=
  ⟨fun i => (h.1 i).sublist (v i), fun i j e _ a b =>
    h.2 i j e ((v i).subset a) ((v j).subset b)⟩

def Shorter (P W : A → Prop) (n : ℕ) (l m : List A) :=
  m.Sublist l ∧ (∀ x ∈ l, P x → x ∈ m) ∧ score W l ≤ n * score W m

theorem Shorter.trans (h : Shorter P W n l m) (w : Shorter P W k m t) :
    Shorter P W (n*k) l t :=
  ⟨w.1.trans h.1,fun x e d => w.2.1 _ (h.2.1 x e d) d,
    h.2.2.trans ((Nat.mul_le_mul_left _ w.2.2).trans (Nat.mul_assoc ..).ge)⟩

theorem batch (h : Separate L) (d : ∀ x, H x → ¬W x) (b : ∀ x, P x → ¬H x)
    (j : ∀ i, score P (L i) ≤ k) (t : ∀ i, score H (L i) ≤ n) :
    ∃ (F : Finset (A × A)) (M : I → List A), Partial H F ∧
      F.card ≤ Fintype.card I * (2*(k+1)) ∧
      ∀ i, Shorter P W (n+1) (L i) (M i) ∧
        ∀ (f g : A → A → Prop) U x y, Trip f U x y (L i) →
        (∀ p ∈ L i, ¬H p → ∀ q, f p q → g p q) →
        (∀ a ∈ F, ∀ q, f a.2 q → g a.1 q) → Trip g U x y (M i) := by
  choose M T v w u using fun i => compress H P W d b (L i)
  refine ⟨join T,M,join_partial h v,join_card (fun i => (w i).trans
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (j i)))),fun i => ⟨⟨(v i).sub,(v i).retains,
    (u i).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (t i)))⟩,?_⟩⟩
  intro f g U x y a m r
  exact a.shorten (v i) m (fun z b => r z (join_mem.mpr ⟨_,b⟩))

end Corridor
end Toth
