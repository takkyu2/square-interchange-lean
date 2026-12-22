module

public import Toth.KeepEnds

/-! One clock on the outside boundary needs at most two additional names for the gap tests. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

namespace Account

open Slots Slots.Cuts MeasureTheory Wiring Records Records.Given
open scoped ENNReal

namespace Renewal
namespace KeyEdit

open Toth.Trace.Pace ProbabilityTheory

variable {s : ℝ} {A D : Finset Site} {C : Set Site} {ω ξ : Sample}
  {p v : Score} {x y : Point} {u : Key} {i m n h j : ℕ} {e : Edge}
  {a b : ℝ≥0∞} {t : Pace.Times} {π : Equiv.Perm ℕ}


variable {F : Finset Edge} {z w : Tick} {δ : ℝ} {W : Group}

theorem pushes (k : Deletion ω u m π) (t : z ∈ ticks F (ω i)) (r : kept u m π i z) :
    rename u π i z ∈ ticks F (reduce ω u m π i) := by
  have h := mem_ticks.mp t
  exact mem_ticks.mpr ⟨h.1,(occurs_iff k i z).mpr ⟨h.2,r⟩⟩

theorem pulls (k : Deletion ω u m π) (t : z ∈ ticks F (reduce ω u m π i)) :
    ∃ w ∈ ticks F (ω i), rename u π i w = z := by
  let w := rename u π.symm i z
  have e : rename u π i w = z := unname u π.symm _ _
  rw [← e] at t
  have h := mem_ticks.mp t
  exact ⟨w,mem_ticks.mpr ⟨h.1,((occurs_iff k i w).mp h.2).1⟩,e⟩

theorem monotone (k : Deletion ω u m π) (q : Gapped F δ (ω i)) :
    Gapped F δ (reduce ω u m π i) := by
  constructor
  · intro t a
    obtain ⟨w,r,rfl⟩ := pulls k a
    rw [same_time]
    exact q.1 _ r
  intro t a z b g
  obtain ⟨w,r,rfl⟩ := pulls k a
  obtain ⟨y,d,rfl⟩ := pulls k b
  rw [same_time,same_time]
  exact q.2 _ r _ d (fun e => g (congrArg _ e))

theorem retain (k : Deletion ω u m π) (q : Gapped F δ (reduce ω u m π i))
    (j : ∀ z ∈ ticks F (ω i), kept u m π i z) : Gapped F δ (ω i) := by
  constructor
  · intro t a
    simpa only [same_time] using q.1 _ (pushes k a (j _ a))
  intro t a z b g
  simpa only [same_time] using q.2 _ (pushes k a (j _ a)) _ (pushes k b (j _ b))
    ((ren_inj ..).ne g)

theorem witness (q : ¬Gapped F δ (ω i)) (u : Key) :
    ∃ S ⊆ Finset.range (sizeAt ω u), S.card ≤ 2 ∧
      ∀ {m π}, Deletion ω u m π → (∀ j ∈ S, π j < m) → ¬Gapped F δ (reduce ω u m π i) := by
  rw [Gapped,not_and_or] at q
  rcases q with q|q
  · obtain ⟨z,q⟩ := not_forall.mp q
    have t := not_imp.mp q
    refine ⟨pick u i z,pick_sub (mem_ticks.mp t.1).2 _,(pick_le ..).trans (by decide),?_⟩
    intro m π k r p
    exact t.2 (by simpa only [same_time] using p.1 _ (pushes k t.1 (kept_pick r)))
  obtain ⟨z,q⟩ := not_forall.mp q
  obtain ⟨t,q⟩ := not_imp.mp q
  obtain ⟨w,q⟩ := not_forall.mp q
  obtain ⟨a,q⟩ := not_imp.mp q
  obtain ⟨g,q⟩ := not_imp.mp q
  refine ⟨pick u i z ∪ pick u i w,Finset.union_subset (pick_sub (mem_ticks.mp t).2 _)
    (pick_sub (mem_ticks.mp a).2 _),(Finset.card_union_le ..).trans
      (Nat.add_le_add (pick_le ..) (pick_le ..)),?_⟩
  intro m π k r p
  have v := p.2 _ (pushes k t (kept_pick fun _ j => r _ (Finset.mem_union_left _ j)))
    _ (pushes k a (kept_pick fun _ j => r _ (Finset.mem_union_right _ j))) ((ren_inj ..).ne g)
  exact q (by simpa only [same_time] using v)

theorem test (s δ : ℝ) (A : Finset Site) (ω : Sample) (u : Key) :
    ∃ S ⊆ Finset.range (sizeAt ω u), S.card ≤ 2 ∧ ∀ {m π}, Deletion ω u m π →
      (∀ j ∈ S, π j < m) → (Separated s A (reduce ω u m π) δ ↔ Separated s A ω δ) := by
  by_cases h : Separated s A ω δ
  · exact ⟨∅,Finset.empty_subset _,by simp,fun k _ => iff_of_true
      (fun i a => monotone k (h i a)) h⟩
  obtain ⟨i,q⟩ := not_forall.mp h
  obtain ⟨l,g⟩ := not_imp.mp q
  obtain ⟨S,j,d,r⟩ := witness g u
  exact ⟨S,j,d,fun k b => iff_of_false (fun p => r k b (p i l)) h⟩

theorem door_mem (s : door D e) (j : A ⊆ D) (l : e ∈ walls A) : dst D e ∈ A := by
  have h : dst A e ∈ A := (Finset.mem_filter.mp l).2.2
  have b := s.1
  unfold src at b
  unfold dst at *
  by_cases p : e.1 ∈ (D : Set Site)
  · simp only [p,ite_true] at b ⊢
    split at h <;> first | assumption | exact (b (j h)).elim
  simp only [p,ite_false]
  split at h <;> first | assumption | exact (p (j h)).elim

theorem away (k : Deletion ω u m π) (h : u.2 ∉ walls A) :
    Separated s A (reduce ω u m π) δ ↔ Separated s A ω δ := by
  refine ⟨fun p i e => retain k (p i e) ?_,fun p i e => monotone k (p i e)⟩
  intro z w c
  exact (h ((congrArg Prod.snd c : z.1 = u.2) ▸ (mem_ticks.mp w).1)).elim

def SameTests (s : ℝ) (W : Group) (δ : ℝ) (ω ξ : Sample) :=
  ∀ A ∈ W, Separated s A ξ δ ↔ Separated s A ω δ

theorem all_tests (s δ : ℝ) (ω : Sample) (h : Separate W) (j : ∀ A ∈ W, A ⊆ D)
    (e : door D u.2) :
    ∃ S ⊆ Finset.range (sizeAt ω u), S.card ≤ 2 ∧ ∀ {m π}, Deletion ω u m π →
      (∀ j ∈ S, π j < m) → SameTests s W δ ω (reduce ω u m π) := by
  by_cases y : ∃ A ∈ W, u.2 ∈ walls A
  · obtain ⟨A,l,w⟩ := y
    obtain ⟨S,d,f,v⟩ := test s δ A ω u
    refine ⟨S,d,f,?_⟩
    intro m π k b B t
    by_cases a : A = B
    · subst B; exact v k b
    exact away k fun p => Finset.disjoint_left.mp (show Disjoint A B from h l t a)
      (door_mem e (j _ l) w) (door_mem e (j _ t) p)
  exact ⟨∅,Finset.empty_subset _,by simp,fun k _ A a => away k fun p => y ⟨A,a,p⟩⟩

theorem two_paths (h : Separate W) (j : ∀ A ∈ W, A ⊆ D) (e : door D u.2)
    (g : Distinct ω) (b : 6 ≤ sizeAt ω u) (δ : ℝ) {I : Type*} {c : Site → I} {P Q : Route}
    (p : Starts s ω D C c x P) (q : Starts s ω D C c y Q) :
    ∃ π ∈ optionsFor (sizeAt ω u) 6, SameTests s W δ ω (reduce ω u 6 π) ∧
      Starts s (reduce ω u 6 π) D C c (move u π x) (rewire u π P) ∧
      Starts s (reduce ω u 6 π) D C c (move u π y) (rewire u π Q) := by
  obtain ⟨S,d,f,v⟩ := all_tests s δ ω h j e
  obtain ⟨π,r,a⟩ := reserve b (by omega) (S ∪ (pairEnds u x P ∪ pairEnds u y Q))
    (Finset.union_subset d (Finset.union_subset (ends_sub p _) (ends_sub q _)))
    ((Finset.card_union_le ..).trans (Nat.add_le_add f ((Finset.card_union_le ..).trans
      (Nat.add_le_add (ends_le ..) (ends_le ..)))))
  have k : Deletion ω u 6 π := ⟨b,r⟩
  simp only [Finset.forall_mem_union] at a
  exact ⟨π,r,v k a.1,starts_of_ends k g e p a.2.1,starts_of_ends k g e q a.2.2⟩

end KeyEdit
end Renewal
end Account
end Room
end Trace
end Toth
