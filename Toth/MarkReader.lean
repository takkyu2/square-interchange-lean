module

public import Toth.Arc
public import Toth.Routing

/-! Two uses of a mark bit and at most two uses of a clock switch over all marked arcs. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

open Readers Finset

variable {π ρ : Site → Site} {ξ η : Mask} {x y z : Site} {n m N : ℕ}

theorem uses_succ : Uses π ξ x (n+1) ↔ Uses π ξ x n ∧ ξ (π^[n+1] x) = false := by
  constructor
  · exact fun h => ⟨h.mono (by omega),h.2 n (by omega)⟩
  rintro ⟨h,k⟩
  refine ⟨h.1,fun i hi => ?_⟩
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
  · exact h.2 i l
  exact k

structure Agrees (N : ℕ) (x : Site) (π ρ : Site → Site) (ξ η : Mask) : Prop where
  start : η x = ξ x
  step : ∀ n < N, Uses π ξ x n → ρ (π^[n] x) = π (π^[n] x) ∧ η (π^[n+1] x) = ξ (π^[n+1] x)

theorem Agrees.path (e : Agrees N x π ρ ξ η) (hn : n ≤ N) :
    (Uses ρ η x n ↔ Uses π ξ x n) ∧ (Uses π ξ x n → ρ^[n] x = π^[n] x) := by
  induction n with
  | zero => simp [Uses,e.start]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have v (h : Uses π ξ x n) : ρ^[n+1] x = π^[n+1] x := by
      rw [iterate_succ_apply',b h,(e.step n hn h).1,iterate_succ_apply']
    rw [uses_succ,uses_succ,a]
    exact ⟨and_congr_right (fun h => by rw [v h,(e.step n hn h).2]),fun h => v h.1⟩

theorem Agrees.next (e : Agrees N x π ρ ξ η) (hn : n < N) (h : Uses π ξ x n) :
    ρ^[n+1] x = π^[n+1] x := by
  rw [iterate_succ_apply',(e.path hn.le).2 h,(e.step n hn h).1,iterate_succ_apply']

theorem Agrees.equal (e : Agrees N x π ρ ξ η) (X : Pay) :
    reward (Set.Iio N) X ρ η x = reward (Set.Iio N) X π ξ x := by
  apply reward_unique
  intro n hn
  change n < N at hn
  refine ⟨?_,fun h i hi => ?_⟩
  · rw [Arc,Arc,(e.path hn.le).1]
    exact and_congr_right fun a => by rw [e.next hn a,(e.step n hn a).2]
  rcases lt_or_eq_of_le hi with l|rfl
  · exact (e.path (by omega : i ≤ N)).2 (h.1.mono (by omega))
  exact e.next hn h.1

variable {G : Type} [DecidableEq G] [Fintype G] {J : Finset Site}
  {F : Finset G} {P : (G → Bool) → Site → Site}

abbrev Combo (G : Type) (J : Finset Site) := G ⊕ ↥J

def lamps (z : Combo G J → Bool) : Mask := fun y =>
  if h : y ∈ J then z (.inr ⟨y,h⟩) else false

def keys (z : Combo G J → Bool) : G → Bool := z ∘ Sum.inl

variable (d : Routing F P) (N : ℕ)

def query (x : Site) (z : Combo G J → Bool) (g : Combo G J) : Prop :=
  let π := P (keys z)
  let ξ := lamps z
  match g with
  | .inl i => ∃ n < N, Uses π ξ x n ∧ i ∈ d.read (keys z) (π^[n] x)
  | .inr y => y.val = x ∨ ∃ n < N, Uses π ξ x n ∧ y.val = π^[n+1] x

def queries (x : Site) (z : Combo G J → Bool) := univ.filter (query d N x z)

variable {d N} {b : Combo G J → Bool} {g : Combo G J}

theorem mem_queries : g ∈ queries d N x b ↔ query d N x b g := by simp [queries]

omit [Fintype G] in
theorem lamps_fixed (h : ∀ y : J, g = Sum.inr y → y.val ≠ z) (v : Bool) :
    lamps (update b g v) z = lamps b z := by
  unfold lamps
  split
  next hz =>
    exact update_of_ne (fun e => h ⟨z,hz⟩ e.symm rfl) _ _
  rfl

theorem keys_fixed (h : g ∉ queries d N x b) (hn : n < N)
    (a : Uses (P (keys b)) (lamps b) x n) (v : Bool) :
    let y := (P (keys b))^[n] x
    d.read (keys (update b g v)) y = d.read (keys b) y ∧
    P (keys (update b g v)) y = P (keys b) y := by
  cases g with
  | inl i =>
    have eq : keys (update b (.inl i) v) = update (keys b) i v := by
      funext j
      by_cases e : j = i
      · simp [keys,e]
      simp [keys,e]
    rw [eq]
    exact d.fixed _ _ i (fun k => h (mem_queries.mpr ⟨n,hn,a,k⟩)) v
  | inr j => simp [show keys (update b (.inr j) v) = keys b by ext; simp [keys]]

theorem agrees (h : g ∉ queries d N x b) (v : Bool) :
    Agrees N x (P (keys b)) (P (keys (update b g v))) (lamps b) (lamps (update b g v)) := by
  refine ⟨lamps_fixed ?_ v,?_⟩
  · rintro y rfl he
    exact h (mem_queries.mpr (.inl he))
  intro n hn k
  refine ⟨(keys_fixed h hn k v).2,lamps_fixed ?_ v⟩
  rintro y rfl he
  exact h (mem_queries.mpr (.inr ⟨n,hn,k,he⟩))

theorem queries_fixed (h : g ∉ queries d N x b) (v : Bool) :
    queries d N x (update b g v) = queries d N x b := by
  have e := agrees h v
  ext i
  rw [mem_queries,mem_queries]
  cases i with
  | inl i =>
    simp only [query]
    apply exists_congr
    intro n
    apply and_congr_right
    intro hn
    rw [(e.path hn.le).1]
    exact and_congr_right fun a => by rw [(e.path hn.le).2 a,(keys_fixed h hn a v).1]
  | inr i =>
    simp only [query]
    apply or_congr Iff.rfl
    apply exists_congr
    intro n
    apply and_congr_right
    intro hn
    rw [(e.path hn.le).1]
    exact and_congr_right fun a => by rw [e.next hn a]

theorem reward_reads (d : Routing F P) (N : ℕ) (x : Site) (X : Pay) :
    Reads (queries (J := J) d N x) (fun b => reward (Set.Iio N) X (P (keys b)) (lamps b) x) :=
  ⟨fun _ _ h => queries_fixed h,fun _ _ h v => (agrees h v).equal X⟩

theorem hits_le {I : Type*} (A : Finset I) (R : I → Site → Prop) (S : Finset Site)
    (bound : S.card ≤ 2) (all : ∀ i ∈ A, ∃ x ∈ S, R i x)
    (uniq : ∀ i j x, R i x → R j x → i = j) : A.card ≤ 2 := by
  let f : ↥A → ↥S := fun i => ⟨(all i.val i.property).choose,
    (all i.val i.property).choose_spec.1⟩
  have g (i : A) : R i.val (f i).val := (all i.val i.property).choose_spec.2
  have hi : Injective f := fun i j he => Subtype.ext (uniq _ _ _ (g i) (he.symm ▸ g j))
  have h := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_coe] at h
  exact h.trans bound

theorem arcs_two (d : Routing F P) (N : ℕ) (A : Finset Site) :
    ReadTwo (fun a : ↥A => queries (J := J) d N a.val) := by
  intro b i
  let π := P (keys b)
  let ξ := lamps b
  have hi := (d.bij (keys b)).1
  cases i with
  | inl i =>
    obtain ⟨S,hS,k⟩ := d.ports (keys b) i
    apply hits_le _ (fun a y => ∃ n, Uses π ξ a.val n ∧ π^[n] a.val = y) S hS
    · intro a ha
      obtain ⟨n,_,hn,he⟩ := mem_queries.mp (mem_filter.mp ha).2
      exact ⟨_,k _ he,n,hn,rfl⟩
    rintro a a' y ⟨n,h,e⟩ ⟨m,h',e'⟩
    exact Subtype.ext (h.disjoint h' hi (e.trans e'.symm))
  | inr i =>
    let D := users (fun a : ↥A => queries (J := J) d N a.val) b (.inr i)
    have k (a : ↥A) (ha : a ∈ D) (h : i.val ≠ a.val) :
        ∃ n, Uses π ξ a.val n ∧ i.val = π^[n+1] a.val := by
      have g : query d N a.val b (.inr i) := mem_queries.mp (mem_filter.mp ha).2
      simp only [query] at g
      obtain ⟨n,_,e⟩ := g.resolve_left h
      exact ⟨n,e⟩
    let E := D.filter fun a => i.val ≠ a.val
    have hE : E.card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha a' ha'
      obtain ⟨n,p,e⟩ := k a (mem_filter.mp ha).1 (mem_filter.mp ha).2
      obtain ⟨m,q,f⟩ := k a' (mem_filter.mp ha').1 (mem_filter.mp ha').2
      rw [iterate_succ_apply'] at e f
      exact Subtype.ext (p.disjoint q hi (hi (e.symm.trans f)))
    have hD : (D.filter fun a => i.val = a.val).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha a' ha'
      exact Subtype.ext ((mem_filter.mp ha).2.symm.trans (mem_filter.mp ha').2)
    change D.card ≤ 2
    have e := card_filter_add_card_filter_not (s := D) (fun a => i.val = a.val)
    rw [← e]
    exact Nat.add_le_add hD hE

end Marks
end Toth
