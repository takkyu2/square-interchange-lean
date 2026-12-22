module

public import Toth.Locality

/-! Stabilization on finite closed sets and bijectivity of the infinite period. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

/-- Every active bond has either both ends in S or both ends outside. -/
def ClosedLayer (c : Layer) (S : Finset Site) : Prop :=
  ∀ e : Edge, 0 < (c e).1 → (e.1 ∈ S ↔ tip e ∈ S)

theorem Trapped.closed {c : Layer} {x : Site} {n : ℕ} (h : Trapped c ∅ x n) :
    ∃ S, ClosedLayer c S ∧ x ∈ S ∧ ∀ y ∈ S, span x y ≤ n := by
  obtain ⟨S, hx, bd, cl⟩ := h
  have fin : S.Finite := by
    refine ((finite_Icc (x.1 - n) (x.1 + n)).prod (finite_Icc (x.2 - n) (x.2 + n))).subset ?_
    intro y hy
    have b := bd y hy
    simp only [span] at b
    simp only [mem_prod, mem_Icc]
    omega
  refine ⟨fin.toFinset, ?_, fin.mem_toFinset.mpr hx, fun y hy => bd y (fin.mem_toFinset.mp hy)⟩
  intro e ha
  rw [fin.mem_toFinset, fin.mem_toFinset]
  constructor
  · intro he
    exact (cl _ he (notMem_empty _) (true, e.2) ha).resolve_left (notMem_empty _)
  · intro he
    have h' : 0 < (c (leg (tip e) (false, e.2))).1 := by simpa [leg, tip] using ha
    have := (cl _ he (notMem_empty _) (false, e.2) h').resolve_left (notMem_empty _)
    simpa [move, tip] using this

theorem run_bijective (f : Edge → Site) (w : List Tick) : Function.Bijective (run f w) := by
  induction w with
  | nil => exact Function.bijective_id
  | cons t w ih => exact ih.comp (Equiv.swap t.1.1 (f t.1)).bijective

def localEdges (S : Finset Site) : Finset Edge := S ×ˢ Finset.univ

def interior (L : ℕ) (x : Site) : Prop :=
  lo L < x.1 ∧ x.1 < hi L ∧ lo L < x.2 ∧ x.2 < hi L

theorem eventually_interior (x : Site) : ∀ᶠ L in atTop, interior L x := by
  filter_upwards [eventually_ge_atTop (2 * (x.1.natAbs + x.2.natAbs + 2))] with L hL
  unfold interior hi lo
  omega

theorem interior.bond {L : ℕ} {e : Edge} (h : interior L e.1) : e ∈ bonds L := by
  simp only [bonds, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  exact ⟨⟨h.1.le, h.2.1.le⟩, ⟨h.2.2.1.le, h.2.2.2.le⟩⟩

theorem interior.start {L : ℕ} {e : Edge} (h : interior L e.1) :
    endpoint L e = tip e := by
  rcases e with ⟨x, _ | _⟩ <;>
    simp [Prod.ext_iff, endpoint, tip, step, nextCoord, h.2.1.ne, h.2.2.2.ne]

theorem interior.finish {L : ℕ} {e : Edge} (h : interior L (endpoint L e)) :
    endpoint L e = tip e := by
  rcases e with ⟨x, _ | _⟩ <;>
    simp [Prod.ext_iff, interior, endpoint, tip, step, nextCoord] at h ⊢ <;>
    split at * <;> simp_all

theorem filter_word {F G : Finset Edge} (sub : F ⊆ G) (c : Layer) :
    (word G c).filter (fun t => decide (t.1 ∈ F)) = word F c := by
  symm
  refine word_iff.mpr ⟨(nodup_word _ _).filter _, ?_, (pairwise_word _ _).filter _⟩
  intro t
  simp only [List.mem_filter, mem_word, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sub h.1, h.2⟩, h.1⟩⟩

theorem run_restrict {S : Finset Site} {L : ℕ} {c : Layer} (cl : ClosedLayer c S)
    (ins : ∀ y ∈ S, interior L y) (w : List Tick) (act : ∀ t ∈ w, 0 < (c t.1).1)
    {x : Site} (hx : x ∈ S) :
    run (endpoint L) w x = run tip (w.filter (fun t => decide (t.1 ∈ localEdges S))) x ∧
    run (endpoint L) w x ∈ S := by
  induction w generalizing x with
  | nil => exact ⟨rfl, hx⟩
  | cons t w ih =>
    have hc := cl t.1 (act _ (.head _))
    have rest := fun y => ih (fun u hu => act _ (.tail _ hu)) (x := y)
    have he : t.1 ∈ localEdges S ↔ t.1.1 ∈ S := by simp [localEdges]
    by_cases h : t.1.1 ∈ S
    · have ep := interior.start (e := t.1) (ins _ h)
      have mem : Equiv.swap t.1.1 (tip t.1) x ∈ S := by
        rw [Equiv.swap_apply_def]
        split_ifs <;> first | exact hx | exact h | exact hc.mp h
      simp only [List.filter_cons, decide_eq_true_eq, he, h, ↓reduceIte, run,
        List.foldl_cons, ep]
      exact rest _ mem
    · have ht : endpoint L t.1 ∉ S := by
        intro q
        have ep := interior.finish (ins _ q)
        exact h (hc.mpr (ep ▸ q))
      have eq := Equiv.swap_apply_of_ne_of_ne
        (show x ≠ t.1.1 by exact fun e => h (e ▸ hx))
        (show x ≠ endpoint L t.1 by exact fun e => ht (e ▸ hx))
      simp only [List.filter_cons, decide_eq_true_eq, he, h, ↓reduceIte, run,
        List.foldl_cons, eq]
      exact rest _ hx

def slab (L : ℕ) (c : Layer) : Site → Site := run (endpoint L) (word (bonds L) c)

def localRun (S : Finset Site) (c : Layer) : Site → Site := run tip (word (localEdges S) c)

theorem ClosedLayer.stable {S : Finset Site} {c : Layer} (cl : ClosedLayer c S)
    {x : Site} (hx : x ∈ S) :
    (∀ᶠ L in atTop, slab L c x = localRun S c x) ∧ localRun S c x ∈ S := by
  have h : ∀ᶠ L in atTop, slab L c x = localRun S c x ∧ localRun S c x ∈ S := by
    have inside : ∀ᶠ L in atTop, ∀ y ∈ S, interior L y :=
      (eventually_all_finset S).mpr fun y _ => eventually_interior y
    filter_upwards [inside] with L hL
    have sub : localEdges S ⊆ bonds L :=
      fun e he => interior.bond (hL _ (Finset.mem_product.mp he).1)
    obtain ⟨eq, mem⟩ := run_restrict cl hL (word (bonds L) c)
      (fun t ht => Nat.zero_lt_of_lt (mem_word.mp ht).2) hx
    rw [filter_word sub] at eq
    rw [eq] at mem
    exact ⟨eq, mem⟩
  exact ⟨h.mono fun _ q => q.1, h.exists.choose_spec.2⟩

def StableLimit (f : ℕ → Site → Site) (g : Site → Site) : Prop :=
  Function.Bijective g ∧ ∀ x, ∀ᶠ L in atTop, f L x = g x

def Regular (c : Layer) : Prop := ∀ x, ∃ n, Trapped c ∅ x n

theorem Regular.limit {c : Layer} (hc : Regular c) :
    ∃ g, StableLimit (fun L => slab L c) g := by
  have point (x : Site) : ∃ y, ∀ᶠ L in atTop, slab L c x = y := by
    obtain ⟨n, h⟩ := hc x
    obtain ⟨S, cl, hx, _⟩ := h.closed
    exact ⟨_, (cl.stable hx).1⟩
  choose g hg using point
  have inj : Function.Injective g := by
    intro x y h
    obtain ⟨L, he, hf⟩ := ((hg x).and (hg y)).exists
    exact (run_bijective (endpoint L) (word (bonds L) c)).1
      (he.trans (h.trans hf.symm))
  refine ⟨g, ⟨inj, ?_⟩, hg⟩
  intro x
  obtain ⟨n, h⟩ := hc x
  obtain ⟨S, cl, hx, _⟩ := h.closed
  have maps : ∀ y ∈ S, g y ∈ S := by
    intro y hy
    obtain ⟨L, he, hf⟩ := ((hg y).and (cl.stable hy).1).exists
    rw [← he, hf]
    exact (cl.stable hy).2
  let r : S → S := fun y => ⟨g y, maps y y.property⟩
  have ri : Function.Injective r := fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  obtain ⟨y, ey⟩ := Finite.surjective_of_injective ri ⟨x, hx⟩
  exact ⟨y.val, congrArg Subtype.val ey⟩

theorem StableLimit.comp {f f' : ℕ → Site → Site} {g g' : Site → Site}
    (h : StableLimit f g) (k : StableLimit f' g') :
    StableLimit (fun L => f L ∘ f' L) (g ∘ g') := by
  refine ⟨h.1.comp k.1, fun x => ?_⟩
  filter_upwards [k.2 x, h.2 (g' x)] with L a b
  simp only [Function.comp_apply, a, b]

theorem stable_plane {s : ℝ} {ω : Sample} (hω : ∀ i, Regular (ω i)) :
    StableLimit (fun L => box s L ω) (plane s ω) := by
  have ex : ∃ g, StableLimit (fun L => box s L ω) g := by
    unfold box
    generalize List.range (pieces s) = is
    induction is using List.reverseRecOn with
    | nil => exact ⟨id, Function.bijective_id, fun _ => Eventually.of_forall fun _ => rfl⟩
    | append_singleton is i ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨u, hu⟩ := (hω i).limit
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact ⟨u ∘ g, hu.comp hg⟩
  obtain ⟨g, hg⟩ := ex
  have eq : plane s ω = g := funext fun x => eq_plane_of_eventually (hg.2 x)
  exact eq.symm ▸ hg

theorem StableLimit.iterate {f : ℕ → Site → Site} {g : Site → Site}
    (h : StableLimit f g) (x : Site) (n : ℕ) :
    ∀ᶠ L in atTop, (f L)^[n] x = g^[n] x := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [ih, h.2 (g^[n] x)] with L he hf
    rw [Function.iterate_succ_apply', he, Function.iterate_succ_apply', hf]

theorem ae_regular (s : ℝ) (hs : 0 < s) : ∀ᵐ ω ∂law s, ∀ i, Regular (ω i) :=
  ae_all_iff.mpr fun i => (measurePreserving_eval_infinitePi
    (fun _ : ℕ => layerLaw s) i).quasiMeasurePreserving.ae (ae_trapped s hs)

theorem construction (s : ℝ) (hs : 0 < s) : Construction s := by
  refine ⟨inferInstance, measurable_plane s, ?_⟩
  filter_upwards [ae_regular s hs] with ω hω
  have h := stable_plane (s := s) hω
  exact ⟨h.1, h.iterate⟩

end Toth
