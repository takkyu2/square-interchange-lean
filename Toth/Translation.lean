module

public import Toth.Limits

/-! Translation covariance from the actual clock field, including tie ordering. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

def edgeShift (v : Site) : Equiv.Perm Edge :=
  (Equiv.addRight v).prodCongr (Equiv.refl _)

def tickShift (v : Site) : Equiv.Perm Tick := (edgeShift v).prodCongr (Equiv.refl _)

def pull (v : Site) (c : Layer) : Layer := fun e => c (edgeShift v e)

def shift (v : Site) (ω : Sample) : Sample := fun i => pull v (ω i)

theorem measure_pull (s : ℝ) (v : Site) :
    MeasurePreserving (pull v) (layerLaw s) (layerLaw s) := by
  have eq : pull v = MeasurableEquiv.piCongrLeft (fun _ : Edge => Clock) (edgeShift v).symm := by
    funext c e
    obtain ⟨f, rfl⟩ := (edgeShift v).symm.surjective e
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp [pull]
  rw [eq]
  exact ⟨(MeasurableEquiv.piCongrLeft _ _).measurable,
    Measure.infinitePi_map_piCongrLeft (fun _ => clockLaw s) _⟩

theorem measure_shift (s : ℝ) (v : Site) : MeasurePreserving (shift v) (law s) (law s) := by
  refine ⟨Measurable.of_eval fun i => (measure_pull s v).measurable.comp
    (measurable_pi_apply i), ?_⟩
  unfold law shift
  rw [Measure.infinitePi_map_pi _ (fun _ => (measure_pull s v).measurable)]
  simp only [(measure_pull s v).map_eq]

theorem shift_tip (v : Site) (e : Edge) : tip (edgeShift v e) = tip e + v := by
  change e.1 + v + step e.2 = e.1 + step e.2 + v
  exact add_right_comm _ _ _

theorem order_shift (v : Site) (c : Layer) (t u : Tick) :
    (tickOrder c).le (tickShift v t) (tickShift v u) ↔ (tickOrder (pull v c)).le t u := by
  change key c (tickShift v t) ≤ key c (tickShift v u) ↔ key (pull v c) t ≤ key (pull v c) u
  simp [Prod.Lex.le_iff, key, pull, tickShift, edgeShift]

def moveSet (v : Site) (S : Finset Site) : Finset Site := S.image (· + v)

@[simp] theorem mem_moveSet (v x : Site) (S : Finset Site) :
    x + v ∈ moveSet v S ↔ x ∈ S := by simp [moveSet]

theorem shift_closed {v : Site} {c : Layer} {S : Finset Site} (cl : ClosedLayer (pull v c) S) :
    ClosedLayer c (moveSet v S) := by
  intro e
  obtain ⟨a, rfl⟩ := (edgeShift v).surjective e
  intro ha
  rw [shift_tip]
  change a.1 + v ∈ moveSet v S ↔ tip a + v ∈ moveSet v S
  rw [mem_moveSet, mem_moveSet]
  exact cl _ ha

theorem shift_word (v : Site) (c : Layer) (S : Finset Site) :
    word (localEdges (moveSet v S)) c = (word (localEdges S) (pull v c)).map (tickShift v) := by
  refine word_iff.mpr ⟨(nodup_word _ _).map (tickShift v).injective, ?_, ?_⟩
  · intro u
    obtain ⟨t, rfl⟩ := (tickShift v).surjective u
    rw [List.mem_map_of_injective (tickShift v).injective, mem_word]
    change _ ↔ (t.1.1 + v, t.1.2) ∈ localEdges (moveSet v S) ∧
      t.2 < (pull v c t.1).1
    simp [localEdges]
  · exact (pairwise_word _ _).map _ fun t u => (order_shift v c t u).mpr

theorem shift_run (v : Site) (w : List Tick) (x : Site) :
    run tip (w.map (tickShift v)) (x+v) = run tip w x + v := by
  induction w generalizing x with
  | nil => rfl
  | cons t w ih =>
    have eq : Equiv.swap (tickShift v t).1.1 (tip (tickShift v t).1) (x+v) =
        Equiv.swap t.1.1 (tip t.1) x + v := by
      change Equiv.swap (t.1.1+v) (tip (edgeShift v t.1)) (x+v) = _
      rw [shift_tip]
      simp only [Equiv.swap_apply_def, add_left_inj]
      split_ifs <;> rfl
    simp only [run, List.map_cons, List.foldl_cons, eq]
    exact ih _

theorem shift_local (v : Site) (c : Layer) (S : Finset Site) (x : Site) :
    localRun (moveSet v S) c (x+v) = localRun S (pull v c) x + v := by
  unfold localRun
  rw [shift_word, shift_run]

theorem translated_slab {v : Site} {c : Layer} (h : Regular (pull v c)) (x : Site) :
    ∃ y, ∀ᶠ L in atTop, slab L (pull v c) x = y ∧ slab L c (x+v) = y + v := by
  obtain ⟨n, hn⟩ := h x
  obtain ⟨S, cl, hx, _⟩ := hn.closed
  refine ⟨localRun S (pull v c) x, ?_⟩
  filter_upwards [(cl.stable hx).1, ((shift_closed cl).stable
    ((mem_moveSet v _ _).mpr hx)).1] with L a b
  exact ⟨a, b.trans (shift_local _ _ _ _)⟩

theorem translated_plane {s : ℝ} {v : Site} {ω : Sample}
    (h : ∀ i, Regular (shift v ω i)) (x : Site) :
    plane s (shift v ω) x + v = plane s ω (x+v) := by
  have ex : ∃ y, ∀ᶠ L in atTop,
      box s L (shift v ω) x = y ∧ box s L ω (x+v) = y + v := by
    unfold box
    generalize List.range (pieces s) = is
    induction is using List.reverseRecOn with
    | nil => exact ⟨x, Eventually.of_forall fun _ => ⟨rfl, rfl⟩⟩
    | append_singleton is i ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨z, hz⟩ := translated_slab (v := v) (c := ω i) (h i) y
      refine ⟨z, ?_⟩
      filter_upwards [hy, hz] with L a b
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, a.1, a.2]
      exact b
  obtain ⟨y, hy⟩ := ex
  rw [eq_plane_of_eventually (hy.mono fun _ q => q.1),
    eq_plane_of_eventually (hy.mono fun _ q => q.2)]

theorem translated_iterate {s : ℝ} {v : Site} {ω : Sample}
    (h : ∀ i, Regular (shift v ω i)) (x : Site) (n : ℕ) :
    (plane s (shift v ω))^[n] x + v = (plane s ω)^[n] (x+v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', translated_plane h, ih]

theorem infinite_prob (s : ℝ) (hs : 0 < s) (x : Site) :
    law s {ω | InfiniteAt (plane s ω) x} = law s {ω | InfiniteAt (plane s ω) 0} := by
  rw [← (measure_shift s x).measure_preimage (measurable_infinite s 0).nullMeasurableSet]
  apply measure_congr
  filter_upwards [(measure_shift s x).quasiMeasurePreserving.ae (ae_regular s hs)] with ω h
  change InfiniteAt (plane s ω) x ↔ InfiniteAt (plane s (shift x ω)) 0
  refine forall_congr' fun i => ?_
  have eq := translated_iterate (s := s) (v := x) (ω := ω) h 0 (i+1)
  rw [zero_add] at eq
  rw [← eq]
  exact not_congr ⟨fun e => add_right_cancel (e.trans (zero_add x).symm),
    fun e => by rw [e, zero_add]⟩

theorem absence_of_zero (s : ℝ) (hs : 0 < s) (h : theta s = 0) : Absence s := by
  have h0 : law s {ω | InfiniteAt (plane s ω) 0} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
  refine ⟨construction s hs, limits s hs, h, h0, ?_, h ▸ cutoff_limit s⟩
  rw [ofPred_exists]
  exact measure_iUnion_null fun x => (infinite_prob s hs x).trans h0

end Toth
