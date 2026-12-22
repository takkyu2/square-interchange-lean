module

public import Toth.Marks

/-! Splitting an interval between successive marks at any of its unmarked interior sites. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

variable {π ρ : Site → Site} {ξ : Mask} {x y z : Site} {i j n : ℕ} {b : Bool}

theorem of_unmarked (h : ξ x = false) (k : ∀ u < n, ξ (π^[u+1] x) = false)
    (m : ξ (π^[n+1] x) = true) : First π ξ x false n := by
  refine ⟨fun l hl he => ?_,h,k,m⟩
  have eq : π^[n+1] x = π^[n-l] x := by
    rw [show n+1 = (n-l)+(l+1) by omega,iterate_add_apply,he]
  rw [eq] at m
  cases e : n-l with
  | zero => rw [e,iterate_zero_apply,h] at m; contradiction
  | succ a => rw [e,k a (by omega)] at m; contradiction

theorem of_marked (h : ξ x = true) (k : ∀ u < n, ξ (π^[u+1] x) = false)
    (m : ξ (π^[n+1] x) = true) (e : π^[n+1] x ≠ x) : First π ξ x true n := by
  refine ⟨fun l hl he => ?_,h,k,m⟩
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hl) with l'|rfl
  · have t := k l l'
    rw [he,h] at t
    contradiction
  exact e he

theorem past_of_image (h : LeftInverse ρ π) (x : Site) (hu : i ≤ n) :
    ρ^[i] (π^[n] x) = π^[n-i] x := by
  conv_lhs => rw [← Nat.add_sub_of_le hu,iterate_add_apply]
  exact h.iterate i _

theorem split_interval (h : LeftInverse ρ π) (x : Site) (i j : ℕ) (ξ : Mask) :
    let y := π^[i+1] x
    First π ξ x true (i+j+1) ↔
      First ρ ξ y false i ∧ First π ξ y false j ∧ π^[j+1] y ≠ ρ^[i+1] y := by
  intro y
  have past (u : ℕ) (hu : u < i) : ρ^[u+1] y = π^[i-1-u+1] x := by
    unfold y
    rw [past_of_image h x (by omega)]
    congr 2
    omega
  have e : ρ^[i+1] y = x := h.iterate _ _
  have f : π^[j+1] y = π^[i+j+1+1] x := by
    unfold y
    rw [← iterate_add_apply,show j+1+(i+1) = i+j+1+1 by omega]
  have fut (u : ℕ) : π^[u+1] y = π^[i+u+1+1] x := by
    unfold y
    rw [← iterate_add_apply,show u+1+(i+1) = i+u+1+1 by omega]
  rw [f,e]
  constructor
  · rintro ⟨hl,hx,k,m⟩
    have hy : ξ y = false := k i (by omega)
    exact ⟨of_unmarked hy (fun u hu => (congrArg ξ (past u hu)).trans (k _ (by omega)))
      ((congrArg ξ e).trans hx),of_unmarked hy
      (fun u hu => (congrArg ξ (fut u)).trans (k _ (by omega))) ((congrArg ξ f).trans m),
      hl _ (by omega)⟩
  rintro ⟨a,d,ne⟩
  refine of_marked ((congrArg ξ e.symm).trans a.2.2.2) (fun u hu => ?_)
    ((congrArg ξ f.symm).trans d.2.2.2) ne
  rcases lt_trichotomy u i with l|rfl|l
  · have t := a.2.2.1 (i-1-u) (by omega)
    rw [past _ (by omega),show i-1-(i-1-u) = u by omega] at t
    exact t
  · exact a.2.1
  have t := d.2.2.1 (u-i-1) (by omega)
  rw [fut,show i+(u-i-1)+1 = u by omega] at t
  exact t

theorem First.translate {π' : Site → Site} {ξ' : Mask} (v : Site)
    (hv : ∀ z n, π'^[n] z + v = π^[n] (z+v)) (hξ : ∀ z, ξ' z = ξ (z+v)) :
    First π' ξ' x b n ↔ First π ξ (x+v) b n := by
  simp only [First,Long,hξ,← hv,ne_eq,add_left_inj]


def draw (v : Site) (ξ : Mask) : Mask := fun x => ξ (x+v)
def translate (v : Site) (z : World) : World := (shift v z.1,draw v z.2)
def advance (s : ℝ) (n : ℕ) (w : World) := translate (pos s n w.1) w

theorem measure_draw (t : ℝ) (v : Site) :
    MeasurePreserving (draw v) (fieldLaw t) (fieldLaw t) := by
  let e := Equiv.addRight v
  have eq : draw v = MeasurableEquiv.piCongrLeft (fun _ => Bool) e.symm := by
    funext ξ x
    obtain ⟨y,rfl⟩ := e.symm.surjective x
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    exact congrArg ξ (e.apply_symm_apply y)
  rw [eq]
  exact ⟨MeasurableEquiv.measurable _,Measure.infinitePi_map_piCongrLeft (fun _ => coin t) _⟩

theorem measure_translate (s t : ℝ) (v : Site) :
    MeasurePreserving (translate v) (joint s t) (joint s t) :=
  (measure_shift s v).prod (measure_draw t v)

theorem measure_advance (s t : ℝ) (hs : 0 < s) (n : ℕ) :
    MeasurePreserving (advance s n) (joint s t) (joint s t) := by
  have md : Measurable (fun w : Mask × Site => draw w.2 w.1) :=
    measurable_from_prod_countable_left fun v => (measure_draw t v).measurable
  have ma : Measurable (advance s n) :=
    ((measurable_reroot s n).comp measurable_fst).prodMk
      (md.comp (measurable_snd.prodMk ((measurable_pos s n).comp measurable_fst)))
  refine ⟨ma,?_⟩
  ext A ha
  rw [Measure.map_apply ma ha,joint,Measure.prod_apply (ha.preimage ma),Measure.prod_apply ha]
  have eq (ω : Sample) : (fieldLaw t) (Prod.mk ω ⁻¹' (advance s n ⁻¹' A)) =
      (fieldLaw t) (Prod.mk (reroot s n ω) ⁻¹' A) :=
    (measure_draw t (pos s n ω)).measure_preimage
      (ha.preimage (measurable_prodMk_left (x := reroot s n ω))).nullMeasurableSet
  simp_rw [eq]
  exact (measure_reroot s hs n).lintegral_comp (measurable_measure_prodMk_left ha)

theorem shift_valid (s t : ℝ) (hs : 0 < s) :
    ∀ᵐ w ∂joint s t, ∀ v : Site, (∀ i, Regular (shift v w.1 i)) ∧
      (∀ i, Regular (shift v (Reversal.backward s w.1) i)) := by
  refine ae_all_iff.mpr fun v => ?_
  have reg := (measure_shift s v).quasiMeasurePreserving.ae (ae_regular s hs)
  exact measurePreserving_fst.quasiMeasurePreserving.ae
    (reg.and ((Reversal.measure_backward s).quasiMeasurePreserving.ae reg))

theorem forward_shift {s : ℝ} {w : World} {v : Site} (h : ∀ i, Regular (shift v w.1 i))
    (b : Bool) (x : Site) : forward s b x (translate v w) + v = forward s b (x+v) w := by
  have e (n : ℕ) : First (plane s (shift v w.1)) (draw v w.2) x b n ↔
      First (plane s w.1) w.2 (x+v) b n :=
    First.translate v (translated_iterate h) (fun _ => rfl)
  by_cases hn : ∃ n, First (plane s w.1) w.2 (x+v) b n
  · obtain ⟨n,hn⟩ := hn
    simp only [forward,translate]
    rw [((e n).mpr hn).point_eq,hn.point_eq,translated_iterate h]
  have h' := mt (exists_congr e).mp hn
  simp [forward,translate,point,h',hn]


theorem sq_shift (x y v : Site) : sqDist (x+v) (y+v) = sqDist x y := by
  simp [sqDist]

theorem gap_det (h : LeftInverse ρ π) (ξ : Mask) (x : Site) (i j : ℕ) :
    let y := π^[i+1] x
    (if First ρ ξ y false i ∧ First π ξ y false j then
       sqDist (ρ^[i+1] y) (π^[j+1] y) else 0) =
    (if First π ξ x true (i+j+1) then sqDist x (π^[i+j+1+1] x) else 0) := by
  intro y
  have hh := split_interval h x i j ξ
  dsimp only at hh
  simp only [hh]
  change _ = if First ρ ξ y false i ∧ First π ξ y false j ∧ π^[j+1] y ≠ ρ^[i+1] y
    then _ else _
  have e : ρ^[i+1] y = x := h.iterate _ _
  have f : π^[j+1] y = π^[i+j+1+1] x := by
    unfold y
    rw [← iterate_add_apply,show j+1+(i+1) = i+j+1+1 by omega]
  rw [e,f]
  by_cases d : π^[i+j+1+1] x = x
  · simp [d,sqDist]
  simp only [ne_eq,d,not_false_eq_true,and_true]

end Marks
end Toth
