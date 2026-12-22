module

public import Toth.Quick
public import Toth.Reversal

/-! All eight lattice orientations act on the clock field and on traces off the null set of ties. -/

@[expose] public section
noncomputable section

open Classical Function Set MeasureTheory ProbabilityTheory Filter

namespace Toth
namespace Trace

namespace Frame


variable (d : Dir) (b : Bool)

def site : Equiv.Perm Site where
  toFun x := wall d x.1 (if b then x.2 else -x.2)
  invFun x := (coord d x, if b then along d x else -along d x)
  left_inv := by
    rintro ⟨x,y⟩
    rcases d with ⟨_|_,_|_⟩ <;> cases b <;> simp [wall,along,coord,axis]
  right_inv := by
    intro x
    cases b <;> simp [decompose]

def face (a : Bool) : Dir := if a then (b,!d.2) else d

theorem face_inj {u v : Bool} (h : (face d b u).2 = (face d b v).2) : u = v := by
  cases u <;> cases v <;> cases d with | mk c z => cases z <;> simp_all [face]

def flipEdge (e : Edge) : Edge := leg (site d b e.1) (face d b e.2)

theorem bijective : Bijective (flipEdge d b) := by
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩ h
    have a := face_inj d b (u := i) (v := j) (show (flipEdge d b (x,i)).2 = (flipEdge d b (y,j)).2 from congrArg Prod.snd h)
    subst j
    by_cases e : (face d b i).1 = true <;> simpa [flipEdge,leg,e] using h
  rintro ⟨y,j⟩
  obtain ⟨i,rfl⟩ : ∃ i, (face d b i).2 = j := by
    rcases d with ⟨u,_|_⟩ <;> cases j <;> first | exact ⟨true,rfl⟩ | exact ⟨false,rfl⟩
  refine ⟨((site d b).symm (if (face d b i).1 then y else y + step (face d b i).2),i),?_⟩
  simp only [flipEdge,leg,Equiv.apply_symm_apply]
  split <;> simp

def edge := Equiv.ofBijective _ (bijective d b)
def ring := (edge d b).prodCongr (Equiv.refl ℕ)
def pt := (site d b).prodCongr ((Equiv.refl ℕ).prodCongr (ring d b).optionCongr)

theorem tip_eq (e : Edge) : site d b (tip e) = move (site d b e.1) (face d b e.2) := by
  rcases d with ⟨_|_,_|_⟩ <;> cases b <;> rcases e with ⟨x,_|_⟩ <;>
    simp [site,wall,face,tip,move,step] <;> omega

theorem ends (e : Edge) :
    ((edge d b e).1 = site d b e.1 ∧ tip (edge d b e) = site d b (tip e)) ∨
      ((edge d b e).1 = site d b (tip e) ∧ tip (edge d b e) = site d b e.1) := by
  rw [tip_eq]
  change ((leg _ _).1 = _ ∧ tip (leg _ _) = _) ∨ ((leg _ _).1 = _ ∧ tip (leg _ _) = _)
  simp only [tip,leg,move]
  split <;> simp

theorem adjacent_iff (x : Site) (e : Edge) :
    adjacent x e ↔ adjacent (site d b x) (edge d b e) := by
  rcases ends d b e with ⟨f,g⟩|⟨f,g⟩ <;> simp [adjacent,f,g,or_comm]

theorem swap (x : Site) (e : Edge) :
    site d b (Equiv.swap e.1 (tip e) x) =
      Equiv.swap (edge d b e).1 (tip (edge d b e)) (site d b x) := by
  suffices site d b (Equiv.swap e.1 (tip e) x) =
      Equiv.swap (site d b e.1) (site d b (tip e)) (site d b x) by
    rcases ends d b e with ⟨f,g⟩|⟨f,g⟩
    · rwa [f,g]
    rwa [f,g,Equiv.swap_comm (site d b (tip e))]
  simp only [Equiv.swap_apply_def,Equiv.apply_eq_iff_eq]
  split_ifs <;> rfl

def changeLayer (c : Layer) : Layer := fun e => c (edge d b e)
def rearrange (ω : Sample) : Sample := fun i => changeLayer d b (ω i)

theorem mp (s : ℝ) : MeasurePreserving (rearrange d b) (law s) (law s) := by
  have mp : MeasurePreserving (changeLayer d b) (layerLaw s) (layerLaw s) := by
    have eq : changeLayer d b =
        MeasurableEquiv.piCongrLeft (fun _ : Edge => Clock) (edge d b).symm := by
      funext c e
      obtain ⟨f, rfl⟩ := (edge d b).symm.surjective e
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      simp [changeLayer]
    rw [eq]
    exact ⟨(MeasurableEquiv.piCongrLeft _ _).measurable,
      Measure.infinitePi_map_piCongrLeft (fun _ => clockLaw s) _⟩
  refine ⟨Measurable.of_eval fun i => mp.measurable.comp (measurable_pi_apply i), ?_⟩
  unfold law rearrange
  rw [Measure.infinitePi_map_pi _ (fun _ => mp.measurable)]
  simp only [mp.map_eq]

theorem order_time {c : Layer} (hc : Injective (Slots.time c)) (t u : Tick) :
    (tickOrder c).le t u ↔ Slots.time c t ≤ Slots.time c u := by
  change key c t ≤ key c u ↔ _
  rcases eq_or_ne t u with rfl | h
  · exact iff_of_true le_rfl le_rfl
  exact ⟨fun he => le_of_lt (show Slots.time c t < Slots.time c u from
    (Prod.Lex.le_iff.mp he).resolve_right fun e => h (hc e.1)),
    fun he => Prod.Lex.le_iff.mpr (.inl (he.lt_of_ne (hc.ne h)))⟩

theorem order {c : Layer} (hc : Injective (Slots.time c)) (t u : Tick) :
    (tickOrder (changeLayer d b c)).le t u ↔
      (tickOrder c).le (ring d b t) (ring d b u) :=
  (order_time (c := changeLayer d b c) (hc.comp (ring d b).injective) _ _).trans
    (order_time hc (ring d b t) (ring d b u)).symm

variable {ω : Sample} (h : ∀ i, Injective (Slots.time (ω i)))

include h in
theorem available_iff (p : Point) (t : Tick) :
    available (rearrange d b ω) p t ↔ available ω (pt d b p) (ring d b t) := by
  refine and_congr (adjacent_iff d b p.1 t.1) (and_congr Iff.rfl ?_)
  rcases p with ⟨x,i,_|u⟩
  · change later _ none _ ↔ later _ none _
    simp [later]
  change later (changeLayer d b (ω i)) (some u) t ↔
    later (ω i) (some (ring d b u)) (ring d b t)
  simp only [later,Option.some.injEq,forall_eq',order d b (h i)]

include h in
theorem first_iff (p : Point) (t : Tick) :
    first (rearrange d b ω) p t ↔ first ω (pt d b p) (ring d b t) := by
  refine and_congr (available_iff d b h p t) ?_
  apply (ring d b).forall_congr
  intro u
  rw [available_iff d b h]
  exact imp_congr_right fun _ => order d b (h p.2.1) t u

theorem jump_eq (p : Point) (t : Tick) :
    pt d b (jump p t) = jump (pt d b p) (ring d b t) :=
  Prod.ext (swap d b p.1 t.1) rfl

include h in
theorem hop_iff (s : ℝ) (p q : Point) :
    Hop s (rearrange d b ω) p q ↔ Hop s ω (pt d b p) (pt d b q) := by
  refine and_congr Iff.rfl (or_congr (and_congr (not_congr ?_) ?_) ?_)
  · exact (ring d b).exists_congr (available_iff d b h p)
  · exact (pt d b).injective.eq_iff.symm
  apply (ring d b).exists_congr
  intro t
  rw [first_iff d b h,← jump_eq,(pt d b).injective.eq_iff]

theorem pt_charge (p : Point) : charge (pt d b p) = charge p := by
  rcases p with ⟨x,i,_|t⟩ <;> simp [charge,timeZero,pt]

include h in
theorem track_iff {U V : Set Site} (s : ℝ) (e : ∀ x, x ∈ U ↔ site d b x ∈ V)
    (p q : Point) (n : ℕ) : Track s (rearrange d b ω) U p q n ↔
      Track s ω V (pt d b p) (pt d b q) n := by
  rw [← meter_iff,← meter_iff]
  refine equiv_path ((pt d b).prodCongr (Equiv.refl ℕ)) (R := meter s (rearrange d b ω) U)
    (T := meter s ω V) (fun a z => ?_) (p,0) (q,n)
  change meter s (rearrange d b ω) U a z ↔
    meter s ω V (pt d b a.1,a.2) (pt d b z.1,z.2)
  simp only [meter,hop_iff d b h,pt_charge]
  exact and_congr Iff.rfl (and_congr (e _) Iff.rfl)


abbrev east : Dir := (true,false)

theorem east_coord (x : Site) : coord d (site d b x) = coord east x := by
  exact wall_coord d _ _

theorem east_landing (x : Site) (k : Index) :
    pt d b (landing x east k) = landing (site d b x) d k :=
  Prod.ext (tip_eq d b (x,false)) rfl

theorem east_active (s : ℝ) (x : Site) (k : Index) :
    Active s (rearrange d b ω) x east k ↔ Active s ω (site d b x) d k := Iff.rfl

include h in
theorem east_through (s : ℝ) (x : Site) (n : ℕ) (k : Index) :
    Through s (rearrange d b ω) x east n k ↔ Through s ω (site d b x) d n k := by
  refine and_congr (east_active d b s x k) ((pt d b).exists_congr fun y => ?_)
  rw [east_coord,← east_landing]
  have eq (p : Point) : coord d (pt d b p).1 = coord east p.1 := east_coord d b _
  rw [eq]
  refine and_congr ?_ Iff.rfl
  exact equiv_path (pt d b) (fun p q => and_congr (hop_iff d b h s p q)
    (by rw [eq])) _ _

include h in
theorem east_quick (s : ℝ) (x : Site) (n l : ℕ) (k : Index) :
    Quick s (rearrange d b ω) x east n l k ↔ Quick s ω (site d b x) d n l k := by
  refine and_congr (east_active d b s x k) ((pt d b).exists_congr fun y =>
    exists_congr fun i => ?_)
  rw [east_coord,← east_landing]
  have eq : coord d (pt d b y).1 = coord east y.1 := east_coord d b _
  rw [eq]
  exact and_congr (track_iff d b h s (fun z => by simp [above,east_coord]) _ _ _) Iff.rfl


theorem site_zero : site d b 0 = 0 := by
  rcases d with ⟨_|_,_|_⟩ <;> simp [site,wall]

theorem mean (s : ℝ) (n : ℕ) : intensity s east n = intensity s d n := by
  have m := mp d true s
  unfold intensity
  conv_lhs => rw [← m.map_eq,integral_map m.measurable.aemeasurable
    (measurable_count ..).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [Reversal.no_ties s] with ω hω
  have e : passes s (rearrange d true ω) 0 east n = passes s ω 0 d n := by
    ext k
    rw [mem_passes,mem_passes,east_through d true hω,site_zero]
  simp only [count,e]

theorem quick_mean (s : ℝ) (n l : ℕ) : quickMean s east n l = quickMean s d n l := by
  have m := mp d true s
  unfold quickMean
  conv_lhs => rw [← m.map_eq,integral_map m.measurable.aemeasurable
    (measurable_tally ..).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [Reversal.no_ties s] with ω hω
  have e : fast s (rearrange d true ω) 0 east n l = fast s ω 0 d n l := by
    ext k
    rw [mem_fast,mem_fast,east_quick d true hω,site_zero]
  simp only [tally,e]

theorem flux_eq (s : ℝ) (n : ℕ) : flux s n = intensity s d n := by
  rw [← mean d]
  unfold flux
  simp_rw [fun i => (mean i s n).symm]
  norm_num [Dir,Fintype.card_prod]

theorem fastFlux_eq (s : ℝ) (n l : ℕ) : fastFlux s n l = quickMean s d n l := by
  rw [← quick_mean d]
  unfold fastFlux
  simp_rw [fun i => (quick_mean i s n l).symm]
  norm_num [Dir,Fintype.card_prod]


end Frame
end Trace
end Toth
