module

public import Toth.Grid
public import Toth.PairBounds

/-! AM1 and AI2 upper estimates for finite windows and arbitrary first-exit tests. -/

@[expose] public section
noncomputable section

open Classical Function Set MeasureTheory ProbabilityTheory Filter

namespace Toth
namespace Trace

namespace Dial


open Grid

variable {s : ℝ} {ω : Sample} {U C : Set Site} {g : Pin} {F : Finset Edge}
    {n h l : ℕ} {z : Point × Logbook} {P : Edge → Logbook → Prop} {B : Set ℕ}

theorem entry_inj (U : Set Site) : Injective (entry U) := by
  intro x y e
  obtain ⟨_,hi,ht⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
  exact Prod.ext hi (Option.some.inj ht)

theorem history.uncut (h : history (real ω) s U C g z) : history (real ω) s U ∅ g z := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih ⟨⟨e.1.1,fun _ => notMem_empty _⟩,e.2⟩

theorem inlet (h : accepts (real ω) s U C g P) : Inlet s ω U (entry U g) :=
  ⟨entry_valid h.2.1 U,h.1.2,fun _ e => blocked (a := real ω) h.1 e⟩

def traveled (U : Set Site) (n : ℕ) (B : Set ℕ) (e : Edge) (L : Logbook) :=
  ∃ y j l, L = (y,j)::l ∧ y ∈ U ∧ cost L ∈ B ∧
    ∃ d, coord d (dst U e) + 2*(n:ℤ) ≤ coord d y

theorem traveled_iff (hd : door U g.2.1) (hl : (real ω).lit g.1 g.2) :
    accepts (real ω) s U ∅ g (traveled U n B) ↔ Far s ω U B n (entry U g) := by
  constructor
  · rintro ⟨_,_,v,k,y,j,l,e,hy,he,d,hd'⟩
    obtain ⟨M,hM⟩ := k.shape
    have hy' : v.1.1 = y := congrArg Prod.fst (List.cons.inj (hM.symm.trans e)).1
    subst y
    exact ⟨_,_,he,k.track hy,d,hd'⟩
  rintro ⟨y,l,hB,k,d,e⟩
  have h0 : (entry U g).1 ∈ U := hd.2
  obtain ⟨L,h,rfl⟩ := track_log k rfl h0
  obtain ⟨M,hM⟩ := h.shape
  exact ⟨hd,hl,(y,L),h,y.1,charge y,M,hM,k.end_mem h0,hB,d,e⟩

theorem traveled_le (s : ℝ) (ω : Sample) (F : Finset Edge)
    (sub : U ⊆ (square (h*n) : Set Site)) (hn : 0 < n) (closed : IsLowerSet B) :
    number s F U ∅ (traveled U n B) ω ≤ Grid.volume s h n B ω := by
  let A := accepted s F U ∅ (traveled U n B) ω
  have e : number s F U ∅ (traveled U n B) ω = ((A.image (entry U)).card:ℝ) := by
    rw [Finset.card_image_of_injective _ (entry_inj U)]
    rfl
  rw [e]
  refine domination sub hn closed ?_ ?_
  · intro p hp
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hp
    exact inlet (Finset.mem_filter.mp hg).2
  intro p hp
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hp
  have a := (Finset.mem_filter.mp hg).2
  exact (traveled_iff a.1 a.2.1).mp a

def farCount (s : ℝ) (U : Set Site) (F : Finset Edge) (n : ℕ) (B : Set ℕ) :=
  number s F U ∅ (traveled U n B)

theorem far_concentrated (s : ℝ) (U : Set Site) (F : Finset Edge) (n : ℕ) (B : Set ℕ) :
    Concentrated (law s) (farCount s U F n B) := bounded_sources ..

theorem far_mean (s : ℝ) (F : Finset Edge) (sub : U ⊆ (square (h*n) : Set Site)) (hn : 0 < n) :
    (∫ ω, farCount s U F n univ ω ∂law s) ≤ factor h * conductance s n := by
  exact (integral_mono (far_concentrated s U F n univ).finite (volume_int s h hn univ)
    (fun ω => traveled_le s ω F sub hn isLowerSet_univ)).trans (Grid.mean s h hn)

theorem far_mean_time (s : ℝ) (F : Finset Edge) (sub : U ⊆ (square (h*n) : Set Site))
    (hn : 0 < n) (l : ℕ) :
    (∫ ω, farCount s U F n (Iic l) ω ∂law s) ≤ factor h * (n * fastFlux s n l) := by
  exact (integral_mono (far_concentrated s U F n (Iic l)).finite (volume_int s h hn _)
    (fun ω => traveled_le s ω F sub hn (IsLowerSet.Iic l))).trans (mean_time s h hn l)

theorem controlled (s : ℝ) (F : Finset Edge) (C : Set Site) (P : Edge → Logbook → Prop)
    (f : ∀ ω g, accepts (real ω) s U C g P → Far s ω U B n (entry U g)) :
    ∀ ω, number s F U C P ω ≤ farCount s U F n B ω := by
  intro ω
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro g hg
  obtain ⟨ha,b⟩ := Finset.mem_filter.mp hg
  exact Finset.mem_filter.mpr ⟨ha,(traveled_iff b.1 b.2.1).mpr (f _ _ b)⟩


theorem reparam {X : Sample → ℝ} {f : Sample → Sample}
    (hx : Concentrated (law s) X) (hf : MeasurePreserving f (law s) (law s)) :
    Concentrated (law s) (X ∘ f) ∧
    (∫ ω, X (f ω) ∂law s) = (∫ ω, X ω ∂law s) := by
  have eq {Y : Sample → ℝ} (h : Measurable Y) :
      (∫ ω, Y (f ω) ∂law s) = (∫ ω, Y ω ∂law s) := by
    rw [← integral_map hf.measurable.aemeasurable h.aestronglyMeasurable,hf.map_eq]
  refine ⟨⟨hx.meas.comp hf.measurable,fun ω => hx.nonneg _,
    hf.integrable_comp_of_integrable hx.finite,
    fun z => hf.integrable_comp_of_integrable (hx.exp_finite z),?_,?_⟩,eq hx.meas⟩
  · simp only [comp_apply]
    rw [eq (hx.meas.pow_const 2),eq hx.meas]
    exact hx.second
  intro z
  simp only [comp_apply]
  rw [eq (Y := fun w => Real.exp (z*X w)) ((measurable_const (a := z)).mul hx.meas).exp,eq hx.meas]
  exact hx.mgf z

theorem far_product (s : ℝ) (F G : Finset Edge)
    (sub : U ⊆ (square (h*n) : Set Site)) (hn : 0 < n) (l : ℕ) :
    let m := factor h * (n * fastFlux s n l)
    (∫ ω, farCount s U F n (Iic l) ω *
      farCount s U G n (Iic l) (Reversal.backward s ω) ∂law s) ≤ m * (m+16) := by
  obtain ⟨hR,e⟩ := reparam (far_concentrated s U G n (Iic l)) (Reversal.measure_backward s)
  exact (far_concentrated s U F n (Iic l)).short_product hR (far_mean_time s F sub hn l)
    (e.trans_le (far_mean_time s G sub hn l))


end Dial
end Trace
end Toth
