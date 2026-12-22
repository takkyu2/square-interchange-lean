module

public import Toth.Partition
import Mathlib.Tactic.Linarith

/-! Exact expectations of the local convexity deficits for closed cycles and marked arcs. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit


open Cycles

variable {s t : ℝ} {b i m : ℕ} {v : Site} {ω : Sample} {w : World}
  {I J : Finset Site}

theorem slide_injective (v : Site) : Injective (slide v) := by
  have h (F) : slide (-v) (slide v F) = F := by
    rw [slide,slide,Finset.image_image]
    simp [comp_def]
  exact (show LeftInverse _ _ from h).injective

theorem loop_slide (h : ∀ i, Regular (shift v ω i)) (x : Site) :
    slide v (loop (plane s (shift v ω)) x) = loop (plane s ω) (x+v) := by
  simp only [loop,slide,Finset.image_image,comp_def,translated_iterate h,period_shift h]

theorem loops_slide (h : ∀ i, Regular (shift v ω i)) (I : Finset Site) (b : ℕ) :
    (loops (plane s (shift v ω)) I b univ).image (slide v) =
      loops (plane s ω) (slide v I) b univ := by
  ext C
  rw [Finset.mem_image,mem_loops]
  constructor
  · rintro ⟨C,hC,rfl⟩
    obtain ⟨⟨x,hx,rfl⟩,he,hb,_⟩ := mem_loops.mp hC
    exact ⟨⟨x+v,mem_image_of_mem _ hx,(loop_slide h _).symm⟩,
      card_pos.mp (by rw [slide_card]; exact card_pos.mpr he),
      by rwa [slide_card],mem_univ _⟩
  rintro ⟨⟨x,hx,rfl⟩,he,hb,_⟩
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  rw [← loop_slide h] at he hb
  exact ⟨_,mem_loops.mpr ⟨⟨y,hy,rfl⟩,
    card_pos.mp (by rw [← slide_card v]; exact card_pos.mpr he),
    by rwa [slide_card] at hb,mem_univ _⟩,loop_slide h _⟩

theorem count_slide (v : Site) (I C : Finset Site) :
    Cycles.count (slide v I) (slide v C) = Cycles.count I C := by
  have eq : slide v C ∩ slide v I = slide v (C ∩ I) := by
    ext y
    simp only [slide,Finset.mem_inter,Finset.mem_image]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,⟨z,hz,e⟩⟩
      exact ⟨x,⟨hx,add_right_cancel e ▸ hz⟩,rfl⟩
    rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,⟨x,hx',rfl⟩⟩
  rw [Cycles.count,Cycles.count,eq,slide_card]

theorem closed_slide (hs : 0 < s) (v : Site) (I : Finset Site) (b : ℕ) :
    closed s (slide v I) b = closed s I b := by
  unfold closed
  have mp := measure_shift s v
  have e : (∫ ω, mass3 s I b (shift v ω) ∂law s) = ∫ ω, mass3 s I b ω ∂law s := by
    rw [← integral_map mp.measurable.aemeasurable
      (by rw [mp.map_eq]; exact (mass3_int ..).1),mp.map_eq]
  rw [← e]
  apply integral_congr_ae
  filter_upwards [mp.quasiMeasurePreserving.ae (ae_regular s hs)] with ω h
  rw [mass3,mass3,← loops_slide h,cubes,cubes,Finset.sum_image (slide_injective v).injOn]
  simp only [count_slide]

def norm3 (s : ℝ) (I : Finset Site) (b : ℕ) (ω : Sample) :=
  mass3 s I b ω / (I.card:ℝ)^3

theorem norm3_int (s : ℝ) (I : Finset Site) (b : ℕ) : Integrable (norm3 s I b) (law s) :=
  (mass3_int ..).div_const _

theorem norm3_mean (hs : 0 < s) (m b : ℕ) (v : Site) :
    (∫ ω, norm3 s (box m v) b ω ∂law s) = S s m b := by
  simp only [norm3,integral_div,box,slide_card,cell_vol,S,closed]
  rw [show (∫ ω, mass3 s (slide (stride m v) (cell m)) b ω ∂law s) = _ from
    closed_slide hs _ _ _]
  rfl

def weightC (I C : Finset Site) :=
  I.expect fun x => if x ∈ C then (1:ℝ) else 0

theorem weight_eq (I C : Finset Site) : weightC I C = Cycles.count I C / I.card := by
  rw [weightC,Finset.expect_eq_sum_div_card,Finset.sum_boole,Cycles.count,
    show I.filter (fun x => x ∈ C) = C ∩ I by ext; simp [and_comm]]

theorem weight_nn' (I C : Finset Site) : 0 ≤ weightC I C := by
  rw [weight_eq]
  exact div_nonneg (count_nn ..) (Nat.cast_nonneg _)

theorem norm3_split (s : ℝ) (h : J ⊆ I) (b : ℕ) (ω : Sample) :
    norm3 s J b ω = ∑ C ∈ loops (plane s ω) I b univ, weightC J C ^ 3 := by
  have sub : loops (plane s ω) J b univ ⊆ loops (plane s ω) I b univ := by
    intro C hc
    obtain ⟨⟨x,hx,rfl⟩,a⟩ := mem_loops.mp hc
    exact mem_loops.mpr ⟨⟨x,h hx,rfl⟩,a⟩
  rw [← Finset.sum_subset sub,norm3,mass3,cubes,Finset.sum_div]
  · simp only [weight_eq,div_pow]
  intro C hC he
  have e : C ∩ J = ∅ := by
    by_contra! hn
    obtain ⟨x,hx⟩ := hn
    obtain ⟨hx,hj⟩ := Finset.mem_inter.mp hx
    exact he (mem_loops.mpr ⟨⟨x,hj,(about hC hx).1⟩,(mem_loops.mp hC).2⟩)
  simp [weight_eq,Cycles.count,e]


def gainS (s : ℝ) (m i b : ℕ) (ω : Sample) :=
  avg (cell i) (fun u => norm3 s (box m u) b) ω - norm3 s (cell (m+i)) b ω

theorem gainS_eq (s : ℝ) (m i b : ℕ) (ω : Sample) :
    gainS s m i b ω = ∑ C ∈ loops (plane s ω) (cell (m+i)) b univ,
      defect i (fun u => weightC (box m u) C) := by
  rw [gainS,avg,norm3_split s (Subset.refl (cell (m+i))) b]
  have h := Finset.expect_congr (s := cell i) rfl fun u hu =>
    norm3_split s (inside (m := m) hu) b ω
  rw [h,Finset.expect_sum_comm,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  have e : weightC (cell (m+i)) C = (cell i).expect fun u => weightC (box m u) C :=
    matrix m i _
  rw [defect,e]

theorem gainS_nn (s : ℝ) (m i b : ℕ) (ω : Sample) : 0 ≤ gainS s m i b ω := by
  rw [gainS_eq]
  exact Finset.sum_nonneg fun _ _ => defect_nn fun _ _ => weight_nn' ..

theorem gainS_int (s : ℝ) (m i b : ℕ) : Integrable (gainS s m i b) (law s) :=
  (avg_integrable (F := cell i) (u := fun u => norm3 s (box m u) b)
    (fun _ _ => norm3_int ..)).sub (norm3_int ..)

theorem gainS_mean (hs : 0 < s) (m i b : ℕ) :
    (∫ ω, gainS s m i b ω ∂law s) = S s m b-S s (m+i) b := by
  have h (u) (_ : u ∈ cell i) := norm3_int s (box m u) b
  have e : (∫ ω, norm3 s (cell (m+i)) b ω ∂law s) = S s (m+i) b := by
    simp [norm3,integral_div,S,closed,cell_vol]
  unfold gainS
  rw [integral_sub (avg_integrable h) (norm3_int ..),e,avg_integral h]
  simp only [norm3_mean hs,expect_const (cell_ne i)]

theorem S_anti (hs : 0 < s) (h : m ≤ i) (b : ℕ) : S s i b ≤ S s m b := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← sub_nonneg,← gainS_mean hs]
  exact integral_nonneg fun _ => gainS_nn ..


theorem unbalancedS {C : Finset Site} (hc : C ∈ loops (plane s ω) (cell (m+i)) b univ)
    (h : ¬ balanced i (fun u => weightC (box m u) C)) :
    weightC (cell (m+i)) C ^ 3 ≤ 2*vol i * gainS s m i b ω := by
  have e : weightC (cell (m+i)) C = (cell i).expect fun u => weightC (box m u) C :=
    matrix m i _
  rw [e,gainS_eq]
  refine (defect_pay (fun _ _ => weight_nn' ..) h).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (vol_pos _).le))
  exact Finset.single_le_sum (f := fun C => defect i (fun u => weightC (box m u) C))
    (fun _ _ => defect_nn (fun _ _ => weight_nn' ..)) hc

end Bands
end Marks
end Toth
