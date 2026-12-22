module

public import Toth.Stretch
public import Toth.DeskCost

/-! Select from a finite mesh of stretches, avoiding new close pairs on every touched boundary. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Change

open Function Real


variable {N : ℕ} {a b u v : ℝ}

def notch (i : Fin N) : Knob :=
  ⟨1+(i.val:ℝ)/N,by
    have k : (i.val:ℝ) < N := by exact_mod_cast i.isLt
    have n : 0 < (N:ℝ) := by exact_mod_cast i.pos
    exact ⟨le_add_of_nonneg_right (by positivity),by linarith [(div_lt_one n).mpr k]⟩⟩

theorem notch_step {i j : Fin N} (h : i ≠ j) : 1 ≤ (N:ℝ) * |(notch i).val - (notch j).val| := by
  have e : 0 < (N:ℝ) := by exact_mod_cast i.pos
  rw [← abs_of_pos e,← abs_mul]
  have t : (N:ℝ) * ((notch i).val - (notch j).val) = i.val-j.val := by
    simp only [notch]
    field_simp
    ring
  rw [t]
  rcases lt_or_gt_of_ne h with k|k
  · have q : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast k
    linarith [neg_le_abs ((i.val:ℝ)-j.val)]
  have q : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast k
  linarith [le_abs_self ((i.val:ℝ)-j.val)]

theorem no_pair {i j : Fin N} (h : i ≠ j) (l : 4*N*b ≤ |a|)
    (w : |a+(notch i).val*u| < b) (x : |a+(notch j).val*u| < b) : False := by
  let t := (notch i).val
  let r := (notch j).val
  have e : 0 < (N:ℝ) := by exact_mod_cast i.pos
  have y : 0 < b := lt_of_le_of_lt (abs_nonneg _) w
  have two (z : Knob) : |z.val| ≤ 2 := by
    rw [abs_of_nonneg (le_trans zero_le_one z.property.1)]
    exact z.property.2
  have q : |(t-r)*a| < 4*b := by
    rw [show (t-r)*a = t*(a+r*u)-r*(a+t*u) by ring]
    apply lt_of_le_of_lt (abs_sub ..)
    rw [abs_mul,abs_mul]
    linarith [mul_le_mul_of_nonneg_right (two (notch i)) (abs_nonneg (a+r*u)),
      mul_le_mul_of_nonneg_right (two (notch j)) (abs_nonneg (a+t*u))]
  rw [abs_mul] at q
  linarith [mul_le_mul_of_nonneg_right (notch_step h) (abs_nonneg a),
    mul_lt_mul_of_pos_left q e]

variable {T : Type*} {F : Finset T} {x d : T → ℝ}

theorem choose_stretch (k : F.card < N)
    (h : ∀ z ∈ F, 4*N*b ≤ |x z|) :
    ∃ i : Fin N, ∀ z ∈ F, b ≤ |x z+(notch i).val*d z| := by
  by_contra! g
  choose y m w using g
  have j : InjOn y (↑(Finset.univ : Finset (Fin N))) := by
    intro i a j a' e
    by_contra t
    exact no_pair t (h (y i) (m i)) (w i) (e.symm ▸ w j)
  have c := Finset.card_le_card_of_injOn y (t := F) (fun i _ => m i) j
  exact (Nat.not_le_of_lt k) (by simpa using c)

open Slots Slots.Cuts
variable {I J : Set U} {q : ℝ} {c : Layer} {E : Finset Edge} {t : Tick}

theorem ticks_eq (E H : Finset Edge) (φ : U → U) (c : Layer) :
    ticks H (changeAt E (clock φ) c) = ticks H c := by
  ext t
  simp only [mem_ticks,changeAt]
  split <;> rfl

def speed (z : Stretch I J q) (E : Finset Edge) (c : Layer) (t : Tick) :=
  if t.1 ∈ E then z.rate (time c t) else 0

theorem affine_time (z : Stretch I J q) (j : Knob)
    (E : Finset Edge) (m : t.2 < (c t.1).1) :
    (time (changeAt E (clock (z.f j)) c) t : ℝ) =
      (time c t : ℝ) + j.val * speed z E c t := by
  by_cases e : t.1 ∈ E
  · simpa [speed,time,changeAt,clock,e,m] using z.affine j (time c t)
  simp [time,changeAt,e,speed]

theorem ends (z : Stretch I J q) (j : Knob)
    (E : Finset Edge) (m : t.2 < (c t.1).1)
    (k : 2*b ≤ (time c t:ℝ) ∧ (time c t:ℝ) + 2*b ≤ 1) (v : 0 ≤ b) :
    b ≤ (time (changeAt E (clock (z.f j)) c) t:ℝ) ∧
    (time (changeAt E (clock (z.f j)) c) t:ℝ) + b ≤ 1 := by
  by_cases e : t.1 ∈ E
  · have eq : time (changeAt E (clock (z.f j)) c) t = z.f j (time c t) := by
      simp [time,changeAt,clock,e,m]
    rw [eq]
    have d := z.gap j 0 (time c t) bot_le
    have a := z.gap j (time c t) 1 le_top
    simp only [show (0:U).val = 0 from rfl,show (1:U).val = 1 from rfl] at d a
    constructor <;> linarith [k.1,k.2,(z.f j 0).property.1,(z.f j 1).property.2]
  have eq : time (changeAt E (clock (z.f j)) c) t = time c t := by simp [time,changeAt,e]
  rw [eq]
  constructor <;> linarith [k.1,k.2]

def questions (W : Finset (Finset Edge)) (c : Layer) :=
  W.biUnion fun H => (ticks H c).offDiag

theorem separate (z : Stretch I J q) (E : Finset Edge)
    {W : Finset (Finset Edge)} (k : (questions W c).card < N)
    (v : 0 ≤ b) (p : 2*b ≤ a) (r : 4*N*b ≤ a)
    (m : ∀ H ∈ W, Gapped H a c) :
    ∃ i : Fin N, ∀ H ∈ W, Gapped H b (changeAt E (clock (z.f (notch i))) c) := by
  let y (e : Tick × Tick) := (time c e.1:ℝ) - time c e.2
  let V (e : Tick × Tick) := speed z E c e.1 - speed z E c e.2
  have h : ∀ e ∈ questions W c, 4*N*b ≤ |y e| := by
    rintro ⟨t,u⟩ d
    obtain ⟨H,g,l⟩ := Finset.mem_biUnion.mp d
    obtain ⟨α,β,n⟩ := Finset.mem_offDiag.mp l
    exact r.trans ((m _ g).2 _ α _ β n)
  obtain ⟨i,s⟩ := choose_stretch (d := V) k h
  refine ⟨i,fun H g => ?_⟩
  rw [Gapped,ticks_eq]
  refine ⟨fun t d => ends z _ E (mem_ticks.mp d).2 ?_ v,?_⟩
  · obtain ⟨u,w⟩ := (m H g).1 _ d
    exact ⟨p.trans u,by linarith⟩
  intro t d u l n
  rw [affine_time z _ _ (mem_ticks.mp d).2,affine_time z _ _ (mem_ticks.mp l).2]
  have a := s (t,u) (Finset.mem_biUnion.mpr ⟨H,g,Finset.mem_offDiag.mpr ⟨d,l,n⟩⟩)
  simp only [y,V] at a
  convert a using 2
  ring


theorem gain_many (z : Stretch I J q) (E : Finset Edge) (s : ℝ)
    (i n : ℕ) (p v : Sample → ℝ≥0∞) (m : Measurable v)
    (h : ∀ᵐ ω ∂law s, p ω ≠ 0 →
      4*q*(ticks E (ω i)).card ≤ 1 ∧ n+1 ≤ (active I E (ω i)).card ∧
      ∃ j : Fin N, p ω ≤ v (move i E (z.f (notch j)) ω)) :
    2^n * (∫⁻ ω, p ω ∂law s) ≤ N * (∫⁻ ω, v ω ∂law s) := by
  let A (j : Fin N) (ω : Sample) :=
    factorAt i E (z.g (notch j)) ω * v (move i E (z.f (notch j)) ω)
  have b (j : Fin N) := (z.law (notch j)).slab s i E
  have c (j) : Measurable (A j) := (b j).factor.mul (m.comp (b j).move)
  have l (j) : (∫⁻ ω, A j ω ∂law s) = ∫⁻ ω, v ω ∂law s := (b j).apply v m
  refine (lintegral_const_mul_le _ _).trans (le_trans
    (b := ∫⁻ ω, ∑ j : Fin N, A j ω ∂law s) (lintegral_mono_ae ?_) ?_)
  · filter_upwards [h] with ω k
    by_cases d : p ω = 0
    · rw [d,mul_zero];exact bot_le
    obtain ⟨e,a,j,w⟩ := k d
    exact le_trans (mul_le_mul' (z.gain (notch j) e a) w) (Finset.single_le_sum
      (f := fun j => A j ω) (fun _ _ => bot_le) (Finset.mem_univ _))
  rw [lintegral_finsetSum _ (fun j _ => c j)]
  simp [l]

end Change
end Toth
