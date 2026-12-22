module

public import Toth.Batch
public import Toth.Seal

/-! Inverse witnesses for rejected ordinary switches. Only the outputs of the two altered routes are counted. -/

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

namespace Seal

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D A : Finset Site} {C : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d : ℕ} {K : ℝ≥0∞}


open Planar

variable {P Q F G : Route} {m n r b N l h : ℕ} {u : Point}
  {v : Finset Point → Point → Bool} {U : Set Sample} {J : Finset Edge}

open Ear Grid

def seen (D : Finset Site) (c : Site → I) (b : ℕ) (u : Point)
    (E : Finset Point) (g : Point → Point ⊕ Point) :=
  u ∈ E ∧ ¬timeZero u ∧ outer D u ∧ ∃ Q : Route, Follows g Q ∧ inlet Q = .inl u ∧
    Near (unit c) (region D c) b Q.letters

def back (D : Finset Site) (u : Point) (E : Finset Point) (g : Point → Point ⊕ Point) :=
  u ∈ E ∧ ¬timeZero u ∧ outer D u ∧ Returns g (.inl u) origin

theorem sees_original (i : Room.port s ω D C u)
    (w : Cue.Silent s A ω ξ) (j : ¬Target.affected A c u) :
    u ∈ keys (data s D C c ξ) :=
  source_mem.mpr (((Target.remains w D C c).2 u j).mpr (i.feed_in _))

theorem seen_of_exposed (j : Room.port s ω D C u) (t : ¬timeZero u)
    (k : A ⊆ square b) (f : A ⊆ D)
    {E : Finset Point} {g : Point → Point ⊕ Point} {keep : Point → Bool}
    (i : u ∈ E)
    (s₁ : ∃ x e, Expose (unit c) keep (.inl origin) (.inl u) g x e ∧ Target.affected A c x) :
    seen D c b u E g := by
  obtain ⟨x,_,⟨_,Q,_,h,_,w,_,_,l,y,r,_,m,p,_⟩,o⟩ := s₁
  obtain ⟨z,v,e⟩ := Finset.mem_image.mp o
  exact ⟨i,t,external j,Q,h,w,z,⟨unit c y,by simp [m],
    Finset.mem_filter.mpr ⟨f v,e.trans p.2.2.unit⟩⟩,k v⟩

theorem back_of_ends {g : Point → Point ⊕ Point} (j : Starts s ω D cut c u P)
    (t : ¬timeZero u) (e : P.terminal = origin) {E : Finset Point}
    (i : u ∈ E) (s₁ : Ends g P Q false) :
    back D u E g :=
  ⟨i,t,external j.1,by simpa [j.2.2,e] using s₁.1⟩

theorem seen_meas :
    outcome s D cut c (seen D c b u) =
      {ω | u ∈ detect D cut c b (data s D cut c ω)} := by
  ext ω
  simp only [outcome,Meets,seen,detect,mem_ofPred_eq,Finset.mem_filter]

theorem back_inbound : outcome s D cut c (back D u) ⊆ inbound s D c u := by
  intro ω t
  obtain ⟨a,e,j,P,f,i,w⟩ := t
  rw [read_map] at f
  exact ⟨e,P,⟨outside_port j a,f,i⟩,w⟩

theorem back_bound (s : ℝ) (D : Finset Site) (c : Site → I) :
    (∑' u, law s (outcome s D cut c (back D u))) ≤ 1 := by
  let E := fun u => outcome s D cut c (back D u)
  have v : Pairwise (Function.onFun Disjoint E) := by
    intro i j n
    exact Set.disjoint_left.mpr fun _ h k =>
      n (inbound_unique (back_inbound h) (back_inbound k))
  rw [← measure_iUnion v (fun _ => outcome_meas)]
  exact prob_le_one

variable {a L : ℕ}

theorem seen_bound (w : Depth D c b d a) (ha : 0 < a)
    (t : D ⊆ square (L*a)) (s : ℝ) :
    (∑' u, law s (outcome s D cut c (seen D c b u))) ≤
      ENNReal.ofReal (Grid.factor L * conductance s a) := by
  let g := farCount s D (incident D) a univ
  have v : Concentrated (law s) g := far_concentrated ..
  have j := far_mean s (incident D) (show (D : Set Site) ⊆ (square (L*a) : Set Site) from t) ha
  rw [Many.sum_eq _ (fun _ => outcome_meas)]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal j)
  rw [ofReal_integral_eq_lintegral_ofReal v.finite (ae_of_all _ v.nonneg)]
  apply lintegral_mono
  intro ω
  let F := detect D cut c b (data s D cut c ω)
  refine le_trans (Many.upper (n := F.card) ⟨F,le_rfl,fun u h => ?_⟩) ?_
  · rwa [seen_meas] at h
  simpa [F] using ENNReal.ofReal_le_ofReal (w.bound s ω cut)


variable {want : Finset Point → (Point → Point ⊕ Point) → Prop} {X : Set Sample}

def Repairs (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I) (p q : Point)
    (want : Finset Point → (Point → Point ⊕ Point) → Prop) (K : ℝ≥0∞) (X : Set Sample) :=
  ∃ (Z : ℕ → Set Sample) (w : ℕ → ℝ≥0∞), X ⊆ ⋃ i, Z i ∧ (∑' i, w i) ≤ K ∧
    ∀ i, Z i = ∅ ∨ ∃ (J : Finset Edge) (n d B : ℕ) (k t : ℝ≥0∞)
      (keep : Finset Point → Point → Bool)
      (shapes : Finset Point → Point → Fin B → Finset Site),
      Batch s D C c J p q keep d (n+1) want shapes t k (Z i) ∧
        k * factorOf B (n+1) d t ≤ w i

theorem Repairs.pay (h : Repairs s D C c p q want K X) :
    law s X ≤ K * law s (outcome s D C c want) := by
  obtain ⟨Z,w,a,g,k⟩ := h
  refine ((measure_mono a).trans (measure_iUnion_le ..)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right g bot_le))
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun i => ?_
  rcases k i with e|⟨_,_,_,B,_,_,_,_,q,z⟩
  · rw [e,measure_empty];exact bot_le
  have r := q.bound
  rw [Fintype.card_fin] at r
  exact r.trans (mul_le_mul_of_nonneg_right z bot_le)

theorem first_bad (w : Depth D c b d a) (ha : 0 < a) (t : D ⊆ square (L*a))
    (j : ∀ u, Repairs s D cut c origin u (seen D c b u) K (firstFail s D c U v r m b n N u)) :
    (∑' u, law s (firstFail s D c U v r m b n N u)) ≤
      K * ENNReal.ofReal (Grid.factor L * conductance s a) := by
  refine le_trans (tsum_le_tsum fun u => (j u).pay) ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (seen_bound w ha t s) bot_le

theorem next_bad
    (j : ∀ u, Repairs s D cut c u origin (back D u) K (nextFail s D c U v r b N u)) :
    (∑' u, law s (nextFail s D c U v r b N u)) ≤ K := by
  refine le_trans (tsum_le_tsum fun u => (j u).pay) ?_
  rw [ENNReal.tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (back_bound ..) bot_le).trans (mul_one _).le


end Seal
end Account
end Room
end Trace
end Toth
