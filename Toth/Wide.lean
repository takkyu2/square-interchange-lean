module

public import Toth.Passages

/-! Finite source windows in an arbitrary region. A successful path always has a finite certificate. -/

@[expose] public section
noncomputable section

open Classical Function Set MeasureTheory ProbabilityTheory Filter

namespace Toth
namespace Trace

namespace Dial


open Relation Slots Topology

def clip (U : Set Site) (n : ℕ) := (square n).filter fun x => x ∈ U

theorem clip_sub (U : Set Site) (n : ℕ) : (clip U n : Set Site) ⊆ U :=
  fun _ h => (Finset.mem_filter.mp h).2

theorem clip_mem (U : Set Site) (x : Site) :
    ∀ᶠ n in atTop, x ∈ clip U n ↔ x ∈ U := by
  filter_upwards [eventually_ge_atTop (span 0 x)] with n hn
  simp only [clip,Finset.mem_filter,within_square hn,true_and]

theorem clip_gate (U : Set Site) (g : Pin) :
    ∀ᶠ n in atTop, (door (clip U n) g.2.1 ↔ door U g.2.1) ∧
      entry (clip U n) g = entry U g := by
  filter_upwards [clip_mem U g.2.1.1,clip_mem U (tip g.2.1)] with n h k
  have a : src (clip U n) g.2.1 = src U g.2.1 := by
    simp [src,h]
  have b : dst (clip U n) g.2.1 = dst U g.2.1 := by
    simp [dst,h]
  simp only [entry,door,a,b]
  unfold src dst
  by_cases e : g.2.1.1 ∈ U <;> simp [e,h,k]

variable {a : Calendar} {s : ℝ} {U C V : Set Site} {F : Finset Edge}
    {g : Pin} {z : Point × Logbook} {P : Edge → Logbook → Prop}

theorem history.mono (h : history a s U C g z) (sub : U ⊆ V) (e : entry U g = entry V g) :
    history a s V C g z := by
  induction h with
  | refl => rw [e]; exact .refl
  | tail _ k ih => exact .tail ih ⟨⟨sub k.1.1,k.1.2⟩,k.2⟩

theorem history.clip (h : history a s U C g z) :
    ∀ᶠ n in atTop, history a s (clip U n) C g z := by
  induction h with
  | refl =>
    filter_upwards [clip_gate U g] with n hn
    rw [← hn.2]; exact .refl
  | @tail x y _ k ih =>
    filter_upwards [ih,clip_mem U x.1.1] with n hn em
    exact .tail hn ⟨⟨em.mpr k.1.1,k.1.2⟩,k.2⟩

theorem clip_accepts (a : Calendar) (s : ℝ) (U C : Set Site) (g : Pin)
    (P : Edge → Logbook → Prop) :
    ∀ᶠ n in atTop, accepts a s (clip U n) C g P ↔ accepts a s U C g P := by
  by_cases k : accepts a s U C g P
  · obtain ⟨d,l,z,h,t⟩ := k
    filter_upwards [clip_gate U g,h.clip] with n hn hz
    exact iff_of_true ⟨hn.1.mpr d,l,z,hz,t⟩ ⟨d,l,z,h,t⟩
  filter_upwards [clip_gate U g] with n hn
  refine iff_of_false (fun ⟨d,l,z,h,t⟩ => k ⟨hn.1.mp d,l,z,?_,t⟩) k
  exact h.mono (clip_sub ..) hn.2

theorem changing_box (s : ℝ) (F : Finset Edge) (U C : Set Site)
    (P : Edge → Logbook → Prop) (ω : Sample) :
    ∀ᶠ n in atTop, number s F (clip U n) C P ω = number s F U C P ω := by
  filter_upwards [(eventually_all_finset (pins s F ω)).mpr
    (fun g _ => clip_accepts (real ω) s U C g P)] with n hn
  unfold number accepted
  rw [Finset.filter_congr hn]

theorem all_sources (s : ℝ) (F : Finset Edge) (U : Finset Site) (C : Set Site)
    (P : Edge → Logbook → Prop) : Concentrated (law s) (number s F U C P) := by
  have eq : number s F U C P = number s (F ∪ frame U) U C
      (fun e w => e ∈ F ∧ P e w) := by
    funext ω
    unfold number accepted
    congr 2
    ext g
    rw [Finset.mem_filter,Finset.mem_filter,mem_pins,mem_pins,Finset.mem_union]
    unfold accepts
    constructor
    · rintro ⟨⟨i,h,z⟩,d,l,v,a,b⟩
      exact ⟨⟨i,.inl h,z⟩,d,l,v,a,h,b⟩
    rintro ⟨⟨i,_,z⟩,d,l,v,a,h,b⟩
    exact ⟨⟨i,h,z⟩,d,l,v,a,b⟩
  rw [eq]
  exact concentrated_number s (fun x hx e he =>
    Finset.mem_union.mpr (.inr (frame_covers U x hx e he))) C _

theorem number_le_total (s : ℝ) (F : Finset Edge) (U C : Set Site)
    (P : Edge → Logbook → Prop) (ω : Sample) : number s F U C P ω ≤ total s F ω :=
  (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans (pin_card_le s F ω)

theorem bounded_sources (s : ℝ) (F : Finset Edge) (U C : Set Site)
    (P : Edge → Logbook → Prop) : Concentrated (law s) (number s F U C P) := by
  refine Concentrated.limit (W := fun n => number s F (clip U n) C P)
    (measurable_number ..) (fun _ => Nat.cast_nonneg _) (number_le_total s F U C P)
    (total_exp s F) (fun n => number_le_total s F (clip U n) C P)
    (fun n => all_sources s F _ C P) (ae_of_all _ fun ω => ?_)
  exact tendsto_const_nhds.congr' ((changing_box s F U C P ω).mono fun _ e => e.symm)

end Dial
end Trace
end Toth
