module

public import Toth.Protected
public import Toth.Tariff

/-! Three conditional comparisons under a common redraw of independent edge clocks. -/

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

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D A : Finset Site} {C : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d : ℕ} {K : ℝ≥0∞}

open Selection Quota Marks Marks.Bands Marks.Bands.Cover

variable {X Y : Site} {keep : Point → Bool} {J : Finset Edge}
  {back : Log → Finset Point} {n N : ℕ} {B δ : ℝ} {G : ℕ → Set Sample} {U : Set Sample}

theorem Supply.compatible (h : Supply s D c keep X Y back n N R) (k : 1 ≤ K)
    (v : Prepared s D {X,Y} c J keep G K) (f : Available s J ω)
    (z : portionOf s D {X,Y} c J ω (G 0) R ≠ 0) :
    (options s D c keep X Y back n N).Ready R := by
  let V := options s D c keep X Y back n N
  rcases h with ⟨g,m⟩|⟨F,b,t⟩
  · obtain ⟨T,r,_⟩ := v.realize f k z m
    let A := (Finset.univ : Finset (Fin n)).image (@Sum.inl (Fin n) Point)
    have e : A ⊆ V.choices R := by
      intro a ha
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨by simp [V,options],T,r,by simp [V,options]⟩
    simpa [Menu.Ready,A,Finset.card_image_of_injective _ Sum.inl_injective,V] using
      Finset.card_le_card e
  have e : F.image (@Sum.inr (Fin n) Point) ⊆ V.choices R := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨g,m,l⟩ := t u hu
    obtain ⟨T,r,b,_⟩ := v.realize f k z m
    obtain ⟨k,j⟩ := l T r b
    have hu' : u ∈ keys R := m.2.2.1
    exact Finset.mem_filter.mpr ⟨by simp [V,options,hu'],T,r,by simp [V,options,screen,j,k]⟩
  exact b.trans (by simpa [Finset.card_image_of_injective _ Sum.inr_injective,V] using
    Finset.card_le_card e)

theorem service_protects (hn : 0 < n) (k : 1 ≤ K)
    (v : Prepared s D {X,Y} c J keep G K) (f : Available s J ω)
    (a : U ⊆ G 0) (l : X ∈ D ∧ Y ∈ D)
    (supply : ∀ ζ ∈ U, Both s ζ D X Y →
      Supply s D c keep X Y back n N (data s D {X,Y} c ζ)) :
    let V := service s D c keep X Y back n N
    portionOf s D {X,Y} c J ω U R ≤ ∑' T, V.tab (phase s D {X,Y} c J ω) (K^3) R T := by
  intro V
  by_cases z : portionOf s D {X,Y} c J ω U R = 0
  · rw [z];exact bot_le
  have r : portionOf s D {X,Y} c J ω U R ≤ portionOf s D {X,Y} c J ω (G 0) R :=
    section_mono a ..
  have u := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr z) r)
  apply Menu.pause_protects hn (one_le_pow₀ k) (section_le ..)
  intro h
  obtain ⟨ζ,t,z'⟩ := section_exists z
  subst R
  have i := supply ζ t ((ready l.1 l.2).mp h)
  refine ⟨i.compatible k v f u,?_⟩
  intro a _ T e _
  obtain ⟨_,w,_,b⟩ := v.realize f k u
    (show Connect s D {X,Y} c keep X Y _ (proposed a) T from e).way
  exact r.trans ((w.unique e) ▸ b)
end Account
end Room
end Trace
end Toth
