module

public import Toth.TransferArm

/-! Two asymmetric charges. Only the second one costs a factor of the conductance. -/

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

namespace Tube

open Planar Grid

namespace Course

namespace Bars

namespace Post

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {D' : Finset Site} {A' B' : Set Site} {f : Site → Site} {i j k h : ℕ}

variable {a b r u : Bar} {Z : List Bar} {ξ η α β x y : Site} {pos : Bool}

open Filter Toth.Dyadic
variable {u₀ v₀ : ℕ}



variable {X Y z z' : Site} {u v : Point} {F G R₀ : Route}
  {V V' : Finset Point → I → Bool} {S : Set Sample} {J : Finset Edge} {K : ℝ≥0∞}
  {B M δ Z α ε : ℝ}

open Ear Seal


open Real

structure Policy (s : ℝ) (n : ℕ) (X Y : Site) (k : ℕ) (M ε : ℝ) where
  c : Site → ℕ
  V₁ : Finset Point → ℕ → Bool
  V₂ : Finset Point → ℕ → Bool
  J₁ : Finset Edge
  J₂ : Finset Edge
  U₁ : Set Sample
  U₂ : Set Sample
  fine : Fine n c
  net : Network (region (arena n) c)
  cap : ∀ p, (zone (arena n) c p).card ≤ k
  one : OpenPrice s (arena n) {X,Y} c J₁ (maskOf c V₁) U₁ (ENNReal.ofReal M)
  two : OpenPrice s (arena n) {X,Y} c J₂ (maskOf c V₂) U₂ (ENNReal.ofReal M)
  near₁ : Local (arena n) c V₁ (around (floor n) (500*n))
  near₂ : Local (arena n) c V₂ (around (ceiling n) (500*n))
  prob₁ : (law s).real U₁ᶜ ≤ ε
  prob₂ : (law s).real U₂ᶜ ≤ ε
  fix₁ : ∀ u, Repairs s (arena n) {X,Y} c (base X) u (spotted (arena n) c (nearSet n) u)
    (ENNReal.ofReal ε) (jam s n c V₁ X Y U₁ u)
  fix₂ : ∀ u, Repairs s (arena n) {X,Y} c u (base X) (Divider.aims (arena n) (base Y) u)
    (ENNReal.ofReal ε) (halt s n c V₂ X Y U₂ u)

theorem scores_loss (f : Fine n c) (g : 0 < n) (t : Grid.factor 16384 ≤ M)
    (z : M ≤ conductance s n) (b : 1 ≤ M) (X Y : Site) :
    (law s).real (scores s n c X Y (right M (conductance s n)))ᶜ ≤
      exp (-(right M (conductance s n):ℝ)/64) := by
  let F := farCount s (arena n) (incident (arena n)) n univ
  let N := right M (conductance s n)
  have w : Concentrated (law s) F := far_concentrated ..
  have l : 4 * (∫ ω, F ω ∂law s) ≤ N := calc
    _ ≤ 4 * (Grid.factor 16384 * conductance s n) :=
      mul_le_mul_of_nonneg_left (far_mean s (incident (arena n))
        (show (arena n : Set Site) ⊆ (square (16384*n) : Set Site) from area_bound _) g)
        (by norm_num)
    _ ≤ 4*M*conductance s n := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t
        (zero_le_one.trans (b.trans z))) (by norm_num)
    _ ≤ N := (right_bounds b z).1
  refine (measureReal_mono ?_).trans (w.upper l)
  intro ω h
  exact (Nat.cast_le.mpr (le_of_not_ge h)).trans (Inset.bound (f.inset g) s ω {X,Y})

theorem fee_real {N h : ℕ} {A B : Set Sample} {u : ℝ≥0∞} {x d : ℝ}
    (e : 0 ≤ x) (b : u ≤ h * ENNReal.ofReal x) (v : 0 < h)
    (m : 0 ≤ M) (l : M * (N+1:ℕ) ≤ d * h) (a :
    h * law s A ≤ u + ENNReal.ofReal M * ((N+1:ℕ) * law s B)) :
    (law s).real A ≤ x + d * (law s).real B := by
  simpa [Measure.real] using (real_charges (p := law s A) (q := 0) (u := law s B)
    e (by simp) (measure_ne_top (law s) B) b v m l (by simpa using a))

theorem discount (s : ℝ) (A B : Set Sample) :
    (law s).real A ≤ (law s).real (A ∩ B) + (law s).real Bᶜ :=
  (measureReal_mono (show A ⊆ (A ∩ B) ∪ Bᶜ from fun ω w =>
    or_iff_not_imp_right.mpr (fun t => ⟨w,not_not.mp t⟩))).trans (measureReal_union_le ..)

theorem Policy.compare (w : Policy s n X Y k M ε) (g : 0 < n) (a : Windows n X Y)
    (m : 1 ≤ M) (e : 0 ≤ ε) (f : Grid.factor 16384 ≤ M)
    (z : M ≤ conductance s n) (t : exp (-(right M (conductance s n):ℝ)/64) ≤ ε) (j : ℕ) :
    (law s).real (board s n w.c X Y j ∩ helps s n w.c X Y j (left M (conductance s n))) ≤
      error M ε + cost M^2 * conductance s n * (law s).real (reachedAt s n w.c X Y j) := by
  let Z := conductance s n
  let h := left M Z
  let N := right M Z
  let L := scores s n w.c X Y N
  let A := board s n w.c X Y j
  let G := helps s n w.c X Y j h
  let B := relay s n w.c X Y j
  let R := reachedAt s n w.c X Y j
  obtain ⟨l,h₁,_⟩ := left_bounds m z
  obtain ⟨_,n₂,n₃⟩ := right_bounds m z
  have p := zero_le_one.trans m
  have q := (scores_loss w.fine g f z m X Y).trans t
  have b₁ : (∑' u, law s (jam s n w.c w.V₁ X Y w.U₁ u)) ≤
      h * ENNReal.ofReal (M^2*ε) := by
    refine (failed_total (fun _ => base X) id w.fix₁ (spotted_bound (w.fine.inset g)
      g (area_bound _) s {X,Y})).trans ?_
    rw [← ENNReal.ofReal_mul e,← ENNReal.ofReal_natCast h,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ε * (M * (M*h)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul f h₁ (p.trans z) p) e
      _ = _ := by ring
  have b₂ : (∑' u, law s (halt s n w.c w.V₂ X Y w.U₂ u)) ≤
      (1:ℕ) * ENNReal.ofReal ε := by
    simpa using failed_total id (fun _ => base X) w.fix₂
      (Divider.aim_bound s (arena n) {X,Y} w.c (base Y))
  have r₁ := fee_real (by positivity) b₁ l p n₃ (advance w.one a g w.net w.near₁ N j h)
  have r₂ := fee_real (N := N) (A := B ∩ w.U₂ ∩ L) (B := R) (d := cost M * Z)
    e b₂ (by decide) p (by simpa using n₂) (by simpa using finish w.two a g w.net w.near₂ N j)
  have t₁ : (law s).real (A ∩ G) ≤ (law s).real (A ∩ w.U₁ ∩ L ∩ G) + 2*ε := by
    have sub : A ∩ G ∩ w.U₁ ∩ L ⊆ A ∩ w.U₁ ∩ L ∩ G :=
      fun _ y => ⟨⟨⟨y.1.1.1,y.1.2⟩,y.2⟩,y.1.1.2⟩
    have o := measureReal_mono (μ := law s) sub
    linarith only [o,discount s (A ∩ G) w.U₁, discount s (A ∩ G ∩ w.U₁) L,q,w.prob₁]
  have t₂ : (law s).real B ≤ 3*ε + cost M * Z * (law s).real R := by
    linarith only [discount s B w.U₂,discount s (B ∩ w.U₂) L,q,w.prob₂,r₂]
  unfold error
  linarith only [t₁,r₁,mul_le_mul_of_nonneg_left t₂ (cost_pos m).le]

end Post
end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
