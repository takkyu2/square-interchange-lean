module

public import Toth.Reading

/-! A numerical test deciding where the uniform insertion comparison applies. -/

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

namespace Renewal
namespace Layout

open Budgeting Billing

variable {k i j l m r : ℕ} {s : ℝ} {u v w a b : ℤ} {D A B : Finset Site}
  {x y z p q : Site} {C : Set Site} {ω ξ : Sample}

variable {L : Lattice k D} {σ τ : Site → Fin (k+1)}

open Real
variable {e : Edge} {a₀ a₁ : Fin (k+1)}

variable {h : ℕ} {t : ℝ} {F J : Finset Edge}
open Pace

variable {W H Y G Z : Group} {X : Set Sample} {d : ℕ} {a' : ℝ} {I : Type*} {f : Site → I}


open Shell

def loadAt (s : ℝ) (ω : Sample) (A : Finset Site) := ticksOn s (walls A) ω

def light (s : ℝ) (Z : Group) (k : ℕ) (ω : Sample) :=
  Z.filter fun A => loadAt s ω A ≤ k^2

def heavy (s : ℝ) (Z : Group) (m : ℕ) (ω : Sample) :=
  Z.filter fun A => m^60 < loadAt s ω A

structure Test (s : ℝ) (Z : Group) (k m : ℕ) (ω : Sample) : Prop where
  flags : Flags s Z (extreme m) ω
  cap : ∀ A ∈ Z, loadAt s ω A ≤ m^3000
  few : Sparse m Z (light s Z k ω) (heavy s Z m ω)

theorem capped (u : ∀ A ∈ Z, loadAt s ω A ≤ i) : Bound s (barriers Z) i ω := by
  intro j l e w
  obtain ⟨A,a,b⟩ := Finset.mem_biUnion.mp w
  exact (Finset.single_le_sum (s := Finset.range (pieces s) ×ˢ walls A)
    (f := fun m => (ω m.1 m.2).1) (fun _ _ => Nat.zero_le _)
    (show (j,e) ∈ _ from Finset.mem_product.mpr ⟨Finset.mem_range.mpr l,b⟩)).trans (u A a)

def FewCuts (C : Set Site) (W : Group) :=
  ∀ A ∈ W, (A.filter fun x => x ∈ C).card ≤ 2

theorem Test.area (g : Test s Z k m ω) (u : Z ⊆ W) (z : k^2 ≤ m) (a : FewCuts C W)
    (l : ∀ A ∈ W, (3*k+1)^2 ≤ A.card) (t : 0 < k)
    (e : scan s W (extreme m) ω = scan s W (extreme m) ξ) :
    Situated s C Z (light s Z k ω) (heavy s Z m ω) m ξ := by
  have y := scan_eq.mp e
  refine ⟨g.few,fun B i => (y.2 B (u i)).mp (g.flags B i),
    ⟨capped ?_,capped ?_⟩,?_⟩
  · intro A j
    exact (ticks_scan e (u j)).ge.trans (g.cap A j)
  · intro A j
    obtain ⟨b,d⟩ := Finset.mem_sdiff.mp j
    exact (ticks_scan e (u b)).ge.trans (le_of_not_gt fun o => d (Finset.mem_filter.mpr ⟨b,o⟩))
  intro A b
  obtain ⟨b,i⟩ := Finset.mem_filter.mp b
  have r := (ticks_scan e (u b)).ge.trans i
  refine ⟨?_,?_⟩
  · have p : k^2+3 < (3*k+1)^2 := by nlinarith
    have c := ports_le s ξ A C
    change _ ≤ _ + ticksOn s (walls A) ξ at c
    have := a _ (u b)
    have := l _ (u b)
    omega
  have y : Bound s (barriers {A}) m ξ := capped (by
    intro B j
    rw [Finset.mem_singleton.mp j]
    exact r.trans z)
  simpa [barriers] using y

structure Normal (s t : ℝ) (k h m : ℕ) : Prop where
  tilt : 0 ≤ t
  base : Budgeting.Base s m (56*k)
  size : 4*(28*k+1)^2+1 ≤ m
  guard : (m:ℝ) * 4 * ((k:ℝ) + t*h) ≤ threshold m

theorem Normal.sq (a : Normal s t k h m) : k^2 ≤ m :=
  (show k^2 ≤ 4*(28*k+1)^2+1 by nlinarith).trans a.size

theorem lower_all (e : Injective f) (u : A ∈ rooms D (partitionBy L σ f)) :
    (3*k+1)^2 ≤ A.card := by
  obtain ⟨p,a,rfl⟩ := (label_used e).mp u
  exact lower a

def Licensed (s : ℝ) (W : Group) (u : Reading s W) (n : Labelling) (J : Finset Edge)
    (k m : ℕ) (A : Finset Site) :=
  let Z := campus W n A m
  footprint Z ⊆ J ∧
  ∃ ω, scan s W (extreme m) ω = u ∧ Test s Z k m ω ∧ loadAt s ω A ≤ k^2

abbrev Scores (L : Lattice k D) (σ : Site → Fin (k+1)) (f : Site → I) :=
  rooms D (partitionBy L σ f)

def part (L : Lattice k D) (σ : Site → Fin (k+1)) (f : Site → I)
    (s t : ℝ) (h m : ℕ) (u : Reading s (Scores L σ f)) :=
  slice s (Scores L σ f) (extreme m) u (priceWeight L σ s t h)

theorem offered (e : Injective f) (z : Normal s t k h m)
    (a : FewCuts C (Scores L σ f)) (u : Reading s (Scores L σ f))
    {x : Point} (r : x.1 ∈ D) {R : Log}
    (l : Licensed s (Scores L σ f) u (name L σ) J k m (zone D (partitionBy L σ f) x)) :
    Billing.Allowed s D C (partitionBy L σ f) (name L σ) m (56*k) J (part L σ f s t h m u)
      R x := by
  let W := Scores L σ f
  let A := zone D (partitionBy L σ f) x
  let Z := campus W (name L σ) A m
  have y := plot e L σ z.base z.size
  have g : Z ⊆ W := neighbour_le
  have b : A ∈ W := placed _ r
  have o : A ∈ Z := neighbour.mpr ⟨b,by simp [spacing]⟩
  obtain ⟨j,ω,v,i,c⟩ := l
  refine ⟨j,light s Z k ω,heavy s Z m ω,?_⟩
  filter_upwards with ξ p _
  have k₀ := i.area g z.sq a (fun _ w => lower_all e w) L.pos (v.trans (sliced p).symm)
  obtain ⟨q,_,w⟩ := (label_used e).mp b
  exact ⟨k₀,slice_fixed y.sep g (stable_price z.tilt
    (fun _ b => (y.sizes _ (g b)).coreSize) z.guard),
    (k₀.lit A (Finset.mem_filter.mpr ⟨o,c⟩)).1,
    fun _ _ t => slice_insert y.sep b t w.symm z.tilt⟩

theorem rate_of_licensed (e : Injective f) (z : Normal s t k h m)
    (a : FewCuts C (Scores L σ f)) (u : Reading s (Scores L σ f))
    {V : Finset Point → Point → Bool}
    (l : ∀ E x, x.1 ∈ D → V E x = true →
      Licensed s (Scores L σ f) u (name L σ) J k m (zone D (partitionBy L σ f) x)) :
    SwapRate s D C (partitionBy L σ f) J V (part L σ f s t h m u)
      (ENNReal.ofReal (bill m (56*k))) := by
  refine allowed_rate (plot e L σ z.base z.size) z.base
    ((price_finite ..).part (slice_meas ..)) ?_
  intro R x r v j
  exact offered e z a u (j.use r) (l _ _ (j.use r) v)


open Filter

theorem normal_exists (s : ℝ) (hs : 0 < s) :
    ∀ᶠ k : ℕ in atTop, ∀ h ≤ k^2, Normal s (k*log k) k h (k^8) := by
  have v := (tendsto_pow_atTop (show 8 ≠ (0:ℕ) by decide) :
    Tendsto (fun k : ℕ => k^8) atTop atTop)
  filter_upwards [v.eventually (bases s hs),eventually_ge_atTop 4000] with k z q
  intro h l
  have r : 4*(28*k+1)^2+1 ≤ k^8 := by
    calc
      _ ≤ 4000*k^2 := by nlinarith
      _ ≤ k*k^2 := Nat.mul_le_mul_right _ q
      _ = k^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have e : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have u := z (56*k) (by omega) (by nlinarith)
  have y := log_nonneg e
  refine ⟨by positivity,u,r,?_⟩
  have a : Level (k^8) 1 k := ⟨u.two,by positivity,by rw [pow_one];exact_mod_cast
    (show k ≤ k^8 by nlinarith)⟩
  have b : Level (k^8) 1 (log k) := ⟨u.two,y,(log_le_self (by positivity)).trans a.cap⟩
  have c : Level (k^8) 1 h := ⟨u.two,by positivity,by
    rw [pow_one]; exact_mod_cast (show h ≤ k^8 by nlinarith)⟩
  exact ((u.M.mul u.c4).mul (a.add ((a.mul b).mul c))).up (by decide)

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
