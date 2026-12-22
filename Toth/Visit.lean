module

public import Toth.Quick
public import Toth.Moments

/-! The two end portions of a traversal witness many large displacements before first return. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Trace

def Positive (d : Dir) := above d 0
def slabSites (d : Dir) (m : ℕ) := {x | 0 < coord d x ∧ coord d x ≤ m}

@[simp] theorem coord_zero (d : Dir) : coord d 0 = 0 := by simp [coord,axis]

theorem Active.start {s : ℝ} {ω : Sample} {d : Dir} {k : Index} (ha : Active s ω 0 d k) :
    Inlet s ω (Positive d) (landing 0 d k) := by
  simpa only [coord_zero,Positive] using ha.inlet

theorem slab_pos (d : Dir) (m : ℕ) : slabSites d m ⊆ Positive d := fun _ h => h.1

variable {s : ℝ} {ω : Sample} {p q : Point} {i j l n r N : ℕ} {x y : Site}
  {d : Dir} {k : Index} {U : Set Site}

theorem Track.trim (h : Track s ω (Positive d) p q n) (hp : p.1 ∈ slabSites d r)
    (e : (r:ℤ) ≤ coord d q.1) :
    ∃ z m, Track s ω (slabSites d r) p z m ∧ r ≤ coord d z.1 := by
  have a : Track s ω (slabSites d r) p q n ∨
      ∃ z m, Track s ω (slabSites d r) p z m ∧ r ≤ coord d z.1 := by
    clear e
    induction h with
    | nil => exact .inl .nil
    | @snoc a b i _ h he ih =>
      rcases ih with ht|ht
      · rcases le_or_gt (coord d b.1) r with hb|hb
        · exact .inl (.snoc ht h ⟨he,hb⟩)
        obtain ⟨eq,_⟩ := h.cross (ht.end_mem hp).2 hb
        exact .inr ⟨a,_,ht,eq.ge⟩
      exact .inr ht
  exact a.elim (fun h => ⟨_,_,h,e⟩) id

theorem Through.trim (h : Through s ω 0 d r k) (hr : 1 ≤ r) :
    ∃ z m, Track s ω (slabSites d r) (landing 0 d k) z m ∧ r ≤ coord d z.1 := by
  obtain ⟨_,z,ht,e⟩ := h
  rw [coord_zero] at ht e
  rw [zero_add] at e
  obtain ⟨m,hm⟩ := ht.track
  exact hm.trim (by simp [slabSites,landing,coord_move];omega) e

theorem Track.before_return (h : Track s ω U p (base x) i) (a : Inlet s ω U p)
    (g : Track s ω U (base x) q j) (hw : ∀ i, Regular (ω i)) : Long (plane s ω) x j := by
  intro m hm e
  obtain ⟨z,hz,_,_⟩ := g.visit hm
  obtain rfl : z = x := (hz.position hw).symm.trans e
  have eq := (h.recover a (h.concat hz) a).2
  omega

theorem coord_sq (d : Dir) (x : Site) : (coord d x:ℝ)^2 ≤ sqDist 0 x := by
  rcases d with ⟨_|_,_|_⟩ <;> simp [coord,axis,sqDist] <;> positivity

def Clean (ω : Sample) := (∀ i, Regular (ω i)) ∧ ∀ v i, Regular (shift v ω i)

theorem ae_clean (s : ℝ) (hs : 0 < s) : ∀ᵐ ω ∂law s, Clean ω :=
  (ae_regular s hs).and (ae_all_iff.2 fun v =>
    (measure_shift s v).quasiMeasurePreserving.ae (ae_regular s hs))

theorem Track.reward (hw : Clean ω) (h : Track s ω U p (base x) i) (a : Inlet s ω U p)
    (g : Track s ω U (base x) (base y) j) (e : coord d x + 2*r ≤ coord d y) :
    (2*(r:ℝ))^2 ≤ stopped s 1 j (shift x ω) := by
  have hl := h.before_return a g hw.1
  have he (n : ℕ) : pos s n (shift x ω) + x = (plane s ω)^[n] x := by
    simpa only [pos,zero_add] using translated_iterate (s := s) (ω := ω) (v := x) (hw.2 x) 0 n
  have ho : Long (plane s (shift x ω)) 0 j := by
    intro n hn eq
    have hf := he (n+1)
    rw [show pos s (n+1) (shift x ω) = 0 from eq,zero_add] at hf
    exact hl n hn hf.symm
  rw [stopped,ite_eq_left ho,pow_one]
  apply le_trans _ (coord_sq d _)
  apply pow_le_pow_left₀ (by positivity)
  have f := (he j).trans (g.position hw.1)
  rw [← f,coord_add] at e
  exact_mod_cast (show 2*(r:ℤ) ≤ coord d (pos s j (shift x ω)) by omega)

def Late (s : ℝ) (ω : Sample) (d : Dir) (r l : ℕ) (k : Index) (x : Site) (j : Index) :=
  Active s ω 0 d k ∧ coord d x = 3*r ∧ Quick s ω x d r l j ∧
    ∃ i, Track s ω (Positive d) (landing 0 d k) (landing x d j) i

theorem last_fast (ha : Active s ω 0 d k)
    (hx : Track s ω (slabSites d (4*r)) (landing 0 d k) p i)
    (h : Track s ω (slabSites d (4*r)) p q j) (hq : 4*(r:ℤ) ≤ coord d q.1)
    (hr : 1 ≤ r) (he : coord d p.1 ≤ 3*r) (hj : j ≤ l) :
    ∃ y a, Late s ω d r l k y a := by
  have hp : p.1 ∈ Positive d := (hx.weaken (slab_pos ..)).end_mem ha.start.2.1
  obtain ⟨y,_,hy,a,hd,n,m,hn,hm,ee⟩ :=
    (h.weaken (slab_pos ..)).depart hp he (by omega)
  refine ⟨y,a,ha,hy,⟨hd,q,m,?_,by omega,by omega⟩,_,(hx.weaken (slab_pos ..)).concat hn⟩
  rwa [hy]

def energy (s : ℝ) (N : ℕ) (ω : Sample) := ∑ i ∈ Finset.range N, stopped s 1 (i+1) ω

theorem energy_nonneg (s : ℝ) (N : ℕ) (ω : Sample) : 0 ≤ energy s N ω :=
  Finset.sum_nonneg fun _ _ => stopped_nonneg ..

theorem initial_energy (hw : Clean ω) (ha : Active s ω 0 d k) (hr : 1 ≤ r)
    (early : ¬ Quick s ω 0 d r l k) (late : ¬ ∃ y a, Late s ω d r l k y a)
    (hx : Track s ω (slabSites d (4*r)) (landing 0 d k) (base x) i)
    (h : Track s ω (slabSites d (4*r)) (base x) q j)
    (hq : 4*(r:ℤ) ≤ coord d q.1) (hi : i ≤ l) (hj : j ≤ N) :
    (l:ℝ) * (2*(r:ℝ))^2 ≤ energy s N (shift x ω) := by
  have hc : coord d x < r := by
    by_contra! hn
    apply early
    rw [Quick,coord_zero,zero_add]
    exact ⟨ha,_,_,hx.weaken (slab_pos ..),hn,hi⟩
  have ht : l < j := lt_of_not_ge fun he =>
    late (last_fast ha hx h hq hr (show coord d x ≤ 3*r by omega) he)
  let f := fun m => j-l+m
  have val (m : ℕ) (hm : m ∈ Finset.range l) :
      (2*(r:ℝ))^2 ≤ stopped s 1 (f m+1) (shift x ω) := by
    have hm' := Finset.mem_range.mp hm
    obtain ⟨y,hy,hz,_⟩ := h.visit (i := f m) (by unfold f; omega)
    have high : 3*(r:ℤ) < coord d y :=
      lt_of_not_ge fun u => late (last_fast ha (hx.concat hy) hz hq hr u (by unfold f; omega))
    exact (hx.weaken (slab_pos ..)).reward hw ha.start (hy.weaken (slab_pos ..))
      (d := d) (show coord d x + 2*r ≤ coord d y by omega)
  have sub : (Finset.range l).image f ⊆ Finset.range N := by
    intro a ha
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_range] at hm ⊢
    unfold f
    omega
  have b := Finset.sum_le_sum_of_injOn (f := fun _ => (2*(r:ℝ))^2)
    (g := fun i => stopped s 1 (i+1) (shift x ω)) f
    (fun _ _ _ _ e => Nat.add_left_cancel e) sub val (fun _ _ _ => stopped_nonneg ..)
  simpa only [energy,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using b

end Trace
end Toth
