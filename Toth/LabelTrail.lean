module

public import Toth.RootedTail

/-! Shortest axial trails on rectangular sets of labels. Distances are measured to a fixed terminal. -/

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
namespace Garden

open Budgeting Layout

variable {V I B H G A F Z U : Finset Site} {x y z p q : Site}
  {r w d l k K i n b : ℕ} {ρ : Site → ℕ} {T : Site → Finset Site}

variable {g : Gauge} {f : Signal} {S : Finset Site}

abbrev Link := Site × Site

inductive Trail (U : Finset Site) : Site → Site → List Link → Prop
  | stay {x : Site} (u : x ∈ U) : Trail U x x []
  | next {x y z : Site} {t : List Link} (u : x ∈ U) (e : span x y = 1) (w : Trail U y z t) :
      Trail U x z ((x,y)::t)

variable {t u : List Link}

theorem Trail.left (a : Trail U x y t) : x ∈ U := by cases a <;> assumption

theorem Trail.right (a : Trail U x y t) : y ∈ U := by induction a <;> assumption

theorem Trail.append (a : Trail U x y t) (b : Trail U y z u) :
    Trail U x z (t++u) := by
  induction a with
  | stay => exact b
  | next h e _ ih => exact .next h e (ih b)

theorem Trail.valid (a : Trail U x y t) (v : (p,q) ∈ t) :
    p ∈ U ∧ q ∈ U ∧ span p q = 1 := by
  induction a with
  | stay => simp at v
  | next h e b ih =>
    rcases List.mem_cons.mp v with g|g
    · cases g
      exact ⟨h,b.left,e⟩
    exact ih g

theorem Trail.line {x : Site} (c : ∀ p, Between x p y → p ∈ U) :
    ∃ t, Trail U x y t ∧ t.length = span x y := by
  have a := c x (by unfold Between;omega)
  by_cases e : x = y
  · subst x; exact ⟨[],.stay a,by simp [span]⟩
  obtain ⟨w,o,h,k⟩ := unit_step e
  obtain ⟨t,j,g⟩ := Trail.line (x := w)
    (fun p t => c _ (by unfold Between at *;omega))
  exact ⟨_,.next a h j,by rw [List.length_cons,g,k]⟩
termination_by span x y
decreasing_by omega

theorem Field.disk_line (b : Field V) (l : disk V p r ⊆ U)
    (a : x ∈ disk V p r) (v : y ∈ disk V p r) :
    ∃ t, Trail U x y t ∧ t.length ≤ 4*r := by
  obtain ⟨w,z,rfl⟩ := b
  obtain ⟨i,j⟩ := disk_iff.mp a
  obtain ⟨k,h⟩ := disk_iff.mp v
  simp only [square_mem,rad,Budgeting.separation] at i j k h
  have e (q) (g : Between x q y) : q ∈ U := by
    apply l
    simp only [disk_iff,square_mem,rad,Budgeting.separation,Between] at g ⊢
    omega
  obtain ⟨t,u,v⟩ := Trail.line e
  exact ⟨_,u,v.le.trans (by unfold span;omega)⟩

theorem Joined.trail (c : Joined V (large V w) I B z) (b : Field V)
    (a : x ∈ body V (large V w) I B) (v : y ∈ body V (large V w) I B) :
    ∃ t, Trail (body V (large V w) I B) x y t := by
  let U := body V (large V w) I B
  let P (q) := ∃ t, Trail U x q t
  have e (p d) (l : disk V p d ⊆ U) : confined P (disk V p d) := by
    rintro q h ⟨t,k⟩ r u
    obtain ⟨s,w,_⟩ := b.disk_line l h u
    exact ⟨_,k.append w⟩
  exact (c.at_any a).spread P ⟨_,.stay a⟩
    ⟨fun _ j => e _ _ (body_left j),fun _ j => e _ _ (body_right (T := large V w) j)⟩ _ v

def reaches (U : Finset Site) (x y : Site) (n : ℕ) :=
  ∃ t, Trail U x y t ∧ t.length = n

def distance (U : Finset Site) (x y : Site) :=
  if h : ∃ n, reaches U x y n then Nat.find h else 0

theorem Trail.optimal (a : Trail U x y t) : distance U x y ≤ t.length ∧
    ∃ u, Trail U x y u ∧ u.length = distance U x y := by
  have h : ∃ n, reaches U x y n := ⟨_,t,a,rfl⟩
  rw [distance,dite_eq_left h]
  exact ⟨Nat.find_min' h (show reaches U x y t.length from ⟨_,a,rfl⟩),Nat.find_spec h⟩

theorem Trail.triangle (a : Trail U x y t) (b : Trail U y z u) :
    distance U x z ≤ t.length + distance U y z := by
  obtain ⟨l,w,j⟩ := b.optimal.2
  simpa only [List.length_append,j] using (a.append w).optimal.1

theorem Trail.all_positions (a : Trail U x y t) (v : t.length = distance U x y) :
    (∀ p q, (p,q) ∈ t → distance U p y < t.length + 1 ∧ 0 < distance U p y) ∧
    t.Nodup ∧ Finset.range t.length ⊆ U.image (fun p => distance U p y) := by
  induction a with
  | stay => exact ⟨by simp,by simp,by simp⟩
  | @next x p y t h e b ih =>
    have w : distance U x y ≤ 1 + distance U p y := (Trail.next h e (.stay b.left)).triangle b
    have k : t.length = distance U p y := by
      have := b.optimal.1
      rw [List.length_cons] at v
      omega
    obtain ⟨c,n,j⟩ := ih k
    rw [List.length_cons] at v ⊢
    refine ⟨?_,List.nodup_cons.mpr ⟨fun l => ?_,n⟩,?_⟩
    · intro u v' l
      rcases List.mem_cons.mp l with g|g
      · cases g; omega
      have := c _ _ g
      omega
    · have := c _ _ l
      omega
    rw [Finset.range_add_one]
    exact Finset.insert_subset (Finset.mem_image.mpr ⟨_,b.left,k.symm⟩) j

end Garden
end Renewal
end Account
end Room
end Trace
end Toth
