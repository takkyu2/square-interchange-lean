module

public import Toth.ArmContact

/-! Separate ordinary visible switches from the correction needed when all candidate contacts are invisible. -/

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

namespace Sprint

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {U W C H : Set Site}
    {c : Site → I} {p q z u : Point} {x y a b : Site} {l m n j k i r h : ℕ}
    {P Q F G : Route} {d : Dir} {v : Choice}


open Course.Bars.Post Marks Marks.Arms Divider
variable {w : Site × Dir} {σ : Site → Site} {τ : Point → Point} {α t Z : ℝ}


open Ear Seal Pace
variable {S : Set Sample} {N K : ℝ} {T : ℕ} {V : Finset Point → I → Bool}

def hindered (s : ℝ) (D : Finset Site) (c : Site → I) (V : Finset Point → I → Bool)
    (k l j : ℕ) (S : Set Sample) (p : Point) (x y : Site) :=
  {ω ∈ S |
    let v := V (keys (data s D {x,y} c ω))
    ∃ P Q L, MatchAt s ω D c k l j p x y P Q ∧ Thin (unit c) v P.letters L ∧
      Miss s D {x,y} c V ω P Q ∧
      ∃ z ∈ L.map (unit c), v z = false ∧ z ∈ Q.letters.map (unit c)}

def visible (s : ℝ) (D : Finset Site) (c : Site → I) (V : Finset Point → I → Bool)
    (k l j : ℕ) (S : Set Sample) (p : Point) (x y : Site) :=
  {ω ∈ S | ∃ P Q, MatchAt s ω D c k l j p x y P Q ∧ ¬ Miss s D {x,y} c V ω P Q}

def competing (s : ℝ) (D : Finset Site) (m k l j : ℕ) (S : Set Sample) (N : ℝ) (t : Ticket) :=
  {ω ∈ S | Temperate s N l D ω ∧ ω ∈ offer s D m k l j t}

theorem cases_of_offer (u : Compact D c m) (g : 0 < m) (a : 0 < l)
    (r : Network (region D c)) (t : 1 ≤ N) (b : 8*N ≤ i) :
    competing s D m k l j S N (p,x,y) ⊆
      visible s D c V k (i*l) (i*(j+l)) S p x y ∪
      hindered s D c V k (i*l) (i*(j+l)) S p x y := by
  rintro ω ⟨v,r',d⟩
  obtain ⟨P,Q,h,o⟩ := at_offer g a d u r r' t b
  by_cases e : Miss s D {x,y} c V ω P Q
  · obtain ⟨L,l⟩ := thin (unit c) (V (keys (data s D {x,y} c ω))) P.letters
    obtain ⟨z,m,j⟩ := o _ L l
    exact .inr ⟨v,_,_,_,h,l,e,z,m,Bool.eq_false_iff.mpr
      (fun y => e (l.compare.mpr ⟨_,m,y,j⟩)),j⟩
  exact .inl ⟨v,_,_,h,e⟩

structure Charge (s : ℝ) (D : Finset Site) (m k l j i T : ℕ) (K : ℝ) (S : Set Sample)
    (x y : Site) where
  c : Site → ℕ
  J : Finset Edge
  V : Finset Point → ℕ → Bool
  d : ℕ
  fine : Compact D c m
  net : Network (region D c)
  cap : ∀ p, (zone D c p).card ≤ d
  length : i*d+1 ≤ T
  ordinary : OpenPrice s D {x,y} c J (maskOf c V) S (ENNReal.ofReal K)
  repair : ∀ p, law s (hindered s D c V k (i*l) (i*(j+l)) S p x y) ≤
    ENNReal.ofReal K * law s (bill s D k (T*l) (T*(j+l)) (p,x,y))

theorem inflated (w : i*h+1 ≤ T) (a : 0 < l) (k : n ≤ i*l) :
    n*h+1 ≤ T*l := calc
  _ ≤ i*l*h+l := Nat.add_le_add (Nat.mul_le_mul_right _ k) a
  _ = (i*h+1)*l := by ring
  _ ≤ T*l := Nat.mul_le_mul_right _ w

theorem Charge.transfer (w : Charge s D m k l j i T K S x y)
    (g : 0 < m) (a : 0 < l) (t : 1 ≤ N) (b : 8*N ≤ i) (p : Point) :
    law s (competing s D m k l j S N (p,x,y)) ≤
      ENNReal.ofReal (2*K) * law s (bill s D k (T*l) (T*(j+l)) (p,x,y)) := by
  have z : law s (visible s D w.c w.V k (i*l) (i*(j+l)) S p x y) ≤
      ENNReal.ofReal K * law s (bill s D k (T*l) (T*(j+l)) (p,x,y)) := by
    by_cases d : y ∈ D
    · apply Sprint.ordinary w.ordinary d w.cap
      rintro ω ⟨e,P,Q,⟨x₀,_,_,_,a₁,a₂,c₁,c₂,f₁,f₂,f₃⟩,q⟩
      exact ⟨e,x₀,P,Q,a₁,a₂,c₁,c₂,f₁,inflated w.length (by omega) f₂,
        inflated w.length a f₃,not_not.mp q⟩
    have e : visible s D w.c w.V k (i*l) (i*(j+l)) S p x y = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ω ⟨_,_,_,h,_⟩
      exact d h.2.2.2.1
    simp [e]
  refine (measure_mono (cases_of_offer w.fine g a w.net t b)).trans
    ((measure_union_le ..).trans ((add_le_add z (w.repair p)).trans ?_))
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,mul_assoc,two_mul]

theorem preconditions (g : 0 < m) (e : ω ∈ offer s D m k l j (p,x,y)) :
    x ≠ y ∧ x ∈ D ∧ y ∈ D ∧ Deep D k x ∧ Deep D k y := by
  obtain ⟨_,_,_,w,_,_,_,a,b,d,_,_,_,_,_,h,v,_,f⟩ := e
  obtain ⟨i,o,_⟩ := endpoints g h v
  exact ⟨a,b,d,(f x (pad_contains i)).2,(f y (pad_contains o)).2⟩


def Supported (s : ℝ) (D : Finset Site) (m k l j i T : ℕ) (K : ℝ) (S : Set Sample) :=
  ∀ x y : Site, x ≠ y → x ∈ D → y ∈ D → Deep D k x → Deep D k y →
    Nonempty (Charge s D m k l j i T K S x y)

theorem Supported.total (w : Supported s D m k l j i T K S)
    (sub : D ⊆ square (h*k)) (e : 0 < k)
    (g : 0 < m) (a : 0 < l) (t : 1 ≤ N) (b : 8*N ≤ i) (z : 0 ≤ K) :
    ∑' t, law s (competing s D m k l j S N t) ≤ ENNReal.ofReal
      (2*K * ((T*(j+l)+1:ℕ)^2 * ((Grid.factor h * (k * fastFlux s k (T*l))) *
        (Grid.factor h * (k * fastFlux s k (T*l)) + 16)))) := by
  apply paid sub e (by positivity)
  rintro ⟨p,x,y⟩
  by_cases j' : (competing s D m k l j S N (p,x,y)).Nonempty
  · obtain ⟨ω,_,_,h⟩ := j'
    obtain ⟨e,d,f,r,q⟩ := preconditions g h
    obtain ⟨v⟩ := w x y e d f r q
    exact v.transfer g a t b p
  simp [not_nonempty_iff_eq_empty.mp j']


end Sprint
end Tube
end Account
end Room
end Trace
end Toth
