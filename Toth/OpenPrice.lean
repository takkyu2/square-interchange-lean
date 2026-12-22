module

public import Toth.Abacus
public import Toth.Detect

/-! A one-exchange bound with visibility computed from the unaltered domain of the route table. -/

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


open Filter

variable {J : Finset Edge} {V : Finset Point → Point → Bool} {U X Y : Set Sample}
  {g : Point → Point ⊕ Point} {a b : Point}

def OpenPrice (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I)
    (J : Finset Edge) (V : Finset Point → Point → Bool) (U : Set Sample) (K : ℝ≥0∞) :=
  MeasurableSet U ∧
  ∀ᵐ ω ∂law s, ∀ R x y, x ∈ keys R → y ∈ keys R → unit c x = unit c y → V (keys R) x = true →
    portionOf s D C c J ω U R ≤ K * phase s D C c J ω (turn x y R)

theorem OpenPrice.of_prepared {G : ℕ → Set Sample} {keep : Point → Bool}
    (h : Prepared s D C c J keep G K) :
    OpenPrice s D C c J (fun _ => keep) (G 0) K := by
  refine ⟨h.1 _,?_⟩
  filter_upwards [distributes s J] with ω f
  intro R x y a b t u
  by_cases l : portionOf s D C c J ω (G 0) R = 0
  · rw [l];exact bot_le
  exact ((h.2 0 (by decide) x ((realized_part l).use a) u).pay
    (h.1 _) f a b t).trans (mul_le_mul_of_nonneg_left (section_le ..) bot_le)

def Joins (D : Finset Site) (C : Set Site) (c : Site → I)
    (V : Finset Point → Point → Bool) (a b : Point) (R T : Log) :=
  keys T = keys R ∧ Step (unit c) (V (keys R)) (.inl a) (.inl b) (mapOf D C R) (mapOf D C T)

theorem Joins.unique {S : Log} (h : Joins D C c V a b R T) (k : Joins D C c V a b S T)
    (r : Realized s D C c R) (l : Realized s D C c S) : R = S := by
  have e := h.1.symm.trans k.1
  have t := h.2.symm
  rw [e] at t
  exact recover_log r l e (t.unique k.2.symm)

theorem paid_step (price : ∀ R x y, x ∈ keys R → y ∈ keys R → unit c x = unit c y →
    V (keys R) x = true → portionOf s D C c J ω U R ≤ K * phase s D C c J ω (turn x y R))
    (ha : a ∈ keys R) (hb : b ∈ keys R)
    (m : portionOf s D C c J ω U R ≠ 0)
    (t : Step (unit c) (V (keys R)) (.inl a) (.inl b) (mapOf D C R) g) :
    ∃ T, Joins D C c V a b R T ∧ mapOf D C T = g ∧
      portionOf s D C c J ω U R ≤ K * phase s D C c J ω T := by
  have h := realized_part m
  obtain ⟨x,y,w,_,l⟩ := id t
  obtain ⟨P,Q,p,q,j,k,r,_,_,_,m₁,m₂,z⟩ := w
  have hx := h.path p j ha (p := x) (by simp [m₁])
  have hy := h.path q k hb (p := y) (by simp [m₂])
  have e := h.swaps hx hy l.distinct l.same
  have b₀ : mapOf D C (turn x y R) = g := by
    funext t
    by_cases tx : t = x
    · subst t;exact e.left.trans l.left.symm
    by_cases ty : t = y
    · subst t;exact e.right.trans l.right.symm
    exact (e.other _ tx ty).trans (l.other _ tx ty).symm
  exact ⟨_,⟨keys_turn hx hy,by rwa [b₀]⟩,b₀,price R _ _ hx hy l.same z.1⟩

def Action (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I)
    (V : Finset Point → Point → Bool) (a b : Point) (Y : Set Sample) (R : Log) :=
  a ∈ keys R ∧ b ∈ keys R ∧ ∃ g, Step (unit c) (V (keys R)) (.inl a) (.inl b) (mapOf D C R) g ∧
    ∀ ξ, keys (data s D C c ξ) = keys R → routes s ξ D C c = g → ξ ∈ Y


def completeOn (m : Sample → Log) (Y : Set Sample) :=
  {ω | ∀ ξ, m ξ = m ω → ξ ∈ Y}

theorem full_meas (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I) (Y : Set Sample) :
    MeasurableSet (completeOn (data s D C c) Y) :=
  (Set.to_countable {R | ∀ ξ, data s D C c ξ = R → ξ ∈ Y}).measurableSet.preimage (data_meas s D C c)

theorem OpenPrice.bound (h : OpenPrice s D C c J V U K)
    (r : ∀ ω ∈ X, ω ∈ U ∧ Action s D C c V a b Y (data s D C c ω)) :
    law s X ≤ K * law s Y := by
  let m := data s D C c
  let Z := U ∩ {ω | Action s D C c V a b Y (m ω)}
  let W := completeOn m Y
  have w : MeasurableSet W := full_meas ..
  have z : MeasurableSet Z := h.1.inter
    ((Set.to_countable {R | Action s D C c V a b Y R}).measurableSet.preimage (data_meas s D C c))
  refine (measure_mono (show X ⊆ Z from fun _ x => r _ x)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left
      (measure_mono (show W ⊆ Y from fun _ k => k _ rfl)) bot_le))
  rw [section_sum (data_meas s D C c) z s J,section_sum (data_meas s D C c) w s J,
    ← lintegral_const_mul _ (Measurable.tsum (section_meas (data_meas s D C c) w s J))]
  apply lintegral_mono_ae
  filter_upwards [h.2] with ω k
  let t := sectionMass s m J ω
  have u : ∀ R, t Z R ≠ 0 → ∃ (T : Log) (_ : Unit), Joins D C c V a b R T ∧ t Z R ≤ K*t W T := by
    intro R p
    obtain ⟨ξ,q,e⟩ := section_exists p
    have a' : Action s D C c V a b Y R := e ▸ q.2
    obtain ⟨ha,hb,g,l,j⟩ := a'
    have l' : t Z R ≤ portionOf s D C c J ω U R := section_mono inter_subset_left ..
    obtain ⟨T,h,v,o⟩ := paid_step k ha hb
      (fun u => p (nonpos_iff_eq_zero.mp (l'.trans u.le))) l
    refine ⟨_,(),h,l'.trans (o.trans (mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le))⟩
    intro ζ hx
    change m (replace J ω ζ) = T at hx
    refine ⟨fun η hη => j η ?_ ?_,hx⟩
    · exact (congrArg keys (hη.trans hx)).trans h.1
    exact (read_map ..).symm.trans ((congrArg (mapOf D C) (hη.trans hx)).trans v)
  have t₀ := invoice (F := fun _ => Unit) (R := fun T _ R => Joins D C c V a b R T)
    u (fun _ _ _ _ a b g k => g.unique k (realized_part a) (realized_part b))
  simpa only [Fintype.card_unit,Nat.cast_one,one_mul,ENNReal.tsum_mul_left] using t₀



variable {P Q F G : Route} {u : Point} {m : ℕ}

theorem key_port (h : Room.port s ω D C p)
    (e : keys (data s D C c ξ) = keys (data s D C c ω)) : Room.port s ξ D C p :=
  outside_port (external h) (e.symm ▸ (source_mem.mpr (h.feed_in c)))

def visibility (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I)
    (V : Finset Point → Point → Bool) (ω : Sample) :=
  V (keys (data s D C c ω))

theorem deliver
    (i : Starts s ω D C c a P) (j : Starts s ω D C c b Q) (ne : a ≠ b)
    (e : Exchange (unit c) (visibility s D C c V ω) P Q F G)
    (out : ∀ ξ, Starts s ξ D C c a F → Starts s ξ D C c b G →
      Joins D C c V a b (data s D C c ω) (data s D C c ξ) → ξ ∈ Y) :
    Action s D C c V a b Y (data s D C c ω) := by
  obtain ⟨g,l,v,w,_⟩ := e.realize i.2.1 j.2.1 (i.2.1.pair_nodup j.2.1 (i.ne j ne))
  rw [i.2.2,j.2.2] at l
  refine ⟨source_mem.mpr (i.1.feed_in _),source_mem.mpr (j.1.feed_in _),g,by rw [read_map];exact l,?_⟩
  intro ζ u t
  subst g
  exact out _ ⟨key_port i.1 u,v,e.inlets.1.trans i.2.2⟩
    ⟨key_port j.1 u,w,e.inlets.2.trans j.2.2⟩ ⟨u,by rw [read_map,read_map];exact l⟩

theorem Joins.limit (h : Joins D C c V a b (data s D C c ω) (data s D C c ξ))
    (a₀ : Room.port s ω D C a) (b₀ : Room.port s ω D C b) (t : timeZero a) (m : ℕ) :
    detect D C c m (data s D C c ξ) ⊆ insert b (detect D C c m (data s D C c ω)) := by
  have g := h.2
  rw [read_map,read_map] at g
  intro u d
  by_cases e : u = b
  · simp [e]
  obtain ⟨y,z,k,l⟩ := detect_mem.mp d
  exact Finset.mem_insert_of_mem (detect_mem.mpr ⟨y,z,
    ⟨key_port k.1 h.1.symm,g.symm.rest (resolved ..) (key_port a₀ h.1) (key_port b₀ h.1)
      k.1 (fun f => y (f ▸ t)) (Ne.symm e) k.2.1 k.2.2,k.2.2⟩,l⟩)



theorem Joins.limit' (h : Joins D C c V a b (data s D C c ω) (data s D C c ξ))
    (a₀ : Room.port s ω D C a) (b₀ : Room.port s ω D C b) (t : timeZero b) (m : ℕ) :
    detect D C c m (data s D C c ξ) ⊆ insert a (detect D C c m (data s D C c ω)) := by
  have g := h.2
  rw [read_map,read_map] at g
  intro u d
  by_cases e : u = a
  · simp [e]
  obtain ⟨y,z,k,l⟩ := detect_mem.mp d
  exact Finset.mem_insert_of_mem (detect_mem.mpr ⟨y,z,
    ⟨key_port k.1 h.1.symm,g.symm.rest (resolved ..) (key_port a₀ h.1) (key_port b₀ h.1)
      k.1 (Ne.symm e) (fun f => y (f ▸ t)) k.2.1 k.2.2,k.2.2⟩,l⟩)


end Account
end Room
end Trace
end Toth
