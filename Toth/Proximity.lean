module

public import Toth.Payroll

/-! Identify possible outside entrances after an exchange near an arbitrary interior set. -/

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

open Planar Grid
variable {a b u : Point} {U : Set Site} {g : Pin} {n L : ℕ}
    {V : Finset Point → Point → Bool} {P : Route}

def Hits (D : Finset Site) (c : Site → I) (U : Set Site) (l : List Point) :=
  ∃ z ∈ touched (unit c) (region D c) l, z ∈ U

def notices (D : Finset Site) (C : Set Site) (c : Site → I) (U : Set Site) (R : Log) :=
  (keys R).filter fun u => ¬ timeZero u ∧ outer D u ∧ ∃ v : Route,
    Follows (mapOf D C R) v ∧ inlet v = .inl u ∧ Hits D c U v.letters

theorem notices_mem :
    u ∈ notices D C c U (data s D C c ω) ↔
    ¬timeZero u ∧ ∃ v, Starts s ω D C c u v ∧ Hits D c U v.letters := by
  rw [notices,Finset.mem_filter,read_map]
  constructor
  · rintro ⟨k,l,h,v,a,b,t⟩
    exact ⟨l,v,⟨outside_port h k,a,b⟩,t⟩
  rintro ⟨h,v,m,t⟩
  exact ⟨source_mem.mpr (m.1.feed_in c),h,external m.1,v,m.2.1,m.2.2,t⟩

theorem Joins.nearby_limit (h : Joins D C c V a b (data s D C c ω) (data s D C c ξ))
    (a₀ : Room.port s ω D C a) (b₀ : Room.port s ω D C b) (t : timeZero a) (U : Set Site) :
    notices D C c U (data s D C c ξ) ⊆ insert b (notices D C c U (data s D C c ω)) := by
  have g := h.2
  rw [read_map,read_map] at g
  intro u d
  by_cases e : u = b
  · simp [e]
  obtain ⟨y,z,k,l⟩ := notices_mem.mp d
  exact Finset.mem_insert_of_mem (notices_mem.mpr ⟨y,z,
    ⟨key_port k.1 h.1.symm,g.symm.rest (resolved ..) (key_port a₀ h.1) (key_port b₀ h.1)
      k.1 (fun f => y (f ▸ t)) (Ne.symm e) k.2.1 k.2.2,k.2.2⟩,l⟩)



theorem Joins.nearby_limit' (h : Joins D C c V a b (data s D C c ω) (data s D C c ξ))
    (a₀ : Room.port s ω D C a) (b₀ : Room.port s ω D C b) (t : timeZero b) (U : Set Site) :
    notices D C c U (data s D C c ξ) ⊆ insert a (notices D C c U (data s D C c ω)) := by
  have g := h.2
  rw [read_map,read_map] at g
  intro u d
  by_cases e : u = a
  · simp [e]
  obtain ⟨y,z,k,l⟩ := notices_mem.mp d
  exact Finset.mem_insert_of_mem (notices_mem.mpr ⟨y,z,
    ⟨key_port k.1 h.1.symm,g.symm.rest (resolved ..) (key_port a₀ h.1) (key_port b₀ h.1)
      k.1 (Ne.symm e) (fun f => y (f ▸ t)) k.2.1 k.2.2,k.2.2⟩,l⟩)



def Inset (D : Finset Site) (c : Site → I) (U : Set Site) (n : ℕ) :=
  ∀ {g : Pin}, door D g.2.1 → ∀ y ∈ D, ∀ z ∈ D, c y = c z → z ∈ U →
    ∃ t, coord t (entry D g).1 + 2*(n:ℤ) ≤ coord t y

theorem Inset.far (k : Inset D c U n) (h : door D g.2.1)
    {P : Route} (w : Starts s ω D C c (entry D g) P)
    (e : Hits D c U P.letters) :
    Grid.Far s ω D univ n (entry D g) := by
  obtain ⟨z,⟨a,ha,m⟩,e⟩ := e
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  have zv := Finset.mem_filter.mp (show z ∈ area D c (unit c v) from m)
  have vz := k (g := g) h v.1 (w.read _ hv).mem z zv.1 zv.2.symm e
  obtain ⟨l,hl,f⟩ := w.shape
  rw [hl] at hv
  obtain ⟨i,t⟩ := visit f hv
  exact ⟨_,_,Set.mem_univ _,t,vz⟩

theorem Inset.bound (k : Inset D c U n) (s : ℝ) (ω : Sample) (C : Set Site) :
    ((notices D C c U (data s D C c ω)).card:ℝ) ≤ farCount s D (incident D) n univ ω := by
  unfold farCount Dial.number
  rw [← Finset.card_image_of_injective _ (entry_inj D)]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp
  obtain ⟨t,v,g,e⟩ := notices_mem.mp hp
  rcases g.1 with l|⟨i,u,hi,h,d,rfl⟩
  · exact (t l.2.2).elim
  have a : u.1 ∈ incident D := incident_mem.mpr ⟨_,d.2,by unfold dst adjacent;split <;> simp⟩
  exact Finset.mem_image.mpr ⟨(i,u),Finset.mem_filter.mpr
    ⟨mem_pins.mpr ⟨hi,a,h⟩,(traveled_iff (g := (i,u)) (ω := ω) d h).mpr (k.far d g e)⟩,rfl⟩


def spotted (D : Finset Site) (c : Site → I) (U : Set Site) (u : Point)
    (E : Finset Point) (g : Point → Point ⊕ Point) :=
  u ∈ E ∧ ¬timeZero u ∧ outer D u ∧ ∃ Q : Route, Follows g Q ∧ inlet Q = .inl u ∧
    Hits D c U Q.letters

theorem spotted_meas :
    outcome s D C c (spotted D c U u) =
      {ω | u ∈ notices D C c U (data s D C c ω)} := by
  ext ω
  simp only [outcome,Meets,spotted,notices,mem_ofPred_eq,Finset.mem_filter]

theorem spotted_bound (w : Inset D c U n) (ha : 0 < n)
    (t : D ⊆ square (L*n)) (s : ℝ) (C : Set Site) :
    (∑' u, law s (outcome s D C c (spotted D c U u))) ≤
      ENNReal.ofReal (Grid.factor L * conductance s n) := by
  let g := farCount s D (incident D) n univ
  have v : Concentrated (law s) g := far_concentrated ..
  have j := far_mean s (incident D) (show (D : Set Site) ⊆ (square (L*n) : Set Site) from t) ha
  rw [Many.sum_eq _ (fun _ => outcome_meas)]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal j)
  rw [ofReal_integral_eq_lintegral_ofReal v.finite (ae_of_all _ v.nonneg)]
  apply lintegral_mono
  intro ω
  let F := notices D C c U (data s D C c ω)
  refine le_trans (Many.upper (n := F.card) ⟨F,le_rfl,fun u h => ?_⟩) ?_
  · rwa [spotted_meas] at h
  simpa [F] using ENNReal.ofReal_le_ofReal (w.bound s ω C)


end Account
end Room
end Trace
end Toth
