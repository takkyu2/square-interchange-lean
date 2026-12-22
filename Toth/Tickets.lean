module

public import Toth.Quota
public import Toth.Ordinary

/-! Pricing direct and three-exchange changes with a bounded set of possible inverse auxiliary ports. -/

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

open Selection Quota

abbrev Ticket := Option Point

variable {X Y : Site} {keep : Point → Bool} {J : Finset Edge} {r : Point}
  {f g : Point → Point ⊕ Point} {a : Ticket} {n N : ℕ}

def outer (D : Finset Site) (p : Point) := timeZero p ∨ (mirror p).1 ∉ D

theorem external (h : port s ω D C p) : outer D p := by
  rcases h with t|⟨i,u,_,_,e,rfl⟩
  · exact .inl t.2.2
  right
  rw [wall_mirror]
  exact e.1

theorem outside_port (e : outer D p) (h : p ∈ keys (data s D C c ω)) :
    port s ω D C p := by
  have u := source_mem.mp h
  have m := u.mem
  rcases u with t|⟨i,g,hi,b,k,t⟩
  · exact .inl ⟨m,t.2⟩
  have v : Valid ω p := by
    have a := entry_valid (a := real ω) (g := (i,g)) b (zone D c p)
    rwa [← t] at a
  exact port_of_tick (t := g) v (by rw [t];rfl) (by rw [t];exact hi) m
    (e.resolve_left (by rw [t];simp [timeZero,entry]))

def Move (D : Finset Site) (c : Site → I) (keep : Point → Bool) (X Y : Site)
    (a : Ticket) (R : Log) (f g : Point → Point ⊕ Point) : Prop :=
  base X ∈ keys R ∧ base Y ∈ keys R ∧
    match a with
    | none => Step (unit c) keep (.inl (base X)) (.inl (base Y)) f g
    | some p => p ∈ keys R ∧ outer D p ∧ base X ≠ p ∧ base Y ≠ p ∧
      Three (unit c) keep (.inl (base X)) (.inl (base Y)) (.inl p) f g

structure Connect (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I)
    (keep : Point → Bool) (X Y : Site) (R : Log) (a : Ticket) (T : Log) : Prop where
  src : Realized s D C c R
  dst : Realized s D C c T
  same : keys T = keys R
  way : Move D c keep X Y a R (mapOf D C R) (mapOf D C T)

theorem Move.unique {g' : Point → Point ⊕ Point}
    (e : Move D c keep X Y a R f g) (v : Move D c keep X Y a R f g') : g = g' := by
  cases a with
  | none => exact Step.unique e.2.2 v.2.2
  | some p =>
    obtain ⟨_,_,_,_,_,_,u,l,s₁,s₂,s₃⟩ := e
    obtain ⟨_,_,_,_,_,_,m,n,r₁,r₂,r₃⟩ := v
    obtain rfl := s₁.unique r₁
    obtain rfl := s₂.unique r₂
    exact s₃.unique r₃

theorem Move.recover {f' : Point → Point ⊕ Point} {R' : Log}
    (e : Move D c keep X Y a R f g) (v : Move D c keep X Y a R' f' g) : f = f' := by
  cases a with
  | none => exact (Step.symm e.2.2).unique (Step.symm v.2.2)
  | some p =>
    obtain ⟨_,_,_,_,_,_,u⟩ := e
    obtain ⟨_,_,_,_,_,_,k⟩ := v
    exact u.recover k

theorem Connect.unique {T' : Log} (h : Connect s D C c keep X Y R a T)
    (e : Connect s D C c keep X Y R a T') : T = T' :=
  recover_log h.dst e.dst (h.same.trans e.same.symm) (h.way.unique e.way)

theorem Connect.recover {R' : Log} (h : Connect s D C c keep X Y R a T)
    (e : Connect s D C c keep X Y R' a T) : R = R' :=
  recover_log h.src e.src (h.same.symm.trans e.same) (h.way.recover e.way)

theorem Connect.route {c : Site → ℕ} (h : Connect s D C c keep X Y
    (data s D C c ω) a (data s D C c ξ)) : RouteChoice s ω ξ D C X Y := by
  have e := h.way
  rw [read_map,read_map] at e
  refine ⟨c,keep,?_⟩
  cases a with
  | none => exact .inl e.2.2
  | some p =>
    obtain ⟨_,_,u,b,k,l,m⟩ := e
    exact .inr ⟨p,outside_port b u,k,l,m⟩

theorem Covered.realize (v : Covered s D C c J ω keep K) (k : 1 ≤ K)
    (u : phase s D C c J ω R ≠ 0)
    (t : Move D c keep X Y a R (mapOf D C R) g) :
    ∃ T, Connect s D C c keep X Y R a T ∧ mapOf D C T = g ∧
      phase s D C c J ω R ≤ K^6 * phase s D C c J ω T := by
  have h := realized_of_pos u
  suffices b : ∃ T, phase s D C c J ω T ≠ 0 ∧ keys T = keys R ∧ mapOf D C T = g ∧
      phase s D C c J ω R ≤ K^6 * phase s D C c J ω T by
    obtain ⟨T,f,e,rfl,z⟩ := b
    exact ⟨T,⟨h,realized_of_pos f,e,t⟩,rfl,z⟩
  cases a with
  | none =>
    obtain ⟨T,m,l,y,d⟩ := v.step t.1 t.2.1 u t.2.2
    exact ⟨T,m,l,y,d.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ k (by decide : 2 ≤ 6)) bot_le)⟩
  | some p =>
    obtain ⟨hx,hy,hp,_,_,_,q⟩ := t
    exact v.three hx hy hp u q


def candidates (R : Log) : Finset Ticket := insert none ((keys R).image some)

def MenuOf (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I) (keep : Point → Bool)
    (X Y : Site) (back : Log → Finset Ticket) (n N : ℕ) : Menu Log Ticket n N where
  link := Connect s D C c keep X Y
  entry := candidates
  exit T := if (back T).card ≤ N then back T else ∅
  num T := by split <;> simp_all
  uniq u v := u.unique v
  back u v := u.recover v

variable {back : Log → Finset Ticket} {B δ : ℝ}

def Enough (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I) (keep : Point → Bool)
    (X Y : Site) (back : Log → Finset Ticket) (n N : ℕ) (R : Log) :=
  ∃ F : Finset Ticket, n ≤ F.card ∧ ∀ a ∈ F, ∃ g, Move D c keep X Y a R (mapOf D C R) g ∧
    ∀ T, Connect s D C c keep X Y R a T → mapOf D C T = g →
      a ∈ back T ∧ (back T).card ≤ N

theorem Move.candidate (h : Move D c keep X Y a R f g) : a ∈ candidates R := by
  cases a with
  | none => simp [candidates]
  | some p =>
    obtain ⟨_,_,t,_⟩ := h
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,t,rfl⟩)

theorem Enough.full (h : Enough s D C c keep X Y back n N R) (hn : 0 < n)
    (v : Covered s D C c J ω keep K) (k : 1 ≤ K) :
    let V := MenuOf s D C c keep X Y back n N
    (∑' T, V.tab (phase s D C c J ω) (K^6) R T) = phase s D C c J ω R := by
  intro V
  by_cases z : phase s D C c J ω R = 0
  · exact le_antisymm (V.cap _ _ _ hn) (z ▸ bot_le)
  apply Menu.filled _ hn
  · intro a _ T hop _
    obtain ⟨U,o,_,e⟩ := v.realize k z (show Connect s D C c keep X Y R a T from hop).way
    exact (o.unique hop) ▸ e
  obtain ⟨F,sz,t⟩ := h
  refine sz.trans (Finset.card_le_card fun a ha => ?_)
  obtain ⟨g,m,e⟩ := t a ha
  obtain ⟨T,b,a',_⟩ := v.realize k z m
  have l := e T b a'
  exact Finset.mem_filter.mpr ⟨m.candidate,T,b,by simp [V,MenuOf,l.2,l.1]⟩

theorem ticket_works {c : Site → ℕ} (s : ℝ) (D : Finset Site) (C : Set Site)
    (keep : Point → Bool) (X Y : Site) (back : Log → Finset Ticket) (n N : ℕ)
    (J : Finset Edge) (K : ℝ≥0∞) :
    let m := data s D C c
    let V := MenuOf s D C c keep X Y back n N
    Works s (Quota.pure m) (V.bids s m J (K^6)) J D C X Y := by
  intro m V
  refine ae_of_all _ fun z i j h k t => ?_
  obtain rfl := pure_iff.mp h
  obtain rfl := pure_iff.mp k
  obtain ⟨a,l⟩ := Menu.acts t
  exact Connect.route l



structure Terms (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → ℕ) (keep : Point → Bool)
    (X Y : Site) (back : Log → Finset Ticket) (n N : ℕ) (K : ℝ≥0∞) (B δ : ℝ) : Prop where
  quota : 0 < n
  pos : 1 ≤ K
  pt : X ∈ D ∧ Y ∈ D
  cut : X ∈ C ∧ Y ∈ C
  distinct : X ≠ Y
  fee : N * (K^6 / (n:ℝ≥0∞)) ≤ ENNReal.ofReal B
  supplied : ∃ E : Set Sample, MeasurableSet E ∧ law s E ≤ ENNReal.ofReal δ ∧
    ∀ᵐ ω ∂law s, ω ∉ E →
      Covered s D C c (common D c) ω keep K ∧
      Enough s D C c keep X Y back n N (data s D C c ω)

section

variable {c : Site → ℕ} (h : Terms s D C c keep X Y back n N K B δ)
include h

theorem Terms.table :
    let m := data s D C c
    let V := MenuOf s D C c keep X Y back n N
    Balance s (Quota.pure m) (incident D) (common D c) (V.bids s m (common D c) (K^6)) B :=
  Menu.balance _ _ h.quota (common_sub ..) (location s D C c) (data_meas ..) h.fee

theorem Terms.total :
    let m := data s D C c
    let V := MenuOf s D C c keep X Y back n N
    1 ≤ (∫⁻ ω, ∑' i, ∑' j, V.bids s m (common D c) (K^6) ω i j ∂law s) + ENNReal.ofReal δ := by
  intro m V
  obtain ⟨E,mE,kE,g⟩ := h.supplied
  apply Menu.total (data_meas ..) (location s D C c) mE kE
  filter_upwards [g] with ω hω
  intro t
  exact (hω t).2.full h.quota (hω t).1 h.pos

theorem Terms.offer (hs : 0 < s) (lb : 1 ≤ B) {L : ℝ} {R : ℕ}
    (rad : ∀ e ∈ incident D, e.1 ∈ square R) (size : (D.card:ℝ) ≤ L^2)
    (cost : (2*(2*R:ℕ)+1 : ℝ)*B ≤ L) : Offer s X Y δ L :=
  Balance.offer h.table (ticket_works ..) (inner_common D c) h.pt.1 h.pt.2
    h.cut.1 h.cut.2 h.distinct hs lb h.total rad size cost

end


open Marks.Bands Marks.Bands.Cover

theorem Terms.split {m i H : ℕ} {g : ℝ} {c : Site → ℕ}
    (h : Terms s D C c keep X Y back n N K B (tolerance g))
    (hs : 0 < s) (hb : 0 ≤ B) (hg : 0 ≤ g)
    (small : covered m i D) (size : D.card ≤ H*2^(2*(m+i))) :
    ∃ Q : Type, Countable Q ∧ ∃ r A J W f u,
      Contract s m i H X Y (B * penalty i) g Q r A J W f u :=
  ⟨Log,inferInstance,_,_,_,_,_,_,ordinary_contract hs hb hg h.table
    (ticket_works ..) (inner_common D c) h.pt.1 h.pt.2 h.cut.1 h.cut.2 h.distinct
    small size h.total⟩


end Account
end Room
end Trace
end Toth
