module

public import Toth.Signals

/-! A linear bound on all walls from the rectangular convexity of each room on coordinate lines. -/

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


variable {d : Dir} {u' : Edge}

def outDir (A : Finset Site) (e : Edge) : Dir := (decide (e.1 ∈ A),e.2)

theorem line_eq (A : Finset Site) (e : Edge) : leg (dst A e) (outDir A e) = e := by
  by_cases h : e.1 ∈ A <;> simp [leg,dst,outDir,h,tip]

theorem across_edge (A : Finset Site) (e : Edge) :
    Toth.move (dst A e) (outDir A e) = src A e := by
  by_cases h : e.1 ∈ A <;> simp [Toth.move,dst,src,outDir,h,tip]

theorem inward (v : x ∈ room L σ p) (u : y ∈ room L σ p)
    (l : Trace.along d x = Trace.along d y) (a : coord d x < coord d y) :
    Toth.move x d ∈ room L σ p := by
  have w : Between x (Toth.move x d) (L.anchor p) ∨ Between y (Toth.move x d) (L.anchor p) := by
    rcases d with ⟨_|_,_|_⟩ <;>
      simp [coord,Trace.along,axis,Toth.move,step,Between] at l a ⊢ <;> omega
  exact w.elim (star v) (star u)

def seamCode (A : Finset Site) (x : Site) (e : Edge) : Dir × ℤ :=
  (outDir A e,Trace.along (outDir A e) (dst A e - x))

theorem seam_inj (L : Lattice k D) (σ : Site → Fin (k+1)) (p : Site) :
    InjOn (seamCode (room L σ p) (L.anchor p)) (walls (room L σ p)) := by
  let A := room L σ p
  intro e h f w j
  obtain ⟨b,b'⟩ := Prod.mk.inj j
  change outDir A e = outDir A f at b
  change Trace.along (outDir A e) (dst A e - L.anchor p) =
    Trace.along (outDir A f) (dst A f - L.anchor p) at b'
  rw [b] at b'
  have z : Trace.along (outDir A f) (dst A e) = Trace.along (outDir A f) (dst A f) := by
    cases g : (outDir A f).2 <;> simpa [Trace.along,axis,g] using b'
  have a : door A e := (Finset.mem_filter.mp h).2
  have c : door A f := (Finset.mem_filter.mp w).2
  rcases lt_trichotomy (coord (outDir A f) (dst A e)) (coord (outDir A f) (dst A f)) with q|q|q
  · have m := inward (L := L) (σ := σ) (p := p) a.2 c.2 z q
    rw [← b,across_edge] at m
    exact (a.1 m).elim
  · have m : dst A e = dst A f := by
      calc
        _ = _ := (decompose (outDir A f) (dst A e)).symm
        _ = _ := by rw [z,q,decompose]
    exact (line_eq A e).symm.trans (by rw [b,m,line_eq])
  have m := inward (L := L) (σ := σ) (p := p) c.2 a.2 z.symm q
  rw [across_edge] at m
  exact (c.1 m).elim

theorem wall_size (L : Lattice k D) (σ : Site → Fin (k+1)) (p : Site) :
    (walls (room L σ p)).card ≤ 4*(28*k+1) := by
  let A := room L σ p
  let r := (14*k:ℕ)
  refine le_trans (b := ((Finset.univ : Finset Dir) ×ˢ Finset.Icc (-(r:ℤ)) r).card)
    (Finset.card_le_card_of_injOn _ ?_ (seam_inj L σ p)) ?_
  · intro e a
    have d : door A e := (Finset.mem_filter.mp a).2
    have t := held_radius (L := L) (σ := σ) (p := p) d.2
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _,along_mem ?_ _⟩
    unfold rad Budgeting.separation at t
    simp only [r,square,Finset.mem_product,Finset.mem_Icc,Prod.fst_sub,Prod.snd_sub]
    unfold A at t
    omega
  rw [Finset.card_product,show (Finset.univ : Finset Dir).card = 4 by decide,Int.card_Icc]
  unfold r
  omega
end Layout
end Renewal
end Account
end Room
end Trace
end Toth
