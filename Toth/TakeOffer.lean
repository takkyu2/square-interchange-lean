module

public import Toth.OuterJoin

/-! Compose the specified two passages with the switches of the marked exterior rooms, keeping the same reconstruction code. -/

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


variable {g : Garden.Gauge} {U V I₀ B₀ : Finset Site} {R N : ℕ}

open Garden


variable {R T R' T' F₀ : Log} {a b c a₃ b₃ : Point}
  {n : ℕ} {t₀ : List Site} {l₀ : List (Point × Point)}
  {K : ℝ≥0∞} {ρ : Log → ℝ≥0∞} {mask : Finset Point → Point → Bool}
  {lab : Site → Site}

variable {u₁ : PanelRead L σ s} {X₁ Y₁ Z₁ : Set Sample}


variable {P₀ : ℕ} {E : Finset Edge} {ζ η : Sample}

variable {α : Type} [Fintype α] {x₀ y₀ : α → Point} {S : Finset Site} {N₀ : Nodes α U}


open Ear KeyEdit Planar

variable {P Q P' Q' : Route} {v₀ : Site → Bool} {sw : Bool}
  {l₁ l₂ l₃ l₄ l₅ l₆ : List Point} {jobs : List (Job Point)}
  {keep : Point → Bool} {O : Type} {ok : Point → Prop} {idx : Point → O}
  {V₀ : Finset (Point ⊕ Point)} {r₀ r₁ : Point → Point ⊕ Point}

variable {H₀ : Point → Prop} {r₂ : Point → Point ⊕ Point}

variable {S : Finset Site} {V₁ : Finset Site → Site → Bool} {V₂ : Finset Site → Point → Bool}
  {y₁ y₂ : Point}

variable {V₃ : Finset Site → Site → Bool} {n₀ : ℕ}

theorem Uses.request (q : Normal s k k g.h g.m) (r : FitsGauge g s k N)
    (c₀ : FewCuts C (Scores L σ id)) (i : Starts s ω D C (owner L σ) a P)
    (j : Starts s ω D C (owner L σ) b Q) (ne : a ≠ b)
    (l : U ⊆ L.labels)
    (v : ∀ p, V₃ (hidden L σ g s ω) p = true → p ∉ hidden L σ g s ω)
    (light : Lights V₃ (hidden L σ g s ω) U)
    (w : Uses (owner L σ) (Target.mask (precinct L σ U) (owner L σ)
      (V₃ (hidden L σ g s ω))) (precinct L σ U) P Q V)
    (meet : ¬ Free (Target.affected (precinct L σ U) (owner L σ)) Q.letters)
    (h : SafeArea L σ g s N J V ω)
    (t : (innerExits D C (gates s ω (precinct L σ U) C)).card ≤ d)
    (u : Supplies α L σ g s C U P Q sw Y₁ ω) :
    Wants α L σ g s C U {η | Closing L σ g s C J U d (visible (owner L σ) V₃) a b Y₁ η} ω := by
  let lab := owner L σ
  let A := precinct L σ U
  let H := Target.affected A lab
  have inv := Target.hidden A lab (V₃ (hidden L σ g s ω))
  obtain ⟨p',q',x,y,f,e,_,_,jobs,g₀,ip,iq,sp,par,bill,seq,restore⟩ :=
    w.restore i.2.1 j.2.1 (i.ne j ne) inv meet
      (fun _ m => inner_member whole_precinct (i.read _ m))
  obtain ⟨X,Y,w₀,req,sub,out⟩ := u _ _ _ _ _ _ ip iq
  refine ⟨X,Y,w₀,req,sub,?_⟩
  intro η key
  obtain ⟨join,pay⟩ := out _ key
  let R := recordsAt L σ s C η
  let F := mapOf D C R
  let outF := overlay H F g₀
  have ready := ready_parents v h i join.visible join.outer sp ip.sub.1 par
  have access := ready.access q r c₀ rfl
  have off (x : Point) (t : SiteOf jobs x) : ¬H x := sp.touch inv t
  have valid (z) (a : SiteOf jobs z) : z ∈ keys R := by
    apply (join.exterior.key (mt (affected_iff l).mpr (off _ a))).mpr
    exact source_mem.mpr (i.read _ (ip.sub.1.subset (sp.loc a)))
  have mayUse (z) (a : SiteOf jobs z) := access _ (valid z a) (par ▸ parent_loc sp a)
  have ext (z) (h : ¬H z) : F z = routes s ω D C lab z := by
    refine (join.exterior.map (mt (affected_iff l).mpr h) D C).trans ?_
    exact congrFun (read_map ..) z
  have sa : SeriesOf (unit lab) jobs F outF := seq.overlayed off F ext
  have pa := paths_pair i j ip iq join.done
  let keep := visible lab V₃ (hidden L σ g s η)
  have see (z) (t : unit lab z = unit lab x) : keep z = true := by
    unfold keep visible lit
    rw [join.visible,t]
    exact light.1 _ (affected_le ip.atHead)
  have dim (z) (h : ¬H z) : keep z = lit (unit lab)
      (Target.mask A lab (V₃ (hidden L σ g s ω))) z := by
    unfold keep visible lit
    rw [join.visible,light.2 _ (mt (affected_iff l).mpr h)]
    exact (ite_eq_right h).symm
  obtain ⟨ends,parts,code⟩ := restore keep outF sw see dim (fun _ b => ite_eq_right b) (pa.write g₀)
  refine ⟨jobs,outF,bill.trans t,fun z a => ⟨valid _ a,(mayUse _ a).1⟩,sa,?_,?_⟩
  · refine ⟨fun _ h => ite_eq_left h,?_⟩
    have b₀ := code _ _ _ (positions lab (g.m+1) (keys R)) (fun z a =>
      ⟨valid _ a,(mayUse _ a).2.trans (Nat.le_succ _)⟩)
    rw [i.2.2,j.2.2] at b₀
    unfold outerCode
    rw [open_entry join t]
    obtain ⟨c,g⟩ := b₀
    exact ⟨c,_,g,ext⟩
  intro ξ z m k
  refine pay ξ ?_ (fun _ h₀ => by rw [k];exact ite_eq_left h₀) (by rw [k];exact parts)
  refine ⟨z,m,by rw [k];exact ends,?_⟩
  intro a s
  rw [k]
  exact unselected sa fun y => s (ip.sub.1.subset (sp.loc y))

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
