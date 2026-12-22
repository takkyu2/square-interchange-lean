module

public import Toth.Target
public import Toth.Overlay

/-! The exterior reset may precede all ordinary switches, using only a bounded number of marked departures. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

namespace Target

open Wiring Wiring.Ear

variable {I O : Type*} {s : ℝ} {D A M : Finset Site} {C : Set Site} {ω ξ : Sample}
  {c : Site → I} {v : I → Bool} {P Q : Route} {a b p q x y : Point}
  {l m r w t : List Point} {ok : Point → Prop} {index : Point → O}
  {h : Point ⊕ Point} {swap : Bool}


variable {e : List Point}

def Unchanged (s : ℝ) (ω ξ : Sample) (D A : Finset Site) (C : Set Site) (c : Site → I) :=
  (∀ x, ¬affected A c x → routes s ξ D C c x = routes s ω D C c x) ∧
  ∀ x, ¬affected A c x → (feed s ξ D C c x ↔ feed s ω D C c x)

theorem remains (k : Cue.Silent s A ω ξ) (D : Finset Site) (C : Set Site) (c : Site → I) :
    Unchanged s ω ξ D A C c := by
  have z (x) (u : ¬affected A c x) : feed s ξ D C c x ↔ feed s ω D C c x :=
    (k.port_eq (.inr (disjoint D u)) x C).symm
  refine ⟨?_,z⟩
  intro x u
  unfold routes
  congr 1
  by_cases b : feed s ω D C c x
  · exact (port.end_iff ((z _ u).mpr b)).mpr
      ⟨k.trip (disjoint D u) (port.destination b).2 b,port.stop b⟩
  have a := mt (z _ u).mp b
  unfold feed at a b
  simp only [dest,dite_eq_right a,dite_eq_right b]

def mask (A : Finset Site) (c : Site → I) (v : I → Bool) (i : I) :=
  if i ∈ A.image c then false else v i

theorem hidden (A : Finset Site) (c : Site → I) (v : I → Bool) :
    Invisible (unit c) (mask A c v) (affected A c) :=
  fun _ a => ite_eq_left a

def OnKeys (s : ℝ) (ω : Sample) (D : Finset Site) (C : Set Site)
    (c : Site → I) (v : I → Bool) (J : List (Job Point)) :=
  ∀ x, SiteOf J x → feed s ω D C c x ∧ v (unit c x) = true

theorem on_keys {J : List (Job Point)} (g : Starts s ω D C c a P)
    (u : l.Sublist P.letters) (k : Spine (unit c) v (affected A c) l w m J) :
    OnKeys s ω D C c v J := by
  intro x t
  refine ⟨g.read _ (u.subset (k.loc t)),?_⟩
  obtain ⟨j,i,rfl|rfl⟩ := t
  · exact (k.jobs i).1.1
  exact (k.jobs i).1.2.1 ▸ (k.jobs i).1.1

theorem outside (f : Starts s ω D C c a P) (g : Starts s ω D C c b Q)
    (ne : a ≠ b) (u : Whole D A c)
    (z : Thin (unit c) v P.letters e)
    (miss : ¬ Contact (unit c) (P.letters.filter (lit (unit c) v)) (Q.letters.filter (lit (unit c) v)))
    (p₀ : ¬Free (affected A c) e) (q₀ : ¬Free (affected A c) Q.letters)
    (k : Positions (unit c) ok index) (d : ∀ x, feed s ω D C c x → ¬affected A c x → v (unit c x) = true → ok x)
    (sw : Bool) :
    ∃ (X Y : Bool → Point) (J : List (Job Point)), Cue.Requests s ω A C X Y ∧
    J.length ≤ (outlets s ω A D C).card ∧
    ∀ ξ M n, Cue.Met s ω ξ A M C X Y n → Visits s ξ A C (X true) (X false).1 →
      OnKeys s ξ D C c (mask A c v) J ∧
      ∀ keep : Point → Bool, (∀ z, unit c z = unit c (X false) → keep z = true) →
      (∀ z, ¬affected A c z → keep z = v (unit c z)) →
      ∃ g, SeriesOf (unit c) J (routes s ξ D C c) g ∧ Ends g P Q sw ∧
      ∃ code : ↥(outlets s ω A D C) → Option O, Coded (unit c) keep (affected A c)
        (.inl a) (.inl b) ok index code (routes s ω D C c) g := by
  have h := hidden A c v
  have select := z.select h (fun _ b => ite_eq_right b) p₀ (mt z.compare.mpr miss)
  obtain ⟨l,m,x,y,r,t,w,l',J,g',ip,iq,sp,fee,seq,_,c₀⟩ :=
    replaceable f.2.1 g.2.1 (f.ne g ne) select h (closed A c) q₀ k
      (fun x l a => by
        have r : unit c x ∉ A.image c := fun r => Bool.false_ne_true ((h x r).symm.trans a)
        exact d _ (f.read _ l) r ((ite_eq_right r).symm.trans a))
      (fun _ l => bounds u (f.read _ l))
  refine ⟨_,_,_,requested u f g ne ip iq sw,fee,?_⟩
  intro ξ M n b₁ b₂
  have a := remains b₁.silent D C c
  have i (z) (w : SiteOf J z) := sp.touch h w
  have j := on_keys f ip.sub.1 sp
  have r' := seq.overlayed i _ a.1
  have pa := paired u f g ip iq b₁ b₂
  refine ⟨fun _ e => ⟨(a.2 _ (i _ e)).mpr (j _ e).1,(j _ e).2⟩,?_⟩
  intro keep see dim
  have x₀ := c₀ keep _ sw see (fun z h => (dim _ h).trans (ite_eq_right h).symm)
    (fun _ h => ite_eq_right h) (pa.write g')
  rw [f.2.2,g.2.2] at x₀
  exact ⟨_,r',x₀⟩

end Target
end Room
end Trace
end Toth
