import Tuza.UnsharedRibRevision
import Tuza.DuoCrossMix

/-! # The one-base edge in a linked pair is guaranteed a priority comparison -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
open Credits (bit halfPow)
open Credits.Priority (key wins_pair)
variable (P : X.Plans) (K : C.BlockKit) {D : Finset (Edges V)} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (Y : C.ScarceTable)
    {π : Order V} {ρ : PageDraw V} {w : JointDraw V}

def duoEntry (C : ColorPlan G F) (S : Edges V) (f : Sym2 V) :=
  ∃ e ∈ S, e ≠ f ∧ Two (C.ExteriorOption e) ∧ ∃ r, C.ExteriorOption e r ∧ C.ExteriorOption f r

def dPriority (D : Finset (Edges V)) (π : Order V) : GroupLaw V :=
  fun S e f r => X.uPriority D π S e f r ∧
    ∀ i ∈ X.outsideSites, X.entry i ∉ D → f ∈ X.entry i → duoEntry C (X.entry i) f →
      ¬ key π f < key π e

def dPair (w : JointDraw V) : GroupLaw V :=
  fun S e f r => X.dPriority D w.1 S e f r ∨ uPage L M w.2 S e f r

def dGroup (w : JointDraw V) : GroupLaw V :=
  fun S e f r => fanLaw C S e f r ∨ X.dPair L M w S e f r

def dSelected (L : C.KLabels X.shortMembers)
    (M : ShortGrouping X.shortMembers L.red L.spoke) (w : JointDraw V) : GroupLaw V :=
  fun S e f r => S ∈ X.mainGroup ∧ X.dGroup L M w S e f r

theorem d_sub (L : C.KLabels X.shortMembers)
    (M : ShortGrouping X.shortMembers L.red L.spoke)
    (H : X.Delegates X.paidSitesAll (X.dSelected L M w) i T) :
    X.Delegates X.paidSitesAll (X.uSelected L M w) i T := by
  obtain ⟨S,hs,e,f,r,J,rfl,hS,hL⟩ := H
  refine ⟨_,hs,_,_,_,J,rfl,hS,?_⟩
  exact hL.imp_right (fun hh => hh.imp_left And.left)

include h hi

theorem d_wins (J : C.PriorityJoin S (X.entry i) e f r) (A : duoEntry C (X.entry i) f)
    (H : C.Stalled S e g (L.bids M ∅ X P S e g) π {e,f,r} r)
    (hi' : i ∈ X.outsideSites) (hout : X.entry i ∉ D) :
    ¬ key π f < key π e := by
  obtain ⟨m,hm,hne,ht,k,hk,hk'⟩ := A
  obtain ⟨_,_,_,_,B⟩ := linked_of_exterior hm J.second hne hk hk'
  obtain ⟨l,hl,hn⟩ := ht.avoid k
  obtain ⟨_,_,U⟩ := hl.side hm hne
  rcases H with H|⟨t,H,_⟩|⟨E,hh⟩
  · exact False.elim (B.no_P h hi J.flip H)
  · exact False.elim (B.no_L h hi J.flip H)
  obtain ⟨hx,hc⟩ := B.BC h hi J.flip U hl.1 hn.symm E
  have hlim (a b : Sym2 V) (ha : C.ExteriorOption g a) (hb : C.ExteriorOption g b)
      (hab : a ≠ b) (har : a ≠ r) (hbr : b ≠ r) : False := by
    obtain ⟨_,_,Y⟩ := ha.side E.edge E.other
    obtain ⟨_,_,Z⟩ := hb.side E.edge E.other
    exact Clashes.meet h.feasible (C.calls_free h.feasible B.side.call)
      (hc _ _ _ Y ha.1 har) (hc _ _ _ Z hb.1 hbr) (Y.apart h hi Z ha.1 hb.1 hab)
  have hno : ¬3 ≤ (C.exteriorOptions g).card := by
    intro hn'
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp hn'
    rw [mem_exteriorOptions] at ha hb hc
    by_cases h₁ : a = r
    · subst a
      exact hlim _ _ hb hc hbc hab.symm hac.symm
    by_cases h₂ : b = r
    · subst b
      exact hlim _ _ ha hc hac hab hbc.symm
    exact hlim _ _ ha hb hab h₁ h₂
  intro hp
  exact (hh.resolve_left hno)
    ⟨_,mem_filter.mpr ⟨X.M_bid h P L M J hx hi' hout,hp⟩,by simp⟩

theorem d_order (a : C.scarceSites)
    (J : C.PriorityJoin a.val T (Y.first a) f r)
    (hd : ¬C.Dispensable a.val {Y.first a,f,r}) (hk : r ∉ Y.freeTests a)
    (hn : ¬Y.obligation L M ∅ X P Y.freeTests a π {Y.first a,f,r} r) :
    X.dPriority D π a.val (Y.first a) f r := by
  refine ⟨X.u_order h hi P L M Y a J hd hk hn,?_⟩
  intro i hi' hout hf A
  have he : T = X.entry i := singleton_injective (h.feasible.owner J.right (X.entry_single i)
    (show f ∈ support {T} by simpa using J.second) (by simpa using hf))
  subst T
  have hA := ((Y.row a).stalled h hi (Y.face a) J (Y.freeTests a) _ π hn).resolve_left hd
  exact X.d_wins h hi P L M J A hA.2 hi' hout

end
end Tuza.ColorPlan.RegularIndex

