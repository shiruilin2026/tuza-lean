import Tuza.UnsharedFailure
import Tuza.NetJoined

/-! # A sharper delegation rule at U sites using the actual ranking and matching -/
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

def uPriority (D : Finset (Edges V)) (π : Order V) : GroupLaw V :=
  fun S e f r => X.priorityRule D π S e f r ∧
    ∀ i ∈ X.outsideSites, X.entry i ∉ D → f ∈ X.entry i → X.GiantLong i f →
      C.PriorityBC S e ∧ ¬ key π f < key π e

def uPage (L : C.KLabels D) (M : ShortGrouping D L.red L.spoke) (ρ : PageDraw V) : GroupLaw V :=
  fun S e f r => bookRule L ρ S e f r ∧ S ∈ M.eligible ∅ ∧ e = L.long S ∧
    ({e,f,r} : Edges V) ∉ C.longObligations e (L.red S)

def uPair (w : JointDraw V) : GroupLaw V :=
  fun S e f r => X.uPriority D w.1 S e f r ∨ uPage L M w.2 S e f r

def uGroup (w : JointDraw V) : GroupLaw V :=
  fun S e f r => fanLaw C S e f r ∨ X.uPair L M w S e f r

def uSelected (L : C.KLabels X.shortMembers)
    (M : ShortGrouping X.shortMembers L.red L.spoke) (w : JointDraw V) : GroupLaw V :=
  fun S e f r => S ∈ X.mainGroup ∧ X.uGroup L M w S e f r

theorem u_sub (L : C.KLabels X.shortMembers)
    (M : ShortGrouping X.shortMembers L.red L.spoke)
    (H : X.Delegates X.paidSitesAll (X.uSelected L M w) i T) :
    X.Delegates X.paidSitesAll (X.selectedRule L w) i T := by
  obtain ⟨S,hs,e,f,r,J,rfl,hS,hL⟩ := H
  refine ⟨_,hs,_,_,_,J,rfl,hS,?_⟩
  exact hL.imp_right (fun hh => hh.imp And.left And.left)

theorem u_claim (L : C.KLabels X.shortMembers)
    (M : ShortGrouping X.shortMembers L.red L.spoke) {z : ℝ}
    (H : X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i z) :
    X.MarkClaim K P X.paidSitesAll (X.uSelected L M) i z := by
  obtain ⟨R,Q,A,hq,hA,hR⟩ := H
  refine ⟨R,Q,A,hq,?_,hR⟩
  intro w b σ c s T e k I hd hn hh
  rcases hA w b σ c s T e k I hd hn hh with hx|hx|⟨hf,hg⟩
  · exact .inl hx
  · exact .inr (.inl hx)
  refine .inr (.inr ⟨hf,fun ht => ⟨(hg ht).1,?_⟩⟩)
  have hz := (hg ht).2
  by_cases hN : X.Near X.paidSitesAll i T
  · rw [ite_eq_left hN] at hz ⊢
    exact hz.imp_right fun hm hu => hm (X.u_sub L M hu)
  rw [ite_eq_right hN] at hz ⊢
  exact hz

include h hi

theorem u_wins (J : C.PriorityJoin S (X.entry i) e f r) (A : X.GiantLong i f)
    (H : C.Stalled S e g (L.bids M ∅ X P S e g) π {e,f,r} r)
    (hi' : i ∈ X.outsideSites) (hout : X.entry i ∉ D) :
    C.PriorityBC S e ∧ ¬ key π f < key π e := by
  obtain ⟨y,n,s,a,j',p,b,d,t,B,U,ho,_⟩ := A
  rcases H with H|⟨u,H,_⟩|⟨E,hh⟩
  · exact False.elim (J.flip.giant_no_P h hi B U ho H)
  · exact False.elim (J.flip.giant_no_L h hi B U ho H)
  have hm : s = r → ¬C.MarkedAdditions (X.entry i) f := by
    intro _ hmark
    obtain ⟨i,hi,hm⟩ := C.inBlock t (hmark U)
    exact ho (zone_sub_extended (mem_filter.mp (C.sub hi)).1
      (show t ∈ C.zone i from by rw [zone,ite_eq_left hi];exact hm))
  have hx := J.mixed_needed h hi E B hm
  have hc := (J.long_short h hi E (B.short_spoke h.feasible)
    (ShortSpoke.of_giant_endpoint B hm)).1
  rw [←card_exteriorOptions J.left E.edge] at hc
  refine ⟨E.isBC,fun hp => ?_⟩
  exact (hh.resolve_left (by omega))
    ⟨_,mem_filter.mpr ⟨X.M_bid h P L M J hx hi' hout,hp⟩,by simp⟩

theorem u_order (a : C.scarceSites)
    (J : C.PriorityJoin a.val T (Y.first a) f r)
    (hd : ¬C.Dispensable a.val {Y.first a,f,r}) (hk : r ∉ Y.freeTests a)
    (hn : ¬Y.obligation L M ∅ X P Y.freeTests a π {Y.first a,f,r} r) :
    X.uPriority D π a.val (Y.first a) f r := by
  refine ⟨X.order_rule h hi P L M Y a J hd hk hn,?_⟩
  intro i hi' hout hf A
  have he : T = X.entry i := singleton_injective (h.feasible.owner J.right (X.entry_single i)
    (show f ∈ support {T} by simpa using J.second) (by simpa using hf))
  subst T
  have hA := ((Y.row a).stalled h hi (Y.face a) J (Y.freeTests a) _ π hn).resolve_left hd
  exact X.u_wins h hi P L M J A hA.2 hi' hout

end
end Tuza.ColorPlan.RegularIndex
