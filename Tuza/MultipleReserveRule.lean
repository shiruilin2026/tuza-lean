import Tuza.MultipleReserveRoutes

/-! # Comparisons for long-demand contacts without a matched reserve -/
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

def reservePriority (D : Finset (Edges V)) (π : Order V) : GroupLaw V :=
  fun S e f r => X.dPriority D π S e f r ∧
    ∀ i ∈ X.outsideSites, X.entry i ∉ D → f ∈ X.entry i → i ∉ X.matchedSites →
      ∀ k ∈ X.entry i, k ≠ f → 2 ≤ (C.exteriorBases k).card → ¬key π f < key π e

def reservePair (w : JointDraw V) : GroupLaw V :=
  fun S e f r => X.reservePriority D w.1 S e f r ∨ uPage L M w.2 S e f r

def reserveGroup (w : JointDraw V) : GroupLaw V :=
  fun S e f r => fanLaw C S e f r ∨ X.reservePair L M w S e f r

def reserveSelected (L : C.KLabels X.shortMembers)
    (M : ShortGrouping X.shortMembers L.red L.spoke) (w : JointDraw V) : GroupLaw V :=
  fun S e f r => S ∈ X.mainGroup ∧ X.reserveGroup L M w S e f r

theorem reserve_sub (L : C.KLabels X.shortMembers)
    (M : ShortGrouping X.shortMembers L.red L.spoke)
    (H : X.Delegates X.paidSitesAll (X.reserveSelected L M w) i T) :
    X.Delegates X.paidSitesAll (X.dSelected L M w) i T := by
  obtain ⟨S,hs,e,f,r,J,rfl,hS,hL⟩ := H
  refine ⟨_,hs,_,_,_,J,rfl,hS,?_⟩
  exact hL.imp_right (fun hh => hh.imp_left And.left)

include h hi

theorem reserve_wins (J : C.PriorityJoin S (X.entry i) e f r)
    (hs : S ∈ C.scarceSites) (hp : C.FanPriority S e)
    (hn : i ∉ X.matchedSites) (hk : k ∈ X.entry i) (hkf : k ≠ f)
    (hc : 2 ≤ (C.exteriorBases k).card)
    (H : C.Stalled S e g (L.bids M ∅ X P S e g) π {e,f,r} r)
    (hi' : i ∈ X.outsideSites) (hout : X.entry i ∉ D) :
    ¬ key π f < key π e := by
  rw [←card_exteriorOptions J.right hk] at hc
  have hr : C.ExteriorOption k r := by
    obtain ⟨t,t',ht,ht',htn⟩ := option_two hc
    obtain ⟨_,_,A⟩ := ht.side hk hkf
    obtain ⟨_,_,U⟩ := ht'.side hk hkf
    by_contra hnt
    have hrt : t ≠ r := fun h => hnt (h ▸ ht)
    have hr't : t' ≠ r := fun h => hnt (h ▸ ht')
    obtain ⟨j,hj⟩ := (X.mem S).mp J.left
    apply hn
    refine mem_filter.mpr ⟨mem_univ _,j,?_⟩
    rw [hj]
    have W := J.flip
    generalize hz : X.entry i = R at A U W ⊢
    obtain ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,hw⟩ := W.shape h.feasible
    exact GuardLink.reserve_priority h hi W hw hs A U ht.1 hrt ht'.1 hr't htn hp
  obtain ⟨t,ht,htr⟩ := (option_two hc).avoid r
  rcases H with H|⟨s,H,_⟩|⟨E,hh⟩
  · exact (J.reserve_no_P h hi hk hkf hr ht htr H).elim
  · exact (htr (J.force_L_red h hi H hk hkf ht)).elim
  obtain ⟨hx,hc'⟩ := J.reserve_BC h hi hk hkf hr ht htr hs E
  intro hlt
  exact (hh.resolve_left (by omega))
    ⟨_,mem_filter.mpr ⟨X.M_bid h P L M J hx hi' hout,hlt⟩,by simp⟩

theorem reserve_order (a : C.scarceSites)
    (J : C.PriorityJoin a.val T (Y.first a) f r)
    (hd : ¬C.Dispensable a.val {Y.first a,f,r}) (hk : r ∉ Y.freeTests a)
    (hn : ¬Y.obligation L M ∅ X P Y.freeTests a π {Y.first a,f,r} r) :
    X.reservePriority D π a.val (Y.first a) f r := by
  refine ⟨X.d_order h hi P L M Y a J hd hk hn,?_⟩
  intro i hi' hout hf hn' k hk' hkf hc
  have he : T = X.entry i := singleton_injective (h.feasible.owner J.right (X.entry_single i)
    (show f ∈ support {T} by simpa using J.second) (by simpa using hf))
  subst T
  have hA := ((Y.row a).stalled h hi (Y.face a) J (Y.freeTests a) _ π hn).resolve_left hd
  exact X.reserve_wins h hi P L M J a.property (Y.omitted_priority h a J hk) hn' hk' hkf hc hA.2 hi' hout

end
end Tuza.ColorPlan.RegularIndex


