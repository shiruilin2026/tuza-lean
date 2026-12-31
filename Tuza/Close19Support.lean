import Tuza.Close19Counts
import Tuza.Close18Sibling

/-! # The other basic contact at C4 is separately protected by outside claims

A C4 contact cannot meet a long M designation. The rule therefore
requires all its opposite ordinary claims to protect it on heads.
A released-base ticket cannot discharge this basic contact.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)





open Tuza.Requests
variable (X : C.RegularIndex) (Y : C.ScarceTable) {a : C.scarceSites}

include h hi

theorem large_partner19 (hc : Y.rate a = .C4) (J : C.PriorityJoin a.val T e f r) :
    ¬ C.Dispensable T {e,f,r} ∧ C.FanPriority a.val e ∧ ¬C.AtM T f := by
  have he : e = Y.first a := by
    by_contra hn
    exact (Y.face a).blank e J.first hn r (J.basic h.feasible)
  subst e
  have hr := Y.row a
  rw [hc] at hr
  obtain ⟨hg,hm⟩ := hr
  have ht : Two (C.ExteriorOption (Y.second a)) := by
    simpa only [Two,one_lt_card_iff,mem_exteriorOptions] using
      (show 1 < (C.exteriorOptions (Y.second a)).card from by omega)
  have hb : C.PriorityBC a.val (Y.first a) :=
    ⟨(Y.face a).blank,Y.second a,(Y.face a).second,(Y.face a).fg.symm,ht⟩
  refine ⟨hb.guard h hi (J.common h.feasible) J.outer,(Y.face a).many_priority (by omega),?_⟩
  rintro ⟨_,_,_,_,B⟩
  obtain ⟨u,v,w,hu,hv,hw,h₁,h₂,h₃⟩ := two_lt_card_iff.mp
    (show 2 < (C.exteriorOptions (Y.second a)).card from by omega)
  exact J.M_no_three h hi B hb.empty (Y.face a).second (Y.face a).fg.symm
    ⟨u,v,w,(mem_exteriorOptions.mp hu).2,(mem_exteriorOptions.mp hv).2,
      (mem_exteriorOptions.mp hw).2,h₁,h₂,h₃⟩

theorem large_delegates19 (hc : Y.rate a = .C4)
    (J : C.PriorityJoin a.val (X.entry i) e f r)
    (L : C.KLabels X.shortMembers) (w : JointDraw V) :
    X.Delegates X.paidSitesAll (X.selectedRule L w) i {e,f,r} := by
  have hs : a.val ∈ X.mainGroup := mem_union_right _ (mem_union_left _ a.property)
  obtain ⟨_,hF,hm⟩ := large_partner19 h hi Y hc J
  refine ⟨_,mem_union_left _ hs,e,f,r,J,rfl,hs,.inr (.inl ⟨a.property,hF,?_⟩)⟩
  intro j _ _ hf M
  obtain rfl := X.away h J.second hf
  exact (hm M).elim

variable {K : C.BlockKit} {L : C.KLabels X.shortMembers} {w : JointDraw V}
    {R : C.TicketSite (X.entry i)} {Q : X.Orders} {A : Draw (ContactIndex V) → C.MarkBuy}

variable {D : Finset (Edges V)}

theorem claim_at_large19 (hD : X.paidSitesAll ⊆ D) (hc : Y.rate a = .C4)
    (J : C.PriorityJoin a.val (X.entry i) e f r)
    (H : X.ClaimDraw K D (X.selectedRule L w) i R Q A)
    (s : Draw (ContactIndex V)) (σ : C.B → Fin 3) (c : V → Bool)
    (hn : ¬K.secured true σ c {e,f,r}) : ¬Disjoint {e,f,r} (A s true σ c) := by
  intro hd
  have I := partner J h.feasible
  rcases H true σ c s _ _ _ I (large_partner19 h hi Y hc J).1 hn hd with
    ⟨hh,_⟩|⟨j,hj,_⟩|⟨_,hc'⟩
  · contradiction
  · exact RestrictedPair.not_light h J _ hj.symm
  obtain ⟨j,hj,he⟩ := mem_image.mp (X.scarce_sub a.property)
  have ht := X.no_partner_regular h I (X.further_outside hj)
    (fun hji => (J.common h.feasible).ne (he.symm.trans (congrArg X.entry hji)))
    (not_disjoint_iff.mpr ⟨_,by simp,he.symm ▸ J.first⟩)
  obtain ⟨u,hu,hd'⟩ := X.large_delegates19 h hi Y hc J L w
  have hdel : X.Delegates D (X.selectedRule L w) i {e,f,r} := ⟨u,hD hu,hd'⟩
  have hh := (hc' ht).2
  rw [ite_eq_left (X.delegate_near h _ _ hdel)] at hh
  exact hh.resolve_left (Ne.symm Bool.false_ne_true) hdel

theorem second_duty19 (hD : X.paidSitesAll ⊆ D)
    (R : ∀ i, C.TicketSite (X.entry i)) (Q : Fin (singleCount F) → X.Orders)
    (B : Fin (singleCount F) → Draw (ContactIndex V) → C.MarkBuy)
    (H : ∀ i ∈ X.outsiders D, X.ClaimDraw K D (X.selectedRule L w) i (R i) (Q i) (B i))
    (s : Draw (ContactIndex V)) (k : X.Stubs (X.outsiders D) R)
    (Z : C.Short19Request) (hc : Y.rate Z.dest = .C4) :
    RestrictedPair.SecondDuty K (X.packDraw D B s) (X.stub (X.outsiders D) R k) Z := by
  intro T ht hu r J _ σ c hn hd
  have he : T = X.entry k.1 := by
    have he := h.feasible.owner ht (R k.1).single
      (show (X.stub (X.outsiders D) R k).demand ∈ support {T} by simpa using hu)
      (show (X.stub (X.outsiders D) R k).demand ∈ support {X.entry k.1} by
        simpa [stub] using (R k.1).demand k.2)
    simpa using he
  subst T
  exact X.claim_at_large19 h hi Y hD hc J (H _ k.1.property) s σ c hn (hd.mono_right
    (subset_biUnion_of_mem (fun j : X.outsiders D => B j s true σ c) (mem_univ k.1)))

end
end Tuza.ColorPlan.RegularIndex

