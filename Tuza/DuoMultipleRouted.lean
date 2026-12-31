import Tuza.DuoRoutedPrice
import Tuza.DuoMultipleHalf

/-! # Priority comparisons on the long demand of a multiple-addition site -/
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
variable (L : C.KLabels X.shortMembers) (M : ShortGrouping X.shortMembers L.red L.spoke)
    {π : Order V} {ρ : PageDraw V} {w : JointDraw V}
    {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)}

variable (hi' : i ∈ X.outsiders X.paidSitesAll)
    {u v x : V}
    (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hx : (C.exteriorBases s(v,x)).card = 1) (hy : (C.exteriorBases s(u,x)).card = 2)
include h hi hi' he A hx hy

omit hi' in
theorem multiple_d_entry : duoEntry C (X.entry i) s(v,x) := by
  rw [he]
  obtain ⟨hf,hg,hd⟩ := A.arms h
  rw [←card_exteriorOptions A.single hf] at hx
  rw [←card_exteriorOptions A.single hg] at hy
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (C.exteriorOptions s(v,x)).card by omega)
  exact ⟨_,hg,hd,option_two hy.ge,k,mem_exteriorOptions.mp (A.shared_options h hi hk),
    mem_exteriorOptions.mp hk⟩

theorem multiple_d_draw (J : C.PriorityJoin S (X.entry i) l s(v,x) k)
    (H : X.Delegates X.paidSitesAll (X.dSelected L M w) i {l,s(v,x),k}) :
    (S ∈ C.scarceSites ∧ ¬ key w.1 s(v,x) < key w.1 l) ∨
      uPage L M w.2 S l s(v,x) k := by
  obtain ⟨U,_,l',y,k',J',ht,_,hL⟩ := H
  obtain rfl := X.join_right h J' J.second (by rw [← ht]; simp)
  obtain ⟨rfl,rfl⟩ := X.join_owner h J J' ht
  obtain rfl := (J.fixed_contact h J').2
  rcases hL with hY|hp|hb
  · obtain ⟨hf,hg,hd⟩ := A.arms h
    have hh := ((hY.restrictions h hi J).2.2.1 s(u,x) (he.symm ▸ hg) hd).1
    have := A.bases
    omega
  · obtain ⟨hj,hout⟩ := mem_filter.mp hi'
    exact .inl ⟨hp.1.1.1,hp.2 i (X.further_outside hj)
      (fun hh => hout (mem_union_left _ (mem_union_right _ (mem_union_right _ hh)))) J.second (X.multiple_d_entry h hi he A hx hy)⟩
  exact .inr hb

theorem multiple_d_half (ht : T ∈ C.basicTriangles s(v,x)) :
    X.OpenHalf X.paidSitesAll (X.dSelected L M) i T := by
  by_cases hd : ∃ w, X.Delegates X.paidSitesAll (X.dSelected L M w) i T
  case neg =>
    push Not at hd
    simp [OpenHalf,hd,bit]
    norm_num
  obtain ⟨w,S,_,l,y,k,J,rfl,_⟩ := hd
  have hfm : s(v,x) ∈ X.entry i := he.symm ▸ (A.arms h).1
  have heq : s(v,x) = y := by
    obtain ⟨_,_,_,_,_,heq⟩ := C.mem_basicTriangles.mp ht
    exact X.join_right h J hfm (by rw [heq];simp)
  subst y
  have step (p : JointDraw V → Prop) (hp : (𝔼 w, bit (p w)) = 1/2)
      (hh : ∀ w, p w → ¬X.Delegates X.paidSitesAll (X.dSelected L M w) i {l,s(v,x),k}) :
      X.OpenHalf X.paidSitesAll (X.dSelected L M) i {l,s(v,x),k} := by
    rw [OpenHalf,← hp]
    refine expect_le_expect fun w _ => ?_
    by_cases hw : p w
    · simp [hw,hh w hw]
    simp [bit,hw]
    split <;> norm_num
  by_cases hS : S ∈ X.shortMembers
  · obtain ⟨m,j,B⟩ := L.valid _ hS
    refine step (fun w => ¬shortPage j (L.spoke S) w.2) ?_ ?_
    · rw [mean_second (fun ρ => bit (¬shortPage j (L.spoke S) ρ))]
      have hh : (𝔼 ρ, bit (shortPage j (L.spoke S) ρ)) = 1/2 :=
        B.toShortSpoke.selected_half
      simp only [bit_inverse,expect_sub_distrib,Fintype.expect_const,hh]
      norm_num
    intro w hw hq
    rcases X.multiple_d_draw h hi L M hi' he A hx hy J hq with hp|⟨⟨_,_,j',hj',ha',hh⟩,_⟩
    · exact (mem_sdiff.mp hS).2 hp.1
    have he := h.feasible.owner (mem_sdiff.mp (mem_filter.mp B.book).1).1
      (mem_sdiff.mp (mem_filter.mp hj').1).1 B.spoke ha'
    exact hw (he.symm ▸ hh)
  have hef : s(v,x) ≠ l := fun he => disjoint_left.mp ((J.common h.feasible).separate h.feasible)
    J.first (he ▸ J.second)
  refine step (fun w => key w.1 s(v,x) < key w.1 l) ?_ ?_
  · rw [mean_first (fun π => bit (key π s(v,x) < key π l))]
    exact wins_pair hef
  intro w hw hq
  have hp := (X.multiple_d_draw h hi L M hi' he A hx hy J hq).resolve_right fun H => hS H.1.1
  exact hp.2 hw


theorem multiple_routed (K : C.BlockKit) (P : X.Plans)
    (hg : C.fullTriangles s(u,v) = ∅) :
    X.MarkClaim K P X.paidSitesAll (X.dSelected L M) i (379/4) ∧
    (∀ N : Contract C, (∀ w s b c T, ¬ N i w s b c T) →
       X.NetClaim K P X.paidSitesAll (X.dSelected L M) N i 94) ∧
    X.SharedClaim K P X.paidSitesAll (X.dSelected L M) (releasedEdges C) i 58 :=
  X.open_long_prices h hi K P _ _ he A hg hx hy
    (fun _ => X.multiple_d_half h hi L M hi' he A hx hy)

end
end Tuza.ColorPlan.RegularIndex
