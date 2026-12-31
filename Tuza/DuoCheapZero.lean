import Tuza.ProviderCases
/-! # Two exterior options concentrated on one short demand -/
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

variable {s : Sym2 V} (hi' : i ∈ X.outsiders X.paidSitesAll)
    (A : C.ShortDuo (X.entry i) e f g r s)
    (hx : i ∉ X.matchedSites) (he : (C.exteriorBases e).card = 2)
include h hi hi' A hx he

theorem duo_reserve_draw (J : C.PriorityJoin S (X.entry i) l f k)
    (H : X.Delegates X.paidSitesAll (X.reserveSelected L M w) i {l,f,k}) :
    (S ∈ C.scarceSites ∧ ¬ key w.1 f < key w.1 l) ∨
      uPage L M w.2 S l f k := by
  obtain ⟨U,_,l',y,k',J',ht,_,hL⟩ := H
  obtain rfl := X.join_right h J' J.second (by rw [← ht]; simp)
  obtain ⟨rfl,rfl⟩ := X.join_owner h J J' ht
  obtain rfl := (J.fixed_contact h J').2
  rcases hL with hY|hp|hb
  · exact (A.shared_noY_right h hi he.ge J.flip hY).elim
  · obtain ⟨hj,hout⟩ := mem_filter.mp hi'
    exact .inl ⟨hp.1.1.1.1,hp.2 i (X.further_outside hj)
      (fun hh => hout (mem_union_left _ (mem_union_right _ (mem_union_right _ hh)))) J.second hx e A.left A.ef he.ge⟩
  exact .inr hb

theorem duo_reserve_half (ht : T ∈ C.basicTriangles f) :
    X.OpenHalf X.paidSitesAll (X.reserveSelected L M) i T := by
  by_cases hd : ∃ w, X.Delegates X.paidSitesAll (X.reserveSelected L M w) i T
  case neg =>
    push Not at hd
    simp [OpenHalf,hd,bit]
    norm_num
  obtain ⟨w,S,_,l,y,k,J,rfl,_⟩ := hd
  have hfm : f ∈ X.entry i := A.right
  have heq : f = y := by
    obtain ⟨_,_,_,_,_,heq⟩ := C.mem_basicTriangles.mp ht
    exact X.join_right h J hfm (by rw [heq];simp)
  subst y
  have step (p : JointDraw V → Prop) (hp : (𝔼 w, bit (p w)) = 1/2)
      (hh : ∀ w, p w → ¬X.Delegates X.paidSitesAll (X.reserveSelected L M w) i {l,f,k}) :
      X.OpenHalf X.paidSitesAll (X.reserveSelected L M) i {l,f,k} := by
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
    rcases X.duo_reserve_draw h hi L M hi' A hx he J hq with hp|⟨⟨_,_,j',hj',ha',hh⟩,_⟩
    · exact (mem_sdiff.mp hS).2 hp.1
    have he := h.feasible.owner (mem_sdiff.mp (mem_filter.mp B.book).1).1
      (mem_sdiff.mp (mem_filter.mp hj').1).1 B.spoke ha'
    exact hw (he.symm ▸ hh)
  have hef : f ≠ l := fun he => disjoint_left.mp ((J.common h.feasible).separate h.feasible)
    J.first (he ▸ J.second)
  refine step (fun w => key w.1 f < key w.1 l) ?_ ?_
  · rw [mean_first (fun π => bit (key π f < key π l))]
    exact wins_pair hef
  intro w hw hq
  have hp := (X.duo_reserve_draw h hi L M hi' A hx he J hq).resolve_right fun H => hS H.1.1
  exact hp.2 hw



theorem duo_cheap_concentrated (K : C.BlockKit) (P : X.Plans)
    (hg : C.fullTriangles g = ∅) (hf : (C.exteriorBases f).card = 0) :
    X.MarkClaim K P X.paidSitesAll (X.reserveSelected L M) i (169/2) := by
  obtain ⟨_,B⟩ := A.second.basic.primary
  have hh := he
  rw [← card_exteriorOptions A.single A.left] at hh
  have hS : C.OnlySingles (X.entry i) f := fun _ ht => A.two_single h (option_two hh.ge) ht
  have hn := hS.free h.feasible A.single A.right
  have hc := X.basic_guarded h (i := i) rfl A.right
    (fun _ _ _ => A.guard h hi (option_two hh.ge))
  have hb := X.head_bill h hi K P _ _ B.basic A.right (hS _ B.basic)
    (hc _ B.basic) (X.duo_reserve_half h hi L M hi' A hx he B.basic)
  exact X.duo_finish_at K P _ _ (A.one_lit h K hg B hn (z := 21/2)
    (by rw [hf,he]; decide +kernel)) hb (by norm_num)

end
end Tuza.ColorPlan.RegularIndex
