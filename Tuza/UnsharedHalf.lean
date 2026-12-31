import Tuza.UnsharedLaw

/-! # Every actual U referral is available with probability at least one half -/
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

def uBills (i : Fin (singleCount F)) (f : Sym2 V) :=
  (C.basicTriangles f).filter fun T => ¬ C.Dispensable (X.entry i) T ∧
    ¬ X.ToRegular i T ∧ ∃ w, X.Delegates X.paidSitesAll (X.uSelected L M w) i T

variable (hi' : i ∈ X.outsiders X.paidSitesAll) (A : X.GiantLong i f)
include h hi A hi'

theorem u_draw (J : C.PriorityJoin S (X.entry i) l f k)
    (H : X.Delegates X.paidSitesAll (X.uSelected L M w) i {l,f,k}) :
    (S ∈ C.scarceSites ∧ C.PriorityBC S l ∧ ¬ key w.1 f < key w.1 l) ∨
      uPage L M w.2 S l f k := by
  obtain ⟨U,_,l',y,k',J',ht,_,hL⟩ := H
  obtain rfl := X.join_right h J' J.second (by rw [← ht]; simp)
  obtain ⟨rfl,rfl⟩ := X.join_owner h J J' ht
  obtain rfl := (J.fixed_contact h J').2
  rcases hL with hY|hp|hb
  · obtain ⟨_,_,_,_,_,_,_,_,_,E,_⟩ := A
    exact False.elim (J.flip.giant_no_Y h hi E hY)
  · obtain ⟨hj,hout⟩ := mem_filter.mp hi'
    exact .inl ⟨hp.1.1,hp.2 i (X.further_outside hj)
      (fun hh => hout (mem_union_left _ (mem_union_right _ (mem_union_right _ hh)))) J.second A⟩
  exact .inr hb

theorem u_half (ht : T ∈ C.basicTriangles f) :
    X.OpenHalf X.paidSitesAll (X.uSelected L M) i T := by
  by_cases hd : ∃ w, X.Delegates X.paidSitesAll (X.uSelected L M w) i T
  case neg =>
    push Not at hd
    simp [OpenHalf,hd,bit]
    norm_num
  obtain ⟨w,S,_,l,y,k,J,rfl,_⟩ := hd
  have hf : f ∈ X.entry i := by
    obtain ⟨_,_,_,_,_,_,_,_,_,E,_⟩ := A
    exact E.first
  have heq : f = y := by
    obtain ⟨_,_,_,_,_,heq⟩ := C.mem_basicTriangles.mp ht
    exact X.join_right h J hf (by rw [heq];simp)
  subst y
  have step (p : JointDraw V → Prop) (hp : (𝔼 w, bit (p w)) = 1/2)
      (hh : ∀ w, p w → ¬X.Delegates X.paidSitesAll (X.uSelected L M w) i {l,f,k}) :
      X.OpenHalf X.paidSitesAll (X.uSelected L M) i {l,f,k} := by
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
    rcases X.u_draw h hi L M hi' A J hq with hp|⟨⟨_,_,j',hj',ha',hh⟩,_⟩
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
  have hp := (X.u_draw h hi L M hi' A J hq).resolve_right fun H => hS H.1.1
  exact hp.2.2 hw

end
end Tuza.ColorPlan.RegularIndex
