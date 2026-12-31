import Tuza.Draft21Link
import Tuza.DuoDraws

namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)

namespace Draft14
open Tuza.Requests
open Tuza.Credits (Permission bit)
variable (D : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {T R W Z : Edges V} {e f r k : Sym2 V}

variable (L : C.KLabels X.shortMembers)


variable (A : X.DraftFamily K (late X))

variable {m : late X} {S : Edges V} {w : JointDraw V}

include h hi in
theorem againstY (ht : T ∈ (A.row m).requests)
    (J : C.PriorityJoin S (X.entry m) f e r) (he : T = {f,e,r})
    (hy : C.AtY S f) : (A.row m).offer = .relaxed := by
  refine (((A.row m).duties T ht).witness h J.flip he
    (J.common h.feasible).ne.symm).resolve_right fun hn => hn ?_
  intro g a t H ho ha
  have hh := (hy.restrictions h hi J).2.2.1 g H.edge H.other
  rcases ha with hs|⟨d,hb⟩
  · exact hh.2.2 a t hs ho H.triangle
  exact hh.2.1 t ⟨_,_,_,hb,.inl ⟨ho,rfl⟩,.inl ho,H.triangle⟩

def onPage (i : Fin (singleCount F)) (T : Edges V) (w : JointDraw V) :=
  X.Delegates X.mainGroup (bookRule L w.2) i T

include h hi in
theorem page_quote (ht : T ∈ (A.row m).requests)
    (hd : onPage X L m T w) : 9 ≤ (A.row m).offer.price := by
  obtain ⟨S,_,f,e,r,J,rfl,_,hs,_⟩ := hd
  obtain ⟨a,b,t,J',he,hq⟩ := ((A.row m).duties _ ht).duty.contact h hi (X.entry_single m)
    J.left (J.common h.feasible).ne (not_disjoint_iff.mpr ⟨f,by simp,J.first⟩)
  rw [insert_comm a b] at he
  obtain rfl := X.join_right h J'.flip J.second (by rw [← he]; simp)
  obtain ⟨_,rfl⟩ := X.join_owner h J J'.flip he
  have hm : r ∈ ({f,e,t} : Edges V) := by rw [← he]; simp
  rw [mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact False.elim (J.outer (mem_union_left _ (IsFeasible.single_sub J.left J.first)))
  · exact False.elim (J.outer (mem_union_left _ (IsFeasible.single_sub J.right J.second)))
  exact hq.resolve_right fun H => no_short_rule h H.2.2 J hs

include h in
theorem page_half (i : Fin (singleCount F)) (T : Edges V) :
    (𝔼 w, bit (onPage X L i T w)) ≤ 1/2 := by
  by_cases H : ∃ w, onPage X L i T w
  case neg =>
    push Not at H
    norm_num [H,bit]
  obtain ⟨w,S,_,f,e,r,J,rfl,hS,_⟩ := H
  obtain ⟨m,j,B⟩ := L.valid _ hS
  have hh : (𝔼 w : JointDraw V, bit (shortPage j (L.spoke S) w.2)) = 1/2 := by
    rw [mean_second (fun ρ => bit (shortPage j (L.spoke S) ρ))]
    exact B.toShortSpoke.selected_half
  rw [← hh]
  refine expect_le_expect fun w _ => ?_
  by_cases hw : onPage X L i {f,e,r} w
  · rw [show bit (onPage X L i {f,e,r} w) = 1 by simp [bit,hw]]
    obtain ⟨U,_,g,a,t,J',he,_,_,j',hj',ha',hq⟩ := hw
    obtain rfl := X.join_right h J' J.second (by rw [← he]; simp)
    obtain ⟨rfl,rfl⟩ := X.join_owner h J J' he
    have hj := h.feasible.owner (mem_sdiff.mp (mem_filter.mp B.book).1).1
      (mem_sdiff.mp (mem_filter.mp hj').1).1 B.spoke ha'
    subst j'
    simp [bit,hq]
  simp [bit,hw]
  split <;> norm_num

end Draft14
end
end Tuza.ColorPlan.RegularIndex
