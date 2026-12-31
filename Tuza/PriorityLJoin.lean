import Tuza.PriorityPL

/-! # The only possible joins inside B, C, P, L touching L form a matching -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T U : Finset (Sym2 V)}
    {e f g k r s t a b p q d l m n : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

include h in
theorem PriorityP.away (A : C.PriorityP S f) (J : C.PriorityJoin S T f g t) :
    ∃ e ∈ S, e ≠ f ∧ ∃ r, C.ExteriorOption e r ∧ r ≠ t := by
  obtain ⟨e,he,m,hm,hef,hmf,hem,r,h₁,h₂⟩ := A.options
  refine ⟨e,he,hef,r,h₁,?_⟩
  rintro rfl
  have hk : C.BasicKey f r :=
    ⟨J.outer,g,C.single_nonbase h.feasible J.right J.second,J.contact⟩
  exact C.exterior_pair h J.left J.first he hm hef.symm hmf.symm hem hk.any
    (.inr h₁.2) (.inr h₂.2) J.outer

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t)
include J h

theorem same_neighbor (A : C.PriorityJoin S U f l t) : T = U ∧ g = l := by
  obtain rfl := partner_of_same_red J.contact A.contact
  exact ⟨singleton_injective (h.feasible.owner J.right A.right
    (show g ∈ _ by simpa using J.second) (by simpa using A.second)),rfl⟩

include hinj
variable (A : C.PriorityL S f e r)
include A

/-- Any exterior base on the other side must itself use the joining red. -/
theorem force_L_red (he : k ∈ T) (hk : k ≠ g) (B : C.ExteriorOption k s) : s = t := by
  by_contra hst
  obtain ⟨b,l,D⟩ := B.side he hk
  have P := J.fixed_room h D.contact A.empty B.1 hst A.side A.diff
  obtain ⟨_,_,_,_,_,_,H,H',h₁,h₂,hd,hr⟩ := P.pair h hinj A.side A.diff A.options
  exact J.no_two_retained h hinj H H' D B.1 hst h₁ h₂ hd (.inl hr)

theorem no_L_BC (B : C.PriorityBC T g) : False := by
  obtain ⟨k,he,hk,s,l,hs,hl,hne⟩ := B.options
  exact hne ((J.force_L_red h hinj A he hk hs).trans (J.force_L_red h hinj A he hk hl).symm)

theorem no_L_P (B : C.PriorityP T g) : False := by
  obtain ⟨_,he,hk,_,hs,hne⟩ := B.away h J.flip
  exact hne (J.force_L_red h hinj A he hk hs)

theorem L_join_red (B : C.PriorityL T g k s) : r = t ∧ s = t :=
  ⟨J.flip.force_L_red h hinj B A.side A.diff A.outer,J.force_L_red h hinj A B.side B.diff B.outer⟩

theorem L_matching (B : C.PriorityL T g k s) (D : C.PriorityL U l m n)
    (H : C.PriorityJoin S U f l p) : T = U ∧ g = l := by
  have heq := (J.L_join_red h hinj A B).1.symm.trans (H.L_join_red h hinj A D).1
  subst p
  exact J.same_neighbor h H

end PriorityJoin
end Tuza.ColorPlan
