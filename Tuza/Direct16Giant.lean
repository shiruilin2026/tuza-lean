import Tuza.Direct16Pay
import Tuza.UnsharedMatch

/-! ## §16. Opposite long arms in the §15 cases -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
universe v₀ j₀
variable {V : Type v₀} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open Tuza.Requests
open Draft14 (Coin)
variable {X : C.RegularIndex} {i : Fin (singleCount F)}
    {A : X.MultipleRow i} {K : C.BlockKit} {P : X.Plans}

namespace MultipleRow


variable {j : Fin (singleCount F)} (J : C.PriorityJoin (X.entry i) (X.entry j) f g r)
include h hi J

theorem Intake16.no_added (H : Intake16 C (X.entry i) f r) : ¬X.AddedReceiver j g r := by
  rintro ⟨k,a,s,u,D,B,hb⟩
  have hs := H.rigid h hi J _ _ _ D.side_contact D.outer (.inl D.ordinary)
  rcases B with B|B|⟨⟨_,B⟩,hn⟩
  · exact hb B.1
  · obtain ⟨u,v,w,x,y,_,ht,_,hg,hr,hn⟩ := J.shape h.feasible
    rw [ht,hg,hs,hr] at B
    simp at hn
    obtain ⟨_,_,_,he⟩ := B _ (tip_edge u w y) (by rw [ne_eq,Sym2.eq_iff]; grind only)
    obtain ⟨c,hc,hd⟩ := common_vertex_in_triangle he (by simp : s(u,y) ∈ _)
      (by simp : s(v,w) ∈ _)
    simp only [Sym2.mem_iff] at hc hd
    grind only
  exact hn hs (H.giant h hi J B).2

theorem receives_no_added16 (A : X.MultipleRow i) (ht : {f,g,r} ∈ A.receive16) :
    ¬X.AddedReceiver j g r := (A.intake16 h hi J ht).no_added h hi J


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
