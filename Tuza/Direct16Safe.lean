import Tuza.Draft18Switch
import Tuza.SharedTicketsSites

/-! ## §§16–18. Heads purchases at singles without a reciprocal test -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace TicketSheet
variable {J : Type*} [Fintype J] (A : C.TicketSheet J) (D : A.Reserve)
    {Y : C.MarkBuy} {b : Bool} {σ : C.B → Fin 3} {c : V → Bool}

omit [Fintype J] in
theorem away_of_site (hf : IsFeasible (triangles G) F)
    {E : Finset (Edges V)} (P : ∀ i : E, C.TicketSite i.val)
    (hs : {S} ∈ F)
    (hn : ∀ i : E, i.val = S → ∀ j, ((P i).request j).role ≠ .both)
    (hr : ∀ j, (A.row j).role = .both → ∃ i k, (P i).request k = A.row j) :
    ∀ j, (A.row j).role = .both → (A.row j).demand ∉ S := by
  intro j hj hd
  obtain ⟨i,k,hk⟩ := hr j hj
  rw [←hk] at hj hd
  have he := singleton_injective (hf.owner (P i).single hs
    (show ((P i).request k).demand ∈ support {i.val} by simpa using (P i).demand k)
    (by simpa using hd))
  exact hn i he k hj

theorem safe_owned (ho : ∀ j, (A.row j).role = .both → (A.row j).demand ∉ S)
    (ha : b = true → ∀ e ∈ Y true σ c, e ∈ S ∨ e ∉ extended G F)
    (ht : ¬Disjoint T (Y b σ c)) : A.safe D Y b σ c T := by
  cases b
  · exact ht
  obtain ⟨e,he,hy⟩ := not_disjoint_iff.mp ht
  refine ⟨e,he,hy,?_⟩
  intro j hj hd
  subst e
  rcases ha rfl _ hy with hm|hm
  · exact (ho j hj.1 hm).elim
  obtain ⟨T,hT,hT'⟩ := (A.row j).single
  exact (hm (mem_union_left _ (IsFeasible.single_sub hT hT'))).elim

end TicketSheet

end
end Tuza.ColorPlan
