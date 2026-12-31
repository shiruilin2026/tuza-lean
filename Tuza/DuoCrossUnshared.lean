import Tuza.DuoCross

/-! # Matched side options prevent a second demand with any base contact -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {α x y z w u v : V}


variable {a' b' d' l' r' : Sym2 V}

include h hi in
theorem PriorityJoin.no_cross_matched (J : C.PriorityJoin S T f g t)
    (A : C.SideBase S f e a d r) (U : C.SideBase S f e a' d' r')
    (B : C.SideBase T g k b l r) (H : C.SideBase T g k b' l' r')
    (hr : r ∉ extended G F) (hr' : r' ∉ extended G F)
    (hrt : r ≠ t) (hr't : r' ≠ t) (hne : r ≠ r')
    (hside : ∀ m ∈ T, m ≠ g → ∀ s, C.BaseKey m s → m = k) :
    ¬ C.CrossedPair T := by
  have hbase (s) (R : C.BaseKey g s) : False := by
    rcases C.base_pair_limit h hi J.right J.second B.edge B.other.symm R
      (B.exterior hr).2 (H.exterior hr').2 hne with rfl|rfl
    · obtain ⟨_,_,_,_,D⟩ := linked_of_exterior B.edge J.second B.other (B.exterior hr) ⟨hr,R⟩
      exact (D.shared_limit_key h hi J.flip H hr' hne hr't A.edge A.other
        (A.exterior hr).2).elim hrt hne
    obtain ⟨_,_,_,_,D⟩ := linked_of_exterior H.edge J.second H.other (H.exterior hr') ⟨hr',R⟩
    exact (D.shared_limit_key h hi J.flip B hr hne.symm hrt U.edge U.other
      (U.exterior hr').2).elim hr't hne.symm
  have hk (m) (hm : m ∈ T) (s) (R : C.BaseKey m s) : m = k :=
    hside m hm (fun he => hbase _ (he ▸ R)) s R
  rintro ⟨m,hm,n,hn,hmn,_,_,P,Q,_⟩
  exact hmn ((hk _ hm _ P).trans (hk _ hn _ Q).symm)

end
end Tuza.ColorPlan
