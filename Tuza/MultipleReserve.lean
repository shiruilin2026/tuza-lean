import Tuza.MultipleReserveDuo
import Tuza.MultipleReserveO

/-! # Every site remaining above the budget has no dispensable incidence -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}



include h hinj

theorem all_retained : X.claimPending ⊆ X.retainedSites := by
  intro i hu
  refine mem_filter.mpr ⟨hu,?_⟩
  intro T hd
  have hr : i ∉ X.retainedSites := fun h' => (mem_filter.mp h').2 _ hd
  have hh : ¬X.HardSite i := fun H => hr (X.hard_retained h hinj (mem_filter.mpr ⟨hu,H⟩))
  have hw := X.claim_pending_sub hu
  obtain ⟨K,P,Z,hz⟩ := X.unaffordable hu
  rcases X.outer_pending h hinj hw with A|⟨e,f,g,r,t,A,J,hb⟩|⟨e,f,g,r,t,A⟩|
      ⟨e,f,g,r,q,d,t,A,J,ho,_⟩|H|⟨e,f,g,r,p,A,hg,hb,B,hp⟩
  · rcases A with H|⟨_,H,_⟩|⟨_,_,_,_,_,_,_,M,_⟩
    · exact hh (.inl H)
    · exact hz (X.duo_claim_mono K P _ _ (X.reserve_O K P _ _ H hd) (by norm_num))
    exact M.no_dispenser h hd
  · exact hz (X.duo_claim_mono K P _ _ (X.fifth_light h hinj K P _ _ A J hb) (by norm_num))
  · have hn := (X.pending_facts (X.page_pending_sub hw)).2.2.1
    have hm : (C.fullTriangles g).Nonempty := nonempty_iff_ne_empty.mpr fun hv =>
      X.vacant_retains hv A.third _ hd
    by_cases ht : r = t
    · subst t
      exact hz (X.duo_common_complete h hinj K P _ _ A hm hn)
    rcases A.different_cases h ht hm with H|H
    · exact hz (X.reserve_duo h hinj K P _ _ A H hd)
    exact hz (X.reserve_duo h hinj K P _ _ A.swap H hd)
  · exact hr (X.growing_retained h hinj hu A J ho)
  · exact hh (.inr H)
  exact X.vacant_retains hg A.last _ hd

theorem retained_eq_claimPending : X.retainedSites = X.claimPending :=
  Subset.antisymm X.retained_sub (X.all_retained h hinj)

theorem reserve_count :
    X.reserveSites.card + X.claimPending.card = singleCount F := by
  have hh := card_le_univ X.claimPending
  rw [reserveSites,X.retained_eq_claimPending h hinj,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin]
  rw [Fintype.card_fin] at hh
  omega

end RegularIndex
end
end Tuza.ColorPlan
