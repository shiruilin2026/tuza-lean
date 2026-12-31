import Tuza.ReserveCover
import Tuza.DuoBest
import Tuza.MultipleForcedBill

/-! # Using the reserve simultaneously at every expensive site -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}


variable (M : Contract C)
theorem direct_net {z : ℝ} (H : X.MarkClaim K P D L i z)
    (hm : ∀ w s b c T, ¬M i w s b c T) : X.NetClaim K P D L M i z :=
  X.contract_net K P D L M (X.contract_free K P D L M H hm)

include h hi

theorem funded_P (ha : j ∈ X.outsiders D)
    (hm : ∀ w s b c T, ¬X.reserveContract j i w s b c T)
    (A : C.PatternP (X.entry i) T U) (E : OpenTriad G F T)
    (H : OpenTriad G F U) : X.NetClaim K P D L (X.reserveContract j) i 86 := by
  obtain ⟨Q,B,hq,hB⟩ := X.outer_P h hi P D L A E H
  apply X.contract_net
  refine ⟨TicketSite.nil C (X.entry_single i),fun _ => Q,fun w s b _ c => B w b s c,?_,?_,?_⟩
  · simp only [ClaimCost,TicketSite.nil_fee,Rat.cast_zero,add_zero,mark_splits,expect_add_distrib,
      Fintype.expect_const]
    simpa [Fintype.expect_eq_sum_div_card] using hq
  · intro w
    refine ⟨fun b _ c s T hh => False.elim (hm w s b c T hh),?_⟩
    intro b σ c s T e k I hd hn hh
    obtain ⟨hp,hg⟩ := hB w K b σ c s T e k I hn hh
    rcases X.outer_obligation h D L I hp hg with ⟨rfl,l,_,_,hl,f,r,I',_⟩|H'
    · exact .inl ⟨j,ha,rfl,l,mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_filter.mp h).2 _ hl⟩,f,r,I'⟩
    exact .inr (.inr (.inr H'))
  exact fun j => False.elim (notMem_empty _ j.property)

theorem hard_funded (ha : j ∈ X.outsiders X.paidSitesAll) (hh : i ∈ X.hardSites)
    (hm : ∀ w s b c T, ¬X.reserveContract j i w s b c T) :
    X.NetClaim K P X.paidSitesAll L (X.reserveContract j) i 92 := by
  rcases (mem_filter.mp hh).2 with ⟨T,U,A,E,H⟩|⟨u,v,x,he,A,hg⟩
  · exact X.net_raise K P _ _ _ (X.funded_P h hi K P _ L ha hm A E H) (by norm_num)
  exact X.multiple_prepaid h hi K P _ L _ he A hg hm (X.reserve_ends h ha)

def openPairs : SiteSet F := X.claimPending.filter fun i =>
  ∃ T U, C.PatternP (X.entry i) T U ∧ OpenTriad G F T ∧ OpenTriad G F U

omit h hi in
theorem open_hard : X.openPairs ⊆ X.hardSites :=
  fun _ hh => mem_filter.mpr ⟨(mem_filter.mp hh).1,.inl (mem_filter.mp hh).2⟩

theorem other_price (Z : C.KLabels X.shortMembers) (hu : i ∈ X.claimPending)
    (hn : i ∉ X.openPairs) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule Z) i (399/4) := by
  have hw := X.claim_pending_sub hu
  rcases X.outer_pending h hi hw with A|⟨e,f,g,r,t,A,J,hb⟩|⟨e,f,g,r,t,A⟩|
      ⟨e,f,g,r,q,d,t,A,J,ho,_⟩|⟨u,v,x,he,A,hg⟩|⟨e,f,g,r,p,A,hg,hb,B,hp⟩
  · rcases A with H|⟨_,H,_⟩|⟨_,_,_,_,_,_,H,_⟩
    · exact False.elim (hn (mem_filter.mpr ⟨hu,H⟩))
    · exact X.no_consent K P _ _ (H.pay (fun _ => noneAllowed _) (u := -11/2)
        (by rw [units_none]; norm_num)) (by norm_num)
    exact X.duo_claim_mono K P _ _ (X.direct_M h K P _ _ H) (by norm_num)
  · exact X.duo_claim_mono K P _ _ (X.fifth_light h hi K P _ _ A J hb) (by norm_num)
  · exact X.duo_claim_mono K P _ _ (X.duo_best h hi K P Z A
      (X.pending_facts (X.page_pending_sub hw)).2.2.1) (by norm_num)
  · exact X.duo_claim_mono K P _ _ (X.growing_light h hi K P _ _ hu A J ho) (by norm_num)
  · exact X.multiple_ordinary h hi K P Z he A hg
  exact X.duo_claim_mono K P _ _ (X.narrow_light h hi K P _ _ hu A hg hb B hp) (by norm_num)

end
end Tuza.ColorPlan.RegularIndex
