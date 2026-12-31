import Tuza.SupplyShared
import Tuza.DuoManyGrowth

/-! # Local payments for suggested tails protection -/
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



open BlockKit.OfferedPart

def Gives (i : Fin (singleCount F)) (T : Edges V) :=
  ∃ f k, C.Incidence (X.entry i) T f k ∧ C.BasicKey f k ∧ C.Dispensable (X.entry i) T

def givers : SiteSet F :=
  X.reserveSites.filter fun i => X.entry i ∉ C.scarceSites ∧ ∃ T, X.Gives i T

def doubleGivers : SiteSet F := X.givers.filter fun i => C.ManyDisp (X.entry i)

theorem givers_sub : X.givers ⊆ X.reserveSites := filter_subset _ _
theorem double_sub : X.doubleGivers ⊆ X.givers := filter_subset _ _

include h hi in
theorem reserve_disjoint : Disjoint X.claimPending X.reserveSites := by
  refine disjoint_left.mpr ?_
  intro i hu hv
  exact (mem_sdiff.mp hv).2 (X.all_retained h hi hu)

include h hi

theorem give_small (hu : i ∈ X.givers) (hn : i ∉ X.doubleGivers) :
    ∃ Y : C.MarkBuy, markBill (C := C) Y ≤ 11 ∧
      ∀ σ c T, X.Gives i T → ¬K.secured false σ c T → ¬Disjoint T (Y false σ c) := by
  obtain ⟨_,_,T,f,k,I,hk,hd⟩ := mem_filter.mp hu
  have ht := I.basic hk
  have hU : ∀ U, X.Gives i U → U = T := by
    rintro U ⟨g,r,J,hr,hd'⟩
    obtain rfl := dispense_unique h hi (X.entry_single i) I hd J hd'
    by_contra hh
    exact hn (mem_filter.mpr ⟨hu,_,I.2.2.1,T,ht,U,J.basic hr,Ne.symm hh,hd,hd'⟩)
  obtain ⟨ht,p,hp,r,_,rfl⟩ := C.mem_basicTriangles.mp ht
  obtain ⟨Y,hy,_,hh⟩ := tails (K := K) ht I.2.2.2.1 (C.nonbase_blue hp)
  exact ⟨Y,hy,fun σ c U hU' ha hb => hh false σ c U ha hb ⟨rfl,hU _ hU'⟩⟩

theorem give_bound (hu : i ∈ X.givers) :
    ∃ Y : C.MarkBuy, markBill (C := C) Y ≤ (if i ∈ X.doubleGivers then 22 else 11) ∧
      ∀ σ c T, X.Gives i T → ¬K.secured false σ c T → ¬Disjoint T (Y false σ c) := by
  split
  · refine ⟨X.dispSingle i,X.disp_single h hi i,?_⟩
    rintro σ c T ⟨f,k,I,_,hd⟩ hn
    have hg : f ∈ X.dispEdges i := mem_filter.mpr ⟨I.2.2.1,T,k,I,hd⟩
    have hx : crossing f c := (I.unpaid hn).1
    exact not_disjoint_iff.mpr ⟨_,I.demand_mem,mem_biUnion.mpr
      ⟨⟨_,hg⟩,mem_univ _,by simp [dispPay,longCross,hx]⟩⟩
  exact X.give_small h hi K hu ‹_›

end
end Tuza.ColorPlan.RegularIndex
