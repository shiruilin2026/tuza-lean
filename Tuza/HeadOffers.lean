import Tuza.HeadPromises

/-! # Charging either a single activation or a crossing on heads -/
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

include h hi
theorem single_head_offer (hu : i ∈ X.givers) (hn : i ∉ X.doubleGivers) :
    ∃ Y : C.MarkBuy, markBill (C := C) Y ≤ 18 ∧
      ∀ σ c T, X.Gives i T → ¬K.secured true σ c T → ¬Disjoint T (Y true σ c) := by
  obtain ⟨_,_,T,f,k,I,hk,hd⟩ := mem_filter.mp hu
  have ht := I.basic hk
  have hU : ∀ U, X.Gives i U → U = T := by
    rintro U ⟨g,r,J,hr,hd'⟩
    obtain rfl := dispense_unique h hi (X.entry_single i) I hd J hd'
    by_contra hh
    exact hn (mem_filter.mpr ⟨hu,_,I.2.2.1,T,ht,U,J.basic hr,Ne.symm hh,hd,hd'⟩)
  obtain ⟨ht,p,hp,r,_,rfl⟩ := C.mem_basicTriangles.mp ht
  obtain ⟨Y,hy,_,hh⟩  := heads (K := K) ht I.2.2.2.1 (C.nonbase_blue hp)
  exact ⟨Y,hy,fun σ c U hU' ha hb => hh true σ c U ha hb ⟨rfl,hU _ hU'⟩⟩

theorem head_offer (hu : i ∈ X.givers) :
    ∃ Y : C.MarkBuy, markBill (C := C) Y ≤ (if i ∈ X.doubleGivers then 36 else 18) ∧
      ∀ σ c T, X.Gives i T → ¬K.secured true σ c T → ¬Disjoint T (Y true σ c) := by
  split
  · obtain ⟨_,_,T,f,k,I,_,hd⟩ := mem_filter.mp hu
    let Y : C.MarkBuy := fun b _ c => if b then longCross f c else ∅
    refine ⟨Y,?_,?_⟩
    · have hf := h.feasible.occupied_edges (IsFeasible.single_sub (X.entry_single i) I.2.2.1)
      have hq := longCross_bill C hf
      simp only [Y,markBill,Bool.false_eq_true,↓reduceIte,card_empty,Nat.cast_zero,
        Fintype.expect_const] at hq ⊢
      linarith only [hq]
    rintro σ c U ⟨g,r,J,_,hd'⟩ hn
    have hh := dispense_unique h hi (X.entry_single i) I hd J hd'
    have hx : crossing g c := (J.unpaid hn).1
    exact not_disjoint_iff.mpr ⟨_,J.demand_mem,by simp [Y,longCross,←hh,hx]⟩
  exact X.single_head_offer h hi K hu ‹_›

end
end Tuza.ColorPlan.RegularIndex
