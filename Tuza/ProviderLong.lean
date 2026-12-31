import Tuza.ProviderShared
import Tuza.DuoGiverWeak

/-! # Covering all tail obligations at a provider with a long list -/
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



include h hi

theorem provide_long (hu : i ∈ X.givers)
    (hl : ∃ e ∈ X.entry i, 2 ≤ (C.basicTriangles e).card) : X.Provide K i := by
  obtain ⟨_,hn,T,n,k,I,hk,hd⟩ := mem_filter.mp hu
  obtain ⟨e,f,g,r,A⟩ := provider_shape h hi (X.giver_weak h hi hu) hn hd hl
  have hh : n ≠ g := by rintro rfl; exact A.empty _ hk
  obtain ⟨κ,hκ,hb⟩ := dispense_bases h hi A.single I hd
  have B := hb ⟨g,A.last⟩ hh.symm
  obtain ⟨a,d,t,H,tag⟩ := B.as_side A.last A.fm.symm
  have ho := A.outside h (k := κ ⟨g,A.last⟩) (.inr B)
  have ht : t ∉ extended G F := by rwa [C.exterior_tag tag ho]
  by_cases hne : t ≠ r
  · exact X.provide_different h hi K A H ht hne
  obtain rfl := not_not.mp hne
  have hf : n ≠ f := by
    rintro rfl
    obtain ⟨p,P⟩ := A.basic.primary
    rw [A.short_basic P (I.basic hk)] at hd
    obtain ⟨l,M,hne⟩ := ManyDisp.off_basic h hi A.single A.second A.last A.gm
      P.triangle P.outer hd
    exact hne (A.same_key h (.inr (H.exterior ht).2) (.inr M))
  have he := ((A.location h I.2.2.1).resolve_right (not_or.mpr ⟨hf,hh⟩))
  obtain ⟨b,l,u,J,_⟩ := (hb ⟨f,A.second⟩ hf.symm).as_side A.second A.fg.symm
  exact X.provide_shared h hi K A H J
    (fun U m j I' hd' => (dispense_unique h hi A.single I hd I' hd').trans he)

end
end Tuza.ColorPlan.RegularIndex

