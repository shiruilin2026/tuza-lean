import Tuza.DiscountShared

/-! # The first cover realizes a surplus at every private provider -/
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
  {U W : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


open BlockKit.OfferedPart
namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i j : Fin (singleCount F)}
include h hinj


theorem discount_long (hu : i ∈ X.givers)
    (M : Contract C) (hm : ∀ w s b c T, ¬M i w s b c T)
    (hl : ∃ e ∈ X.entry i, 2 ≤ (C.basicTriangles e).card) :
    X.NetClaim K P D L M i (339/4) := by
  obtain ⟨_,hn,T,n,k,I,hk,hd⟩ := mem_filter.mp hu
  obtain ⟨e,f,g,r,A⟩ := provider_shape h hinj (X.giver_weak h hinj hu) hn hd hl
  have hh : n ≠ g := by rintro rfl; exact A.empty _ hk
  obtain ⟨κ,hκ,hb⟩ := dispense_bases h hinj A.single I hd
  have B := hb ⟨g,A.last⟩ hh.symm
  obtain ⟨a,d,t,H,tag⟩ := B.as_side A.last A.fm.symm
  have ho := A.outside h (k := κ ⟨g,A.last⟩) (.inr B)
  have ht : t ∉ extended G F := by rwa [C.exterior_tag tag ho]
  by_cases hne : t ≠ r
  · apply X.direct_net K P D L M _ hm
    exact X.duo_finish_at K P D L (A.provider_different h hinj H ht hne K)
      (X.empty_bill K P D L i) (by norm_num)
  obtain rfl := not_not.mp hne
  have hf : n ≠ f := by
    rintro rfl
    obtain ⟨p,P⟩ := A.basic.primary
    rw [A.short_basic P (I.basic hk)] at hd
    obtain ⟨l,M,hne⟩ := ManyDisp.off_basic h hinj A.single A.second A.last A.gm
      P.triangle P.outer hd
    exact hne (A.same_key h (.inr (H.exterior ht).2) (.inr M))
  obtain ⟨b,l,u,J,_⟩ := (hb ⟨f,A.second⟩ hf.symm).as_side A.second A.fg.symm
  exact X.discount_shared h hinj K P D L A H J M hm

theorem discount_local (hu : i ∈ X.localProviders)
    (M : Contract C) (hm : ∀ w s b c T, ¬M i w s b c T) :
    X.NetClaim K P D L M i (339/4) := by
  obtain ⟨hu,hout⟩ := mem_inter.mp hu
  by_cases hl : ∃ e ∈ X.entry i, 2 ≤ (C.basicTriangles e).card
  · exact X.discount_long h hinj K P D L hu M hm hl
  apply X.direct_net K P D L M _ hm
  obtain ⟨_,hn,T,m,k,I,hk,hd⟩ := mem_filter.mp hu
  rcases independent_shape h hinj (X.giver_weak h hinj hu) hn hl with
    ⟨e,f,g,r,t,A⟩|⟨e,f,g,r,t,A⟩
  · refine X.independent_two h hinj K P D L A I hk hd ?_
    intro hI
    obtain ⟨hf,hp⟩ := mem_filter.mp hout
    exact hp (mem_union_right _ (mem_filter.mpr
      ⟨mem_image.mpr ⟨_,mem_filter.mpr ⟨hf,fun h => hp (mem_union_left _ h)⟩,rfl⟩,hI⟩))
  exact X.independent_three h hinj K P D L A I hd

end RegularIndex
end
end Tuza.ColorPlan
