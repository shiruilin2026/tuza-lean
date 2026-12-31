import Tuza.PoolBudget

/-! # Discharging the requirements on the remaining purchases -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


open Tuza.Requests
variable (P : X.Plans)

variable (K : C.BlockKit)

def asExtra (A : C.MarkBuy) : X.Extra := fun _ _ σ b c => A b σ c

theorem outside_mark (A : C.MarkBuy) :
    X.outside P (X.asExtra A) = (markBill (C := C) A : ℝ) :=
  MarkBuy.as_extra X P A

include h hi

theorem pool_rest {Q : X.Orders} {A} (H : X.Resolves K Q A) :
    X.Remainder K Q (X.asExtra A) := by
  constructor
  · intro w π σ b c T ht hc hm hn hdis
    obtain ⟨S,hS,hit,hd⟩ := (ColorPlan.structural h hi).kept ht hc
    obtain ⟨e,k,I⟩ := at_single h.feasible ht hc hS hit
    obtain ⟨i,rfl⟩ := (X.mem _).mp hS
    have hu : i ∈ X.outsideSites :=
      mem_sdiff.mpr ⟨mem_univ _,fun hi' => hn ⟨i,hi'⟩ _ _ I⟩
    obtain ⟨⟨z,a,f,r,W,he⟩,_⟩ := H b σ c i hu T e k I hd hm hdis
    have hz : ¬Disjoint T (X.single z) := not_disjoint_iff.mpr ⟨_,by rw [he]; simp,W.left⟩
    obtain ⟨g,d,J⟩ := at_single h.feasible ht hc W.first hz
    exact hn z g d J
  · intro w π σ b c s _ U e f r W hn he hf hnone hr hdis
    obtain ⟨j,rfl⟩ := (X.mem _).mp W.second
    have hu : j ∈ X.outsideSites :=
      mem_sdiff.mpr ⟨mem_univ _,fun hj => hn ⟨j,hj⟩ rfl⟩
    obtain ⟨R,hs⟩ := (X.site s).exists_regular h hi
    have hw : ¬Disjoint ({e,f,r} : Edges V) (X.single s) :=
      not_disjoint_iff.mpr ⟨e,by simp,W.left⟩
    have hg := C.guard h hi hs W.second W.ne hw
    obtain ⟨a,k,D⟩ := at_single h.feasible W.triad (W.contact h.feasible)
      W.second (not_disjoint_iff.mpr ⟨f,by simp,W.right⟩)
    exact hnone ((H b σ c j hu _ a k D hg (active_not_paid h K W he hf hr)
      hdis).2 s e f r ⟨W,rfl⟩ w)

end
end Tuza.ColorPlan.RegularIndex
