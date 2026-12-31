import Tuza.Draft21Regular
import Tuza.Draft14Family

/-! §14 and §21. Long M designations receive at least half of heads
from a two-singleton list. For short designations §14 needs only
tails, which the two-singleton rule already provides. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {T : Edges V} {e f r : Sym2 V} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
  {K : C.BlockKit} {X : C.RegularIndex} {B : Finset (Fin (singleCount F))}

namespace DraftFamily
variable (A : X.DraftFamily K B) {i j : B}


variable {m : Fin (singleCount F)}
include h hi in
theorem facing (ht : T ∈ (A.row i).requests) (hm : m ∉ B)
    (hx : ¬Disjoint T (X.entry m)) :
    ¬ Opposite (X := X) i T ∧ (∀ j, T ∈ (A.row j).requests → j = i) := by
  obtain ⟨_,_,I⟩ := A.incidence h hi ht
  have hn := (ne_of_mem_of_not_mem i.property hm).symm
  have hn' : ¬ Opposite (X := X) i T := by
    rintro ⟨j,he,hj⟩
    exact hm ((X.other_unique h I hj (different he) hx hn) ▸ j.property)
  exact ⟨hn',fun j hu => by_contra fun hj => hn' ⟨j,hj,((A.row j).duties _ hu).meets⟩⟩

include h hi in
theorem M_amount (ht : T ∈ (A.row i).requests) (hm : m ∉ B)
    (H : C.AtM (X.entry m) e) (hb : T ∈ C.basicTriangles e) :
    36 ≤ units (onHeads (A.gate i T)) := by
  obtain ⟨_,_,_,_,E⟩ := H
  have he := E.lists.long
  have heT : e ∈ T := by
    obtain ⟨_,_,_,_,_,rfl⟩ := C.mem_basicTriangles.mp hb
    simp
  have hx : ¬ Disjoint T (X.entry m) := not_disjoint_iff.mpr ⟨e,heT,he⟩
  have hn := (A.facing h hi ht hm hx).1
  have hh := (A.row i).duties T ht
  have hne : X.entry m ≠ X.entry i :=
    fun he => hm (X.entry.injective he ▸ i.property)
  obtain ⟨_,_,_,J,rfl,hq⟩ := hh.duty.contact h hi (X.entry_single i) (X.entry_single m) hne hx
  obtain rfl := X.join_right h J he heT
  have hp := hq.resolve_right (fun hr => hr.2.2.no_M h J.flip ⟨_,_,_,_,E⟩)
  have hg (T : Edges V) : onHeads (A.gate i T) = A.gate i T := by
    funext b s
    simp [gate,fractionGate,onHeads]
  rw [hg,gate,shareAt,dite_eq_right hn,fraction_amount _ _ (show (A.row i).offer.units ≤ 72 from (A.row i).offer.policy.valid)]
  unfold Offer.price at hp
  linarith only [hp]

namespace Permissions
variable {A} (P : A.Permissions)

def supply (U : Draft14.Supply F) : Draft14.Supply F := fun m T =>
  if H : ∃ i, T ∈ (A.row i).requests then P.gate H.choose T else U m T

def long (E : Finset (Fin (singleCount F))) :=
  ∀ m ∈ E, ∀ i : B, ∀ T ∈ (A.row i).requests, ∀ e,
    C.AtM (X.entry m) e → T ∈ C.basicTriangles e → 36 ≤ units (onHeads (P.gate i T))

include h hi in
theorem supply_eq {U : Draft14.Supply F} (ht : T ∈ (A.row i).requests) (hm : m ∉ B)
    (hx : ¬Disjoint T (X.entry m)) : P.supply U m T = P.gate i T := by
  have H : ∃ i, T ∈ (A.row i).requests := ⟨i,ht⟩
  rw [supply,dite_eq_left H,(A.facing h hi ht hm hx).2 _ H.choose_spec]

variable {E : Finset (Fin (singleCount F))} {U : Draft14.Supply F}

theorem sufficient (hl : P.long E) (hs : Draft14.Sufficient X E U) :
    Draft14.Sufficient X E (P.supply U) := by
  intro m hm hp e H T ht nr ht' hf'
  unfold supply
  split
  · rename_i hq
    exact hl m hm hq.choose T hq.choose_spec e H ht
  exact hs m hm hp e H T ht nr ht' hf'

include h hi in
theorem ordinary_long (A : X.DraftFamily K B) (hd : Disjoint E B)
    (he : E ⊆ X.outsideSites) (ho : B ⊆ X.outsideSites) :
    ((A.ordinary h hi).route h hi ho).long E := by
  intro m hm i T ht e M hb
  have hm' := disjoint_left.mp hd hm
  have hx : ¬ Disjoint T (X.entry m) := by
    obtain ⟨_,_,_,_,H⟩ := M
    obtain ⟨_,_,_,_,_,rfl⟩ := C.mem_basicTriangles.mp hb
    exact not_disjoint_iff.mpr ⟨_,by simp,H.lists.long⟩
  have hn := (ne_of_mem_of_not_mem i.property hm').symm
  obtain ⟨_,_,I⟩ := A.incidence h hi ht
  have hnr : ¬ X.ToRegular i T := by
    rintro ⟨z,f,g,r,J⟩
    have hz : z.val ≠ i.val := fun he => J.1.ne (congrArg X.entry he)
    have hz' : ¬Disjoint T (X.entry z.val) :=
      not_disjoint_iff.mpr ⟨f,by rw [J.2];simp,J.1.left⟩
    have hz'' := X.other_unique h I hx hn hz' hz
    exact (mem_sdiff.mp (he hm)).2 (hz''.symm ▸ z.property)
  simp only [route,hnr,↓reduceIte,ordinary]
  exact A.M_amount h hi ht hm' M hb

end Permissions
end DraftFamily
end
end Tuza.ColorPlan.RegularIndex
