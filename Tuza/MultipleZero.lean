import Tuza.MultipleThirdMark
import Tuza.ScarceOrdinaryTail

/-! # No exterior addition, or no full addition on the long demand (§16) -/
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


namespace MultipleLengths
variable (A : C.MultipleLengths u v x) (hg : C.fullTriangles s(u,v) = ∅)
include A hg

include h hinj

theorem zero_plan (K : C.BlockKit) (hy : C.exteriorBases s(u,x) = ∅) :
    K.DuoPlan (tri u v x) (RegularIndex.headSet (C.basicTriangles s(v,x))) 27 := by
  have hx := (A.counts h hinj).1
  rw [hy,card_empty] at hx
  have hx' := card_eq_zero.mp (Nat.eq_zero_of_le_zero hx)
  obtain ⟨Z,hz,hq,hd⟩ := duo_purchase h.feasible A.single (A.arms h).2.1
    (C.basic_sub_full _)
  rw [A.short] at hq
  refine BlockKit.DuoPlan.lights h.feasible A.single
    (A.one_home h hinj hg K (by simp [hy])) (no_lights C _) Z hz hq ?_ (by decide +kernel)
  intro σ c T e k I _ hn hdis
  have hm := (I.at_outer h.feasible hn).1
  rcases where_paid hg I with rfl|rfl
  · have hh := hm.resolve_right (fun H => notMem_empty _ (hy ▸ I.option H))
    exact (hd K σ c T (I.basic hh) hn hdis).elim
  exact .inr ⟨rfl,I.basic (hm.resolve_right fun H => notMem_empty _ (hx' ▸ I.option H))⟩

omit hinj in
theorem two_outer (hf : C.fullTriangles s(v,x) ⊆ C.basicTriangles s(v,x)) :
    ∃ T R, C.PatternP (tri u v x) T R ∧ OpenTriad G F T ∧ OpenTriad G F R := by
  obtain ⟨T,R,Y,Z,hl,H⟩ := list_payment h A.single (A.arms h).1 A.two
  have ht : T ∈ C.basicTriangles s(v,x) := by rw [hl]; simp
  have hr : R ∈ C.basicTriangles s(v,x) := by rw [hl]; simp
  have hopen (U) (hu : U ∈ C.basicTriangles s(v,x)) : OpenTriad G F U := by
    obtain ⟨_,_,_,t,ho,rfl⟩ := C.mem_basicTriangles.mp hu
    exact ⟨t,by simp,ho⟩
  refine ⟨T,R,⟨A.partners h ht,A.partners h hr,_,_,h.feasible.occupied_edges
    (IsFeasible.single_sub A.single (A.arms h).2.1),⟨_,_,H⟩,?_⟩,hopen T ht,hopen R hr⟩
  intro W e k I
  rcases where_paid hg I with he|rfl
  · exact .inl he
  exact .inr (by simpa only [hl,mem_insert,mem_singleton] using hf I.full)

end MultipleLengths

namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}

variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅)
include he A hg h hinj

theorem multiple_zero (hy : C.exteriorBases s(u,x) = ∅) :
    X.MarkPageBill K P D L i 86 := by
  refine X.finish_set K P D L he (A.zero_plan h hinj hg K hy) ?_
  obtain ⟨T,R,Y,Z,hl,H⟩ := list_payment h A.single (A.arms h).1 A.two
  rw [hl]
  simpa using X.neither_allowed K P D L (i := i) H

theorem multiple_slim (hf : C.fullTriangles s(v,x) ⊆ C.basicTriangles s(v,x))
    (hs : X.ScarceOpposite i) : X.MarkClaim K P D L i 86 := by
  obtain ⟨T,R,H,ht,hr⟩ := A.two_outer h hg hf
  rw [←he] at H
  exact X.outer_mark h K P D L (X.outer_P h hinj P D L H ht hr) hs

theorem multiple_nonempty (hu : i ∈ X.claimPending) (hs : X.ScarceOpposite i) :
    1 ≤ (C.exteriorBases s(u,x)).card ∧ 3 ≤ (C.fullTriangles s(v,x)).card := by
  have hn := (mem_filter.mp hu).2
  constructor
  · by_contra! hh
    have hy := card_eq_zero.mp (show (C.exteriorBases s(u,x)).card = 0 from by omega)
    exact hn (fun K P L => X.claim_mark K P _ _ (X.multiple_zero h hinj K P _ _ he A hg hy))
  by_contra! hh
  have hf := eq_of_subset_of_card_le (C.basic_sub_full s(v,x)) (by rw [A.two]; omega)
  exact hn (fun K P L => X.multiple_slim h hinj K P _ _ he A hg (by rw [hf]) hs)

end RegularIndex
end
end Tuza.ColorPlan
