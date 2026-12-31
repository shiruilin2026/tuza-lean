import Tuza.MultipleBundle
import Tuza.DuoDemand

/-! # All exterior options paid at their light prices (§16) -/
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


def basicDuo (C : ColorPlan G F) (f g : Sym2 V) := C.basicTriangles f ∪ C.basicTriangles g

namespace MultipleLengths
variable (A : C.MultipleLengths u v x) (hg : C.fullTriangles s(u,v) = ∅)

include A h
theorem paid_long : C.OnlySingles (tri u v x) s(v,x) := fun _ => A.partners h

theorem short_kind :
    C.OnlySingles (tri u v x) s(u,x) ∨
    ∃ p r, C.Primary s(u,x) p r ∧ C.OrdinarySpoke p := by
  obtain ⟨T,ht⟩ := card_eq_one.mp A.short
  have hm : T ∈ C.basicTriangles s(u,x) := by rw [ht]; simp
  obtain ⟨hw,p,hp,r,ho,rfl⟩ := C.mem_basicTriangles.mp hm
  have B : C.Primary s(u,x) p r := ⟨hw,hp,ho⟩
  rcases B.other h A.single (A.arms h).2.1 with H|H
  · exact .inr ⟨_,_,B,H⟩
  left
  intro U hU
  rw [ht, mem_singleton] at hU
  exact hU.symm ▸ H

theorem duo_targets (hs : C.OnlySingles (tri u v x) s(u,x))
    {T} (ht : T ∈ C.basicDuo s(v,x) s(u,x)) :
    SinglePartner F (tri u v x) T ∧ ∃ e ∈ tri u v x, T ∈ C.basicTriangles e := by
  rcases mem_union.mp ht with ht|ht
  · exact ⟨A.partners h ht,_,(A.arms h).1,ht⟩
  exact ⟨hs _ ht,_,(A.arms h).2.1,ht⟩

theorem light_set (hs : C.OnlySingles (tri u v x) s(u,x)) :
    C.Lights (tri u v x) (C.sideList s(v,x) s(u,x)) (C.sideCount s(v,x) s(u,x)) := by
  obtain ⟨hf,he,_⟩ := A.arms h
  exact (all_lights A.single hf ((A.paid_long h).free h.feasible A.single hf)).union
    (all_lights A.single he (hs.free h.feasible A.single he))

include hg hinj
theorem light_plan (K : C.BlockKit) (hs : C.OnlySingles (tri u v x) s(u,x))
    (hp : tailPrice C s(v,x) s(u,x) + C.sideCount s(v,x) s(u,x) * (27/4) + P ≤ 86) :
    K.DuoPlan (tri u v x) (RegularIndex.headSet (C.basicDuo s(v,x) s(u,x))) P := by
  refine BlockKit.DuoPlan.lights h.feasible A.single (A.home h hinj hg K)
    (A.light_set h hs) (fun _ => ∅) (.const _) (z := 0) (by simp) ?_ (by linarith)
  intro σ c T e k I _ hn _
  have hh := (I.at_outer h.feasible hn).1
  rcases where_paid hg I with rfl|rfl
  · rcases hh with h|h
    · exact .inr ⟨rfl,mem_union_right _ (I.basic h)⟩
    exact .inl (mem_union_right _ (I.option h))
  rcases hh with h|h
  · exact .inr ⟨rfl,mem_union_left _ (I.basic h)⟩
  exact .inl (mem_union_left _ (I.option h))

end MultipleLengths

namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)}

include h hinj
theorem multiple_lights (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅) (hs : C.OnlySingles (tri u v x) s(u,x))
    (hc : X.AllowedHeads i (C.basicDuo s(v,x) s(u,x)))
    (hp : MultipleLengths.tailPrice C s(v,x) s(u,x) + C.sideCount s(v,x) s(u,x) * (27/4) +
      X.headCost D L i (C.basicDuo s(v,x) s(u,x)) ≤ 86) :
    X.MarkPageBill K P D L i 86 := by
  refine X.finish_set K P D L he (A.light_plan h hinj hg K hs hp)
    (X.set_bill h hinj K P D L ?_ hc)
  rw [he]
  exact fun _ => A.duo_targets h hs

theorem multiple_two_lights (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅) (hs : C.OnlySingles (tri u v x) s(u,x))
    (hc : X.AllowedHeads i (C.basicDuo s(v,x) s(u,x)))
    (hn : C.sideCount s(v,x) s(u,x) ≤ 2)
    (ho : ∀ T ∈ C.basicDuo s(v,x) s(u,x), X.OpenHalf D L i T) :
    X.MarkPageBill K P D L i 86 := by
  refine X.multiple_lights h hinj K P D L he A hg hs hc ?_
  have hh : (C.basicDuo s(v,x) s(u,x)).card ≤ 3 := by
    unfold basicDuo
    exact (card_union_le _ _).trans (by rw [A.two,A.short])
  have hh' : ((C.basicDuo s(v,x) s(u,x)).card : ℚ) ≤ 3 := by exact_mod_cast hh
  have ht := X.head_bound D L ho
  have := MultipleLengths.tail_cap C s(v,x) s(u,x)
  linarith

end RegularIndex
end
end Tuza.ColorPlan
