import Tuza.MultipleSpokeReceipt

/-! # Direct short-demand purchases and clearance of long contacts (§16) -/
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

theorem buy_short (K : C.BlockKit) (hx : C.exteriorOptions s(v,x) = ∅)
    (hp : tailPrice C s(v,x) s(u,x) + 72 * rate (1 + (C.exteriorBases s(u,x)).card) + P ≤ 86) :
    K.DuoPlan (tri u v x) (RegularIndex.headSet (C.basicTriangles s(v,x))) P := by
  have hu : C.basicTriangles s(u,x) ∪ C.exteriorBases s(u,x) ⊆ C.fullTriangles s(u,x) :=
    union_subset (C.basic_sub_full _) (fun _ ht =>
      base_sub_full h.feasible C _ (mem_exteriorBases.mp ht).1)
  obtain ⟨Z,hz,hfee,hd⟩ := duo_purchase h.feasible A.single (A.arms h).2.1 hu
  have hcost := hfee.trans (mul_le_mul_of_nonneg_left
    (duo_rate (card_union_le _ _)) (by norm_num))
  rw [A.short] at hcost
  refine BlockKit.DuoPlan.lights h.feasible A.single (A.home h hinj hg K)
    (no_lights C _) Z hz hcost ?_ (by linarith only [hp])
  intro σ c T e k I _ hn hdis
  have hy := (I.at_outer h.feasible hn).1
  rcases where_paid hg I with rfl|rfl
  · exact (hd K σ c T (mem_union.mpr (hy.imp I.basic I.option)) hn hdis).elim
  rcases hy with hy|hy
  · exact .inr ⟨rfl,I.basic hy⟩
  exact (notMem_empty _ (hx ▸ mem_exteriorOptions.mpr hy)).elim

end MultipleLengths

namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}

open MultipleLengths
include h

theorem basic_guarded (he : X.entry i = S) (hf : f ∈ S)
    (hg : ∀ ⦃T g t⦄, C.CommonContact S T f g t → t ∉ extended G F →
      ¬ C.Dispensable T {f,g,t}) : X.AllowedHeads i (C.basicTriangles f) := by
  intro T ht e k I hd
  obtain ⟨ht,g,hg',t,ho,rfl⟩ := C.mem_basicTriangles.mp ht
  rintro ⟨j,_,hj,hm,hD⟩
  obtain ⟨p,hp,hpU⟩ := not_disjoint_iff.mp hm
  rw [mem_insert,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact (hj (X.away h hpU (by rw [he]; exact hf))).elim
  · exact (hg ⟨he ▸ X.entry_single _,X.entry_single j,
      fun hu => hj (X.entry.injective (he.trans hu).symm),hf,hpU,.inl ho,ht⟩ ho hD).elim
  exact (ho (mem_union_left _ (IsFeasible.single_sub (X.entry_single _) hpU))).elim

variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅)
include he A hinj

theorem multiple_long (hy : 2 ≤ (C.exteriorBases s(u,x)).card) :
    X.AllowedHeads i (C.basicTriangles s(v,x)) :=
  X.basic_guarded h he (A.arms h).1 (fun _ _ _ => A.long_indispensable h hinj hy)

theorem multiple_short (hx : 1 ≤ (C.exteriorBases s(v,x)).card) :
    X.AllowedHeads i (C.basicTriangles s(u,x)) :=
  X.basic_guarded h he (A.arms h).2.1 (fun _ _ _ => A.short_indispensable h hinj hx)

theorem multiple_join (hc : X.AllowedHeads i (C.basicTriangles s(v,x)))
    (H : K.DuoPlan (tri u v x) (headSet (C.basicTriangles s(v,x)))
      (X.headCost D L i (C.basicTriangles s(v,x)))) :
    X.MarkPageBill K P D L i 86 := by
  refine X.finish_set K P D L he H (X.set_bill h hinj K P D L ?_ hc)
  rw [he]
  exact fun _ ht => ⟨A.partners h ht,_,(A.arms h).1,ht⟩

include hg

theorem multiple_probe (B : C.Primary s(u,x) p r) (hb : C.OrdinarySpoke p)
    (hc : X.AllowedHeads i (C.basicTriangles s(v,x)))
    (hp : tailPrice C s(v,x) s(u,x) + 18 + (C.exteriorBases s(u,x)).card * (5:ℚ) +
      X.headCost D L i (C.basicTriangles s(v,x)) ≤ 86) :
    X.MarkPageBill K P D L i 86 :=
  X.multiple_join h hinj K P D L he A hc (A.probe_plan h hinj hg B hb K hp)

theorem multiple_direct (hx : C.exteriorOptions s(v,x) = ∅)
    (hc : X.AllowedHeads i (C.basicTriangles s(v,x)))
    (hp : tailPrice C s(v,x) s(u,x) + 72 * rate (1 + (C.exteriorBases s(u,x)).card) +
      X.headCost D L i (C.basicTriangles s(v,x)) ≤ 86) :
    X.MarkPageBill K P D L i 86 :=
  X.multiple_join h hinj K P D L he A hc (A.buy_short h hinj hg K hx hp)

end RegularIndex
end
end Tuza.ColorPlan
