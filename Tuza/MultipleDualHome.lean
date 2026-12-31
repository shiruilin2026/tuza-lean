import Tuza.MultipleDual
import Tuza.ShortMark

/-! # One extra marked contact outside the pair on the long demand (§16) -/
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


namespace BlockKit
variable (K : C.BlockKit)

include h in
theorem single_mark_tail (hs : {S} ∈ F) (hf : f ∈ S) (ho : C.exteriorBases f = ∅)
    (hn : (C.fullTriangles f \ C.basicTriangles f).card ≤ 1) :
    K.TailBudget S (fun e _ T => e = f ∧ T ∉ C.basicTriangles f) (11/2) := by
  by_cases hx : (C.fullTriangles f \ C.basicTriangles f).Nonempty
  case neg =>
    refine ⟨fun _ _ => ∅,?_,by norm_num⟩
    rintro c σ T e k I ⟨rfl,ht⟩
    exact False.elim (hx ⟨_,mem_sdiff.mpr ⟨I.full,ht⟩⟩)
  obtain ⟨T,hT⟩ := hx
  obtain ⟨ht,hT'⟩ := mem_sdiff.mp hT
  obtain ⟨ht,p,hp,r,hr,rfl⟩ := C.mem_fullTriangles.mp ht
  have hm : r ∈ C.marks := by
    refine hr.resolve_left fun hout => ?_
    by_cases hb : p ∈ bases (F \ C.B)
    · obtain ⟨j,hj,hpj⟩ := mem_biUnion.mp hb
      have hj' := C.released_base hj hp hpj
      obtain ⟨d,hd,_⟩ := C.input _ hj'
      have he := mem_exteriorBases.mpr ⟨C.mem_baseTriangles.mpr
        ⟨ht,p,d,r,⟨j,hj',hpj,hd⟩,hr,rfl⟩,r,by simp,hout⟩
      exact notMem_empty _ (ho ▸ he)
    exact hT' (C.mem_basicTriangles.mpr ⟨ht,p,mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,hb⟩,r,hout,rfl⟩)
  refine ⟨fun c σ => K.payMark f p r (fun _ => True) σ c,?_,K.grouped_mark h.feasible ht hm⟩
  rintro c σ W e k I ⟨rfl,hw⟩ hu hd
  obtain rfl := card_le_one.mp hn W (mem_sdiff.mpr ⟨I.full,hw⟩) _ hT
  have ha := BlockKit.unpaid_act hu (C.single_edge_blue h.feasible hs hf) hp
  have hh : r ∉ K.buy false σ c := fun hh => hu ⟨r,by simp,.inr hh⟩
  exact disjoint_left.mp hd (by simp : e ∈ _)
    ((K.mark_hits (s := r) (P := fun _ => True) trivial ha).resolve_left hh)

end BlockKit
namespace MultipleLengths
variable (A : C.MultipleLengths u v x) (hg : C.fullTriangles s(u,v) = ∅)
    (ho : C.exteriorBases s(v,x) = ∅) (hn : (C.fullTriangles s(v,x)).card ≤ 3)
include A hg h ho hn

theorem dual_home (K : C.BlockKit) (J : C.TicketSite (tri u v x)) (hr : J.DuoRoles)
    (Z : (V → Bool) → Edges V) (hl : Cut.Reads 21 Z)
    (hc : ∀ σ c T k, C.Incidence (tri u v x) T s(u,x) k → ¬K.secured true σ c T →
      Disjoint T (Z c) → J.Due T true c)
    (hp : 72 * (𝔼 c, ((Z c).card : ℚ)) + lengthPrice C s(u,x) + 11/2 + J.fee + P ≤ 86) :
    K.DuoPlan (tri u v x) (fun _ T => T ∈ C.basicTriangles s(v,x)) P := by
  have he : (C.fullTriangles s(v,x) \ C.basicTriangles s(v,x)).card ≤ 1 := by
    rw [card_sdiff_of_subset (C.basic_sub_full _),A.two]
    omega
  obtain ⟨Y,hY,hq⟩ := (K.by_length h.feasible A.single (A.arms h).2.1 le_rfl).union
    (K.single_mark_tail h A.single (A.arms h).1 ho he)
  refine ⟨J,fun b σ c => if b then Z c else Y c σ,hr,fun _ => hl,?_,?_⟩
  · simp only [markBill,Bool.false_eq_true,↓reduceIte,Fintype.expect_const]
    unfold lengthPrice at hp
    linarith only [hp,hq]
  rintro (_|_) σ c T e k I hd hu ha
  · by_cases ht : T ∈ C.basicTriangles s(v,x)
    · exact .inr ht
    exact (hY c σ T e k I ((where_paid hg I).imp_right fun hh => ⟨hh,ht⟩) hu ha).elim
  rcases where_paid hg I with rfl|rfl
  · exact .inl (hc σ c T k I hu ha)
  exact .inr (I.basic ((I.at_outer h.feasible hu).1.resolve_right
    fun H => notMem_empty _ (ho ▸ I.option H)))

end MultipleLengths
end
end Tuza.ColorPlan
