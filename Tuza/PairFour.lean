import Tuza.PairDirect
import Tuza.PairNonbase
import Tuza.BaseOptions

/-! # The four-witness exchange with one released base (§5) -/

namespace Tuza.ColorPlan.PairFrame
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E S : Finset (Sym2 V)}
    {a b c x y u v t w p q : V} {d e r : Sym2 V} {U : PageGroup (Sym2 V)}
    (M : C.PairFrame E a b c x y)
include M

theorem pair_deleted (hsub : F \ C.B ⊆ H) : DeletedSingles (pairGroups a b c x y) H :=
  ⟨M.removed_sub.trans hsub,by simp [pairGroups]⟩

/-- If the input touches c the source itself must supply bc, and
then retaining the page that avoids bc suffices. -/
theorem four_score {Q} (ho : IsOptimal (triangles G) H) (hsub : F \ C.B ⊆ H)
    (R : BaseOpening G H U S e d) (he : e ∈ occupied (pairGroups a b c x y))
    (hd : Disjoint S (tri a b c)) (hdw : d ≠ s(b, c))
    (hw : Prepared G H (pairGroups a b c x y) {tri a b c,S} Q 3)
    (hdq : d ∈ Q.biUnion id → s(b, c) ∈ support U) : False := by
  have L := M.pair_deleted hsub
  have hn := M.bc.off_core ho.feasible hsub
  have hp : IsPacking (triangles G) {tri a b c,S} :=
    ((empty_packing _).insert R.triangle (by simp)).insert M.abc (by simpa using hd.symm)
  have hne : tri a b c ≠ S := fun hh =>
    disjoint_right.mp hd (tip_edge _ _ _) (hh ▸ tip_edge _ _ _)
  have hocc (f) (hf : f ∈ ({tri a b c,S} : Finset _).biUnion id) (hfo : f ∈ occupied H) :
      f ∈ occupied (pairGroups a b c x y) ∨ f ∈ fixedEdges U ∨ f = s(b, c) := by
    simp only [biUnion_insert,singleton_biUnion,id_eq,mem_union] at hf
    rcases hf with hf|hf
    · exact (main_edges hf).imp_right Or.inr
    rcases R.old _ hf hfo with rfl|hh
    · exact .inl he
    · exact .inr (.inl hh)
  by_cases hm : d ∈ Q.biUnion id
  · refine ho.batch_source_spoke (triangles_triple G) L.1 R.book (L.not_book R.book)
      (hdq hm) hn hp hw.pack hw.clear hocc hw.paid ?_ ?_
    · rw [M.removed_cost.2,card_pair hne,hw.size]
    · exact .inl (by rw [card_pair hne,M.removed_cost.1])
  refine ho.four_base_batch L.1 L.2 M.removed_cost.1 R.book (L.not_book R.book)
    R.closing R.off hn ?_ hm hp (card_pair hne) hw.pack hw.size hw.clear hocc hw.paid
  simp only [biUnion_insert,singleton_biUnion,id_eq,mem_union]
  intro hh
  exact R.off (L.core_mem ((main_edges (hh.resolve_right R.away)).resolve_right hdw))

/-- Either left demand may be on the source base. The last tip
can be the internal tip x of the fan forced by a loose cross. -/
theorem prepare_four (hpq : (p = b ∧ q = a) ∨ (p = a ∧ q = b))
    (hu : u ∉ ({a,b,c,x,y} : Finset V)) (hv : v ∉ ({a,b,c,x,y} : Finset V))
    (ht : t ∉ ({a,b,c,x,y} : Finset V)) (hw : w ∉ ({a,b,c,x,y} : Finset V) ∨ w = x)
    (wv : AtDemand G H (pairGroups a b c x y) q x v)
    (wt : AtDemand G H (pairGroups a b c x y) a y t)
    (ww : AtDemand G H (pairGroups a b c x y) c y w)
    (huv : u ≠ v) (hut : p ≠ a ∨ u ≠ t) (hvt : q ≠ a ∨ v ≠ t) (htw : t ≠ w) :
    Disjoint (tri p x u) (tri a b c) ∧
      Prepared G H (pairGroups a b c x y) {tri a b c,tri p x u}
        {tri c y w,tri a y t,tri q x v} 3 := by
  have hn := M.nodup
  simp at hn
  have ma : a ∈ ({a,b,c,x,y} : Finset V) := by simp
  have mb : b ∈ ({a,b,c,x,y} : Finset V) := by simp
  have mc : c ∈ ({a,b,c,x,y} : Finset V) := by simp
  have mx : x ∈ ({a,b,c,x,y} : Finset V) := by simp
  have my : y ∈ ({a,b,c,x,y} : Finset V) := by simp
  have mp : p ∈ ({a,b,c,x,y} : Finset V) := by simp; grind only
  have mq : q ∈ ({a,b,c,x,y} : Finset V) := by simp; grind only
  have hA := on_triangle ma mb mc
  have ds {i j : V} (hh : i = a ∨ i = b) (hj : j ∉ ({a,b,c,x,y} : Finset V)) :
      Disjoint (tri i x j) (tri a b c) :=
    outside_clear hj hA (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  refine ⟨ds (by grind only) hu,?_⟩
  have hQ : Prepared G H (pairGroups a b c x y) {tri a b c,tri p x u} ∅ 0 := .empty
  have hQ := hQ.add wv (by
    simp only [forall_mem_insert,mem_singleton,forall_eq]
    exact ⟨ds (by grind only) hv,outside_separate mq mx mp mx hv hu
      (by rw [ne_eq,Sym2.eq_iff]; grind only) (.inl huv.symm)⟩) (by simp)
  have hQ := hQ.add wt (by
    simp only [forall_mem_insert,mem_singleton,forall_eq]
    exact ⟨outside_clear ht hA
        (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only),
      outside_separate ma my mp mx ht hu (by rw [ne_eq,Sym2.eq_iff]; grind only)
        (by grind only)⟩) (by
    simp only [forall_mem_insert,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    exact outside_separate ma my mq mx ht hv (by rw [ne_eq,Sym2.eq_iff]; grind only)
      (by grind only))
  rcases hw with hw|rfl
  · refine hQ.add ww ?_ ?_
    · simp only [forall_mem_insert,mem_singleton,forall_eq]
      refine ⟨outside_clear hw hA ?_,outside_separate mc my mp mx hw hu ?_ (.inr (by grind only))⟩
      · simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only
      · rw [ne_eq,Sym2.eq_iff]; grind only
    · simp only [forall_mem_insert,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
      exact ⟨outside_separate mc my ma my hw ht (by rw [ne_eq,Sym2.eq_iff]; grind only)
        (.inl htw.symm),outside_separate mc my mq mx hw hv
        (by rw [ne_eq,Sym2.eq_iff]; grind only) (.inr (by grind only))⟩
  have hi := on_triangle mc my mx
  refine hQ.add ww ?_ ?_
  · simp only [forall_mem_insert,mem_singleton,forall_eq]
    refine ⟨?_,(outside_clear hu hi ?_).symm⟩
    · simp only [tri,disjoint_insert_left,disjoint_singleton_left,mem_insert,
        mem_singleton,Sym2.eq_iff]; grind only
    · simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only
  · simp only [forall_mem_insert,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    refine ⟨(outside_clear ht hi ?_).symm,(outside_clear hv hi ?_).symm⟩ <;>
      simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff] <;> grind only

end Tuza.ColorPlan.PairFrame
