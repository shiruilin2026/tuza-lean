import Tuza.PairedFan
import Tuza.PageCases
import Tuza.LateRow

/-! # Basic singleton triples without a second long contact (§21) -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Requests Tuza.Tickets
variable {p q d t b : Sym2 V} {U W Z : Edges V}

namespace TripleOne
variable (A : C.TripleOne S e f g r t)
include A

omit A in
theorem one_count (hs : {S} ∈ F) (he : e ∈ S) (B : C.OneBasic e r) : C.basicSize e = 1 := by
  rw [basicSize,← C.card_basicKeys hs he,B,card_singleton]

include h

theorem edges_eq : S = {e,f,g} := (eq_of_subset_of_card_le
    (insert_subset A.long (insert_subset A.left (singleton_subset_iff.mpr A.right)))
    (by rw [triangles_triple G _ ((h.feasible.valid _ A.single).subset (mem_singleton_self _)),
      card_insert_of_notMem (by simp [A.ef,A.eg]),card_pair A.fg])).symm

theorem keep_pair (hf : C.fullTriangles f = C.basicTriangles f)
    (hg : C.fullTriangles g = C.basicTriangles g) (hn : ¬ C.IndependentList S) :
    ∃ T U, C.PatternP S T U := by
  obtain ⟨p,H⟩ := A.first.basic.primary
  obtain ⟨q,J⟩ := A.second.basic.primary
  have ht : SinglePartner F S {f,p,r} := by_contra fun h => hn (.three A hf hg H.basic h)
  have hu : SinglePartner F S {g,q,r} := by_contra fun h => hn (.three A.swap hg hf J.basic h)
  refine ⟨_,_,ht,hu,_,_,h.feasible.occupied_edges (IsFeasible.single_sub A.single A.long),
    ⟨_,_,H.payment h J A.single A.left A.right A.fg⟩,?_⟩
  intro T d k I
  have hd := I.2.2.1
  rw [A.edges_eq h,mem_insert,mem_insert,mem_singleton] at hd
  rcases hd with hd|rfl|rfl
  · exact .inl hd
  · exact .inr (.inl (H.singleton (one_count A.single A.left A.first) (hf ▸ I.full)))
  exact .inr (.inr (J.singleton (one_count A.single A.right A.second) (hg ▸ I.full)))

theorem unchanged (hn : ¬ C.BaseKey f t) : C.fullTriangles f = C.basicTriangles f := by
  rw [(A.short_lists h).1]
  have he : C.baseTriangles f = ∅ := by
    by_contra hh
    obtain ⟨k,B⟩ := base_triangles_nonempty (nonempty_iff_ne_empty.mpr hh)
    exact hn ((A.short_base h B) ▸ B)
  rw [he,union_empty]

theorem addition (J : C.BaseKey f t) :
    ∃ p d, C.Calls p d ∧ {f,p,t} ∈ triangles G ∧ C.baseTriangles f = {{f,p,t}} := by
  obtain ⟨p,d,k,hp,hk,hr,ht⟩ := J
  obtain rfl := C.exterior_tag hk A.mid.basic.1
  have hm := C.mem_baseTriangles.mpr ⟨ht,p,d,_,hp,hr,rfl⟩
  refine ⟨_,_,hp,ht,eq_singleton_iff_unique_mem.mpr ⟨hm,?_⟩⟩
  exact fun _ hu => card_le_one.mp (A.short_lists h).2 _ hu _ hm

theorem other_pair (H : C.Primary e p t) (J : C.Calls q d) (ht : {f,q,t} ∈ triangles G) :
    C.PayTogether {e,p,t} {f,q,t} t := by
  have hn : ({e,p,t} : Edges V) ≠ {f,q,t} := by
    intro he
    have hf : f ∈ ({e,p,t} : Edges V) := by rw [he]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hf
    rcases hf.resolve_left A.ef.symm with hh|hh
    · exact C.tagged_partner_out h.feasible A.single A.long H.triangle
        (a := t) (.inl ⟨H.outer,rfl⟩) (hh ▸ A.left)
    exact H.outer (mem_union_left _ (IsFeasible.single_sub A.single (hh ▸ A.left)))
  refine ⟨act e p,act f q,hn,by simp,by simp,matched_red H.triangle ht hn,?_⟩
  intro K b σ c
  have he := C.nonbase_blue (C.single_nonbase h.feasible A.single A.long)
  have hf := C.nonbase_blue (C.single_nonbase h.feasible A.single A.left)
  exact ⟨fun hx => BlockKit.unpaid_act hx he H.trial.blue,
    fun hx => BlockKit.unpaid_act hx hf (J.blue h.feasible)⟩

end TripleOne
end
end Tuza.ColorPlan
