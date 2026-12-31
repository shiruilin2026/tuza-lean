import Tuza.PairMediumChord
import Tuza.ThreeNonbaseChord
import Tuza.BaseRequests

/-! # The input at a blocked end of the one-chord path (§5)

A base witness on bx cannot use either of the middle witnesses on bz
or cz as its input. The case through c uses the omitted-edge condition.
Through z, the two exposed contacts would give a profitable replacement
of the single bcz.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z u v p q : V} {d f r s : Sym2 V} {i : PageGroup (Sym2 V)}

private theorem closing_spoke (hf : IsFeasible (triangles G) F)
    (hi : i ∈ C.release) (hfi : s(x,u) ∈ fixedEdges i) (hdi : d ∈ closings G i)
    (hq : q ∈ d) : u ≠ q ∧ s(q,u) ∈ support i ∧ C.OrdinarySpoke s(q,u) := by
  obtain ⟨hio,hic⟩ := mem_filter.mp (C.ordinary hi)
  have hiF := (mem_sdiff.mp hio).1
  have hv := hf.valid i hiF
  obtain ⟨huq,hsp⟩ := hv.base_to_tip hic hfi hdi (by simp : u ∈ s(x,u)) hq
  have hxq := (hv.base_to_tip hic hfi hdi (by simp : x ∈ s(x,u)) hq).1
  rw [Sym2.eq_swap] at hsp
  refine ⟨huq,hsp,i,C.ordinary hi,hsp,?_⟩
  intro hm
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hm
  obtain rfl := hf.owner (mem_sdiff.mp hj).1 hiF (fixed_subset _ hj') hsp
  have hsize := hv.fixed_card (triangles_triple G)
  rw [ite_eq_left hic] at hsize
  have heq := card_le_one.mp (by omega : (fixedEdges j).card ≤ 1) _ hj' _ hfi
  rw [Sym2.eq_iff] at heq
  grind only

namespace ThreeFrame
variable (M : C.ThreeFrame E a b c x y z) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) (L : C.OmittedSet E)
    (W : C.BaseOption b x u d r)

include M h W in
private theorem end_source (hi : i ∈ C.release) (hfi : f ∈ fixedEdges i)
    (hdi : d ∈ closings G i) (heq : tri b x u = {s(b,x),f,r})
    (hq : q ∈ d) (hbq : s(b,q) ∈ tri b c z) : f = s(x,u) ∧ r = s(b,u) := by
  rcases W.ends_data heq with ⟨rfl,_⟩|hh
  · obtain ⟨hio,hic⟩ := mem_filter.mp (C.ordinary hi)
    have hiF := (mem_sdiff.mp hio).1
    have hsp := ((h.feasible.valid _ hiF).base_to_tip hic hfi hdi
      (by simp : b ∈ s(b,u)) hq).2
    have hne : i ≠ {tri b c z} := by rintro rfl; simp at hic
    exact False.elim (disjoint_left.mp (h.feasible.disjoint hiF M.bcz hne) hsp
      (by simpa using hbq))
  exact hh

include M h hinj L W in
theorem end_input_c : c ∉ d := by
  intro hc
  obtain ⟨f,⟨i,hi,hfi,hdi⟩,heq⟩ := W.data
  obtain ⟨rfl,rfl⟩ := M.end_source h W hi hfi hdi heq hc (by simp [tri])
  obtain ⟨_,hsp,_,_,_,hn⟩ := closing_spoke h.feasible hi hfi hdi hc
  have hiO := (mem_filter.mp (C.ordinary hi)).1
  have hbu : G.Adj b u := triangle_subset_edges G W.triangle (tip_edge _ _ _)
  have hT := triangle_mem G (triangle_subset_edges G M.abc (by simp [tri] : s(b,c) ∈ _))
    (h.feasible.support_edge (mem_sdiff.mp hiO).1 hsp) hbu.symm
  rw [tri_edges] at hT
  obtain ⟨_,hk⟩ := W.tag
  exact L.not_loose h hinj M.bc (.inr ⟨support_subset_occupied hiO hsp,hn⟩) hT hk

include M h hinj L W in
theorem end_input_middle (ho : IsOptimal (triangles G) H) (hsub : F \ C.B ⊆ H)
    (hr : r ∉ occupied H) (hd : d ∉ core H)
    (hu : u ∉ sixPoints a b c x y z) (hp : p = b ∨ p = c)
    (wv : C.OpenTip p z v s) (hv : v ∉ sixPoints a b c x y z)
    (hs : s ∉ occupied H) (hsred : C.Red s) : d ∉ tri p z v := by
  intro hm
  have hb : b ∉ d := W.input_away_from h.feasible M.abx (by simp [tri])
    ⟨s(a,b),by simp [tri],by simp⟩
  have hp' : p ∉ d := by rcases hp with rfl|rfl; exact hb; exact M.end_input_c h hinj L W
  have he : d = s(z,v) := by
    rw [tri_edges,mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with rfl|hh|rfl
    · exact False.elim (hp' (by simp))
    · exact hh
    · exact False.elim (hp' (by simp))
  subst d
  obtain ⟨f,⟨i,hi,hfi,hdi⟩,heq⟩ := W.data
  obtain ⟨rfl,rfl⟩ := M.end_source h W hi hfi hdi heq (by simp : z ∈ s(z,v))
    (by simp [book_sides])
  obtain ⟨huv,hvu,hspv⟩ := closing_spoke h.feasible hi hfi hdi (by simp : v ∈ s(z,v))
  obtain ⟨_,hzu,hspz⟩ := closing_spoke h.feasible hi hfi hdi (by simp : z ∈ s(z,v))
  have hiO := (mem_filter.mp (C.ordinary hi)).1
  have hbu : G.Adj b u := triangle_subset_edges G W.triangle (tip_edge _ _ _)
  have hsv : s = s(p,v) := wv.side.resolve_right fun hh =>
    W.off_red (hh ▸ hsred)
  subst s
  rcases hp with rfl|rfl
  · have hb' : G.Adj p v := triangle_subset_edges G wv.triangle (tip_edge _ _ _)
    have hT := triangle_mem G (h.feasible.support_edge (mem_sdiff.mp hiO).1 hvu)
      hbu.symm hb'
    rw [tri_edges,Sym2.eq_swap (a := u) (b := p),Sym2.eq_swap (a := v) (b := p)] at hT
    obtain ⟨_,hk⟩ := W.tag
    obtain ⟨_,hl⟩ := wv.classed
    exact C.no_two_loose h hspv.nonbase hT hk hl
  have hS := (h.feasible.valid _ M.bcz).subset (mem_singleton_self _)
  have hT := triangle_mem G (triangle_subset_edges G hS (tip_edge b p z))
    (h.feasible.support_edge (mem_sdiff.mp hiO).1 hzu) hbu.symm
  have hU := wv.triangle
  have hn := M.nodup
  simp at hn
  have hdis : Disjoint (tri b z u) (tri p z v) := outside_separate
    (by simp) (by simp) (by simp) (by simp) hu hv
    (by rw [ne_eq,Sym2.eq_iff]; grind only) (.inl huv)
  rw [tri_edges] at hT hU
  rw [tri_edges,tri_edges] at hdis
  exact (mem_closings.mp hdi).2.1 (ho.same_spoke_book (triangles_triple G)
    (hsub (C.single_ordinary M.bcz)) (tip_edge _ _ _) (by simp [tri])
    hT hU hdis hr hs (hspz.off_core ho.feasible hsub) hd (hsub hiO) hzu)

end ThreeFrame
end Tuza.ColorPlan
