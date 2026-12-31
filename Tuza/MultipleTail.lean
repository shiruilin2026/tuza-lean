import Tuza.MultipleMark

/-! # The tail bill of a weak single with at least three additions (§16.1) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


open scoped Classical BigOperators
open Tuza.Credits (bit halfPow)
noncomputable section

theorem basic_sub_full (C : ColorPlan G F) (f : Sym2 V) :
    C.basicTriangles f ⊆ C.fullTriangles f := by
  intro T ht
  obtain ⟨ht,a,ha,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht
  exact C.mem_fullTriangles.mpr ⟨ht,_,C.nonbase_blue ha,r,.inl hr,rfl⟩

theorem two_tests (hc : (C.basicTriangles f).card = 2) :
    ∃ A, C.Tests f A ∧ A.card ≤ 2 ∧ (∀ T ∈ C.basicTriangles f, ∃ p ∈ A, p ∈ T) ∧
      (∀ p ∈ A, ∃ r, {f,p,r} ∈ C.basicTriangles f ∧ {f,p,r} ∈ triangles G) := by
  obtain ⟨T,U,_,hh⟩ := card_eq_two.mp hc
  have hT : T ∈ C.basicTriangles f := by rw [hh]; simp
  have hU : U ∈ C.basicTriangles f := by rw [hh]; simp
  obtain ⟨ht,p,hp,r,hr,rfl⟩ := C.mem_basicTriangles.mp hT
  obtain ⟨hu,q,hq,s,hs,rfl⟩ := C.mem_basicTriangles.mp hU
  refine ⟨{p,q},?_,card_le_two,?_,?_⟩
  · intro a ha
    rw [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨C.nonbase_blue hp,_,.inl hr,ht⟩
    exact ⟨C.nonbase_blue hq,_,.inl hs,hu⟩
  · intro W hw
    rw [hh,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact ⟨p,by simp,by simp⟩
    exact ⟨q,by simp,by simp⟩
  intro a ha
  rw [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact ⟨_,hT,ht⟩
  exact ⟨_,hU,hu⟩

theorem BlockKit.two_and_mark (K : C.BlockKit) (hf : IsFeasible (triangles G) F)
    (he : f ∈ G.edgeSet) (hc : (C.basicTriangles f).card = 2)
    (hu : (C.fullTriangles f).card ≤ 3) (hb : C.baseTriangles f = ∅) :
    3/32 ≤ K.fullChance f := by
  obtain ⟨A,D,ha,hh,ht⟩ := two_tests hc
  have hn : (C.fullTriangles f \ C.basicTriangles f).card ≤ 1 := by
    rw [card_sdiff_of_subset (C.basic_sub_full _)]
    omega
  by_cases hm : (C.fullTriangles f \ C.basicTriangles f).Nonempty
  · obtain ⟨T,hT⟩ := hm
    obtain ⟨hw,hw'⟩ := mem_sdiff.mp hT
    obtain ⟨hw,p,hp,r,hr,rfl⟩ := C.mem_fullTriangles.mp hw
    have hpn : p ∉ bases (F \ C.B) := by
      intro h
      obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp h
      have hi' := C.released_base hi hp hpi
      obtain ⟨d,hd,_⟩ := C.input _ hi'
      have hm := C.mem_baseTriangles.mpr ⟨hw,p,d,r,⟨i,hi',hpi,hd⟩,hr,rfl⟩
      rw [hb] at hm
      exact notMem_empty _ hm
    have hmark : r ∈ C.marks := hr.resolve_left fun ho =>
      hw' (C.mem_basicTriangles.mpr ⟨hw,p,mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,hpn⟩,r,ho,rfl⟩)
    have hpA : p ∉ A := by
      intro hpa
      obtain ⟨s,hs,hs'⟩ := ht _ hpa
      have heq := contact_of_same_red hw hs'
        (show ({f,p,r} : Finset _) = {f,r,p} by rw [pair_comm])
        (show ({f,p,s} : Finset _) = {f,s,p} by rw [pair_comm])
      exact hw' (heq.symm ▸ hs)
    apply K.discount hf D he ha hw hp hmark hpA
    intro U hU
    by_cases hU' : U ∈ C.basicTriangles f
    · exact .inr (hh _ hU')
    exact .inl (card_le_one.mp hn U (mem_sdiff.mpr ⟨hU,hU'⟩) _ hT)
  have hl : 3/32 ≤ halfPow (A.card + 1) :=
    le_trans (by decide +kernel : (3/32 : ℚ) ≤ halfPow 3) (Credits.halfPow_anti (by omega))
  refine (hl.trans (D.chance hf he)).trans (expect_le_expect fun c _ =>
    le_expect univ_nonempty fun σ _ => Credits.bit_le fun hc => ⟨hc.1,?_⟩)
  intro U hU
  obtain ⟨p,hp,hp'⟩ := hh _ (show U ∈ C.basicTriangles f from
    by_contra fun hu => hm ⟨U,mem_sdiff.mpr ⟨hU,hu⟩⟩)
  exact ⟨p,hp',.inl ⟨(D p hp).blue,hc.2 p hp⟩⟩

include h hinj in
theorem MultipleLengths.tail_bill (A : C.MultipleLengths u v x) (K : C.BlockKit)
    (hc : 3 ≤ (C.baseTriangles s(u,x)).card) :
    22 + 44 * (𝔼 c, 𝔼 σ, ((K.payFull s(v,x) σ c).card : ℚ)) ≤ 319/8 := by
  have he := triangle_subset_edges G ((h.feasible.valid _ A.single).subset
    (mem_singleton_self _)) (A.arms h).1
  linarith only [K.two_and_mark h.feasible he A.two (A.few hc).2 (A.no_base h hinj hc),
    K.payFull_mean he]

end
end Tuza.ColorPlan
