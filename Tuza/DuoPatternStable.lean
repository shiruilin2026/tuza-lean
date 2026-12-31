import Tuza.DuoPrepaidPlan

/-! # Short arms in the two-contact designation case -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex
open Tuza.Requests
open Credits (bit)
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

include h

theorem duo_full_incidence (he : e ∈ X.entry i) (ht : T ∈ C.fullTriangles e) :
    ∃ k, C.Incidence (X.entry i) T e k := by
  obtain ⟨ht,f,hf,r,hr,rfl⟩ := C.mem_fullTriangles.mp ht
  obtain ⟨k,hk⟩ := C.tag_of_red hr
  obtain ⟨a,ha,hfa⟩ := mem_biUnion.mp (mem_sdiff.mp hf).1
  have hb := C.single_edge_blue h.feasible (X.entry_single i) he
  have hn : {X.entry i} ≠ a := by
    rintro rfl
    rw [support_singleton] at hfa
    exact C.tagged_partner_out h.feasible (X.entry_single i) he ht hk hfa
  have hc : C.Contact {e,f,r} := ⟨r,by simp,hr,e,hb,f,hf,rfl,_,C.single_ordinary (X.entry_single i),
    _,ha,hn,by simpa using he,hfa⟩
  exact ⟨_,ht,hc,he,hb,_,hf,_,hr,hk,rfl⟩

theorem duo_open_basic (I : C.Incidence (X.entry i) T e k)
    (hp : SinglePartner F (X.entry i) T) (ho : OpenTriad G F T) :
    T ∈ C.basicTriangles e := by
  obtain ⟨j,_,f,r,A,rfl,_⟩ := X.opposite_site h I hp
  obtain ⟨t,ht,ho⟩ := ho
  rw [mem_insert,mem_insert,mem_singleton] at ht
  obtain rfl := (ht.resolve_left (ne_of_mem_of_not_mem
    (mem_union_left _ (IsFeasible.single_sub A.first A.left)) ho).symm).resolve_left
    (ne_of_mem_of_not_mem (mem_union_left _ (IsFeasible.single_sub A.second A.right)) ho).symm
  exact C.mem_basicTriangles.mpr ⟨A.triad,f,C.single_nonbase h.feasible A.second A.right,
    _,ho,rfl⟩

theorem duo_pattern_stable (A : C.PatternP (X.entry i) T R)
    (ht : OpenTriad G F T) (hr : OpenTriad G F R)
    (hu : ∀ ⦃W g k⦄, C.Incidence (X.entry i) W g k → g = a ∨ W = T ∨ W = R)
    (he : e ∈ X.entry i) (hne : e ≠ a) :
    C.fullTriangles e ⊆ C.basicTriangles e ∧ C.OnlySingles (X.entry i) e := by
  have hh {W} (hW : W ∈ C.fullTriangles e) : SinglePartner F (X.entry i) W ∧
      W ∈ C.basicTriangles e := by
    obtain ⟨k,I⟩ := X.duo_full_incidence h he hW
    rcases (hu I).resolve_left hne with rfl|rfl
    · exact ⟨A.first,X.duo_open_basic h I A.first ht⟩
    exact ⟨A.second,X.duo_open_basic h I A.second hr⟩
  exact ⟨fun _ hW => (hh hW).2,fun _ hW => (hh (C.basic_sub_full _ hW)).1⟩

theorem duo_pattern_one (A : C.ShortDuo (X.entry i) e f g r s)
    (hg : C.fullTriangles g = ∅) (hf : C.fullTriangles f ⊆ C.basicTriangles f)
    (hS : C.OnlySingles (X.entry i) f) :
    ∃ T, C.DuoDuty (X.entry i) T .standard ∧
      K.DuoPlan (X.entry i) (halfRequest T) 17 := by
  obtain ⟨q,H⟩ := A.second.basic.primary
  obtain ⟨Z,hl,hz,hc⟩ := A.duo_head h.feasible
  have hp := hz.trans (duo_rate_cap _)
  have hy := (K.one_demand (S := X.entry i) (h.feasible.occupied_edges
    (IsFeasible.single_sub A.single A.left))).union
    (K.by_length h.feasible A.single A.right ((card_le_card hf).trans A.swap.count_first.le))
  have ht : K.TailCost (X.entry i) (X.entry i) 33 := by
    refine hy.all ?_ (by decide +kernel)
    intro T t k I
    have hm := I.2.2.1
    rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at hm
    exact hm.imp_right fun hh => hh.resolve_right fun he =>
      notMem_empty _ (hg ▸ he ▸ I.full)
  refine ⟨_,⟨⟨f,A.right,H.basic,.inl (by decide +kernel)⟩,hS _ H.basic⟩,
    BlockKit.DuoPlan.lights h.feasible A.single ht.home_at (C.no_lights _) Z hl hp ?_
      (by norm_num)⟩
  intro σ c T t k I _ hn hh
  have hm := I.2.2.1
  rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact False.elim (hc K σ c T k I hn hh)
  · exact .inr ⟨rfl,H.singleton A.swap.count_first (hf I.full)⟩
  exact False.elim (notMem_empty _ (hg ▸ I.full))

end RegularIndex
end
end Tuza.ColorPlan
