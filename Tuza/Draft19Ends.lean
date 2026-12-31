import Tuza.Draft19Clients

/-! ## Orienting a common D′ request with zero, one or two exterior uses -/
namespace Tuza.ColorPlan.Draft19
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g k r : Sym2 V}
namespace Batch
variable {J : Type*} [Fintype J] (B : Batch C J) (h : IsOptimal (triangles G) F)
    {i j k : J}

omit [Fintype J] in
theorem registered (i : J) (hi : (B.row i).outer = true) :
    C.LightEligible (B.single i) (B.contact i) ∧
      ∃ q ∈ B.request i, q ∈ B.contact i := by
  obtain ⟨p,H⟩ := (B.row i).exterior hi
  obtain ⟨_,_,M⟩ := H.payment
  exact ⟨H.light,_,M.left,M.right⟩

def aligned (i : J) (N : C.Nomination) :=
  ∀ T : B.pairs, let L := B.ends h T
    (i = L.left → N.PairedAt L.r L.u L.w L.v) ∧
    (i = L.right → N.PairedAt L.r L.w L.u L.z)

include h

theorem locate (i : B.exposed) (T : B.pairs) (ht : B.request i.val = T.val) :
    ∃ N : C.Nomination, N.contact = B.contact i.val ∧ N.demand ∈ B.single i.val ∧
      N.role = .prime ∧ N.paired = true ∧ B.aligned h i.val N := by
  let L := B.ends h T
  have uniq (U : B.pairs) (he : i.val = (B.ends h U).left ∨ i.val = (B.ends h U).right) :
      U = T := by
    apply Subtype.ext
    rcases he with he|he
    · exact (B.ends h U).fst.symm.trans ((congrArg B.request he).symm.trans ht)
    exact (B.ends h U).snd.symm.trans ((congrArg B.request he).symm.trans ht)
  obtain ⟨hu,e,h₁,h₂⟩ := B.registered i.val (mem_filter.mp i.property).2
  rw [ht,←L.basic] at h₁
  rcases B.either_end h T ht with he|he
  · have hv : B.single i.val = tri L.r L.u L.v := (congrArg B.single he).trans L.first
    rw [hv] at hu
    have ht' : (C.basicTriangles (B.short L.right)).card ≤ 1 := (B.row L.right).sole
    rw [L.rshort] at ht'
    obtain ⟨N,hN,hc,hd⟩ := L.pair.nominate h hu h₁ h₂ (L.pair.swap.only_key h.feasible ht')
    refine ⟨N,hc,hv.symm ▸ hd,hN.prime,hN.paired,?_⟩
    intro U
    constructor
    · intro H
      obtain rfl := uniq U (.inl H)
      exact hN
    intro H
    obtain rfl := uniq U (.inr H)
    exact (L.ne (he.symm.trans H)).elim
  have hv : B.single i.val = tri L.r L.w L.z := (congrArg B.single he).trans L.second
  rw [hv] at hu
  have ht' : (C.basicTriangles (B.short L.left)).card ≤ 1 := (B.row L.left).sole
  rw [L.lshort] at ht'
  rw [tri_swap_last] at h₁
  obtain ⟨N,hN,hc,hd⟩ := L.pair.swap.nominate h hu h₁ h₂ (L.pair.only_key h.feasible ht')
  refine ⟨N,hc,hv.symm ▸ hd,hN.prime,hN.paired,?_⟩
  intro U
  constructor
  · intro H
    obtain rfl := uniq U (.inl H)
    exact (L.ne (H.symm.trans he)).elim
  intro H
  obtain rfl := uniq U (.inr H)
  exact hN

theorem nominate (i : B.exposed) :
    ∃ N : C.Nomination, N.contact = B.contact i.val ∧ N.demand ∈ B.single i.val ∧
      N.role = .prime ∧ (N.paired = true ↔ B.request i.val ∈ B.pairs) ∧ B.aligned h i.val N := by
  by_cases ht : B.request i.val ∈ B.pairs
  · obtain ⟨N,hc,hd,hp,hq,ha⟩ := B.locate h i ⟨_,ht⟩ rfl
    exact ⟨N,hc,hd,hp,iff_of_true hq ht,ha⟩
  have he := (B.registered i.val (mem_filter.mp i.property).2).1
  have H : C.LightContact (B.contact i.val) := ⟨_,(B.row i.val).single,he⟩
  obtain ⟨N,hc,hr⟩ := H.nominate h.feasible
  have hf := N.free (by simp [hr,TicketRole.conditional])
  obtain ⟨e,he,hw,_⟩ := he
  obtain ⟨hw,_⟩ := mem_exteriorBases.mp hw
  obtain ⟨_,_,_,_,_,_,hh⟩ := C.mem_baseTriangles.mp hw
  have hd := N.own_demand h.feasible (B.row i.val).single he (by rw [hc,hh]; simp)
  refine ⟨Nomination.prime N.use hf,hc,hd ▸ he,rfl,
    iff_of_false (by change false ≠ true; decide) ht,?_⟩
  intro T
  constructor
  · intro H
    exact (ht (((congrArg B.request H).trans (B.ends h T).fst).symm ▸ T.property)).elim
  intro H
  exact (ht (((congrArg B.request H).trans (B.ends h T).snd).symm ▸ T.property)).elim

def use (i : B.exposed) := (B.nominate h i).choose

theorem use_spec (i : B.exposed) :
    (B.use h i).contact = B.contact i.val ∧ (B.use h i).demand ∈ B.single i.val ∧
      (B.use h i).role = .prime ∧
      ((B.use h i).paired = true ↔ B.request i.val ∈ B.pairs) ∧
      B.aligned h i.val (B.use h i) := (B.nominate h i).choose_spec

theorem use_unique : Function.Injective (fun i => (B.use h i).contact) := by
  intro i j he
  change (B.use h i).contact = (B.use h j).contact at he
  exact Subtype.ext (B.unique ((B.use h i).owner h.feasible (B.row i.val).single
    (B.use_spec h i).2.1 (B.row j.val).single (B.use_spec h j).2.1
    (he.symm ▸ (B.use h j).mem_demand)))

/-- Each endpoint of a paired request consumes exactly one client. -/
theorem pair_count : 2 * B.pairs.card + B.singlesLeft.card = Fintype.card J := by
  let Pa := univ.filter fun i => B.request i ∈ B.pairs
  have hp : Pa.card = 2 * B.pairs.card := by
    have he := card_eq_sum_card_fiberwise (s := Pa) (t := B.pairs) (f := B.request)
      (fun _ hi => (mem_filter.mp hi).2)
    rw [he]
    have two (t : Edges V) (ht : t ∈ B.pairs) :
        (Pa.filter fun i => B.request i = t).card = 2 := by
      let T : B.pairs := ⟨t,ht⟩
      let L := B.ends h T
      have hf : Pa.filter (fun i => B.request i = t) = {L.left,L.right} := by
        ext i
        rw [mem_filter,mem_insert,mem_singleton]
        refine ⟨fun hi => B.either_end h T hi.2,?_⟩
        intro hi
        have hh : B.request i = t := by rcases hi with rfl|rfl; exact L.fst; exact L.snd
        exact ⟨mem_filter.mpr ⟨mem_univ _,hh.symm ▸ ht⟩,hh⟩
      rw [hf,card_pair L.ne]
    rw [sum_congr rfl two]
    simp [mul_comm]
  rw [← hp,singlesLeft]
  exact (card_filter_add_card_filter_not _).trans card_univ

end Batch
end
end Tuza.ColorPlan.Draft19
