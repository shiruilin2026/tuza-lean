import Tuza.TailFund

/-! # All dispensable contacts at a single use the same edge. -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)



include h hi

theorem dispense_bases (hs' : {S} ∈ F) (I : C.Incidence S T f p) (hd : C.Dispensable S T) :
    ∃ κ : S → Sym2 V, Function.Injective κ ∧ ∀ j : S, j.val ≠ f → C.BaseKey j.val (κ j) := by
  obtain ⟨hs,P,κ,hp,i,rfl⟩ := hd
  obtain ⟨a,_,r,hr,ht,heq⟩ := I.2.2.2.2
  have hd := (hp.2 i).demand_mem
  rw [heq,mem_insert,mem_insert,mem_singleton] at hd
  have hif : i.val = f := hd.resolve_right (by
    rintro (he|he)
    · exact C.tagged_partner_out h.feasible hs' I.2.2.1 (heq ▸ I.1) ht (he ▸ i.property)
    exact C.red_out h.feasible hr (IsFeasible.single_sub (C.single_ordinary hs')
      (he ▸ i.property)))
  obtain ⟨B,R,D,H⟩ := C.branch_at h hs' hp hi i hs
  have hb (j : S) (hj : j.val ≠ f) : C.BaseKey j.val (κ j) :=
    ⟨_,_,_,H.calls j (fun h => hj (h ▸ hif)),H.tag j,H.red j,H.eq j ▸ (hp.2 j).1⟩
  exact ⟨κ,hp.1,hb⟩

theorem dispense_no_base (hs' : {S} ∈ F) (I : C.Incidence S T f e) (hd : C.Dispensable S T)
    (hp : C.BaseKey f p) : False := by
  obtain ⟨κ,hκ,hb⟩ := dispense_bases h hi hs' I hd
  have hc := triangles_triple G _ ((h.feasible.valid _ hs').subset (mem_singleton_self _))
  obtain ⟨g,hg',m,hm',hgm⟩ := one_lt_card.mp (show 1 < (S.erase f).card by
    rw [card_erase_of_mem I.2.2.1,hc]; omega)
  obtain ⟨hgf,hg⟩ := mem_erase.mp hg'
  obtain ⟨hmf,hm⟩ := mem_erase.mp hm'
  have hfg := hgf.symm
  have hfm := hmf.symm
  let k := κ ⟨g,hg⟩
  let l := κ ⟨m,hm⟩
  have H₁ : C.BaseKey g k := hb _ hgf
  have H₂ : C.BaseKey m l := hb _ hmf
  have hdiff : k ≠ l := fun he => hgm (congrArg Subtype.val (hκ he))
  obtain ⟨a,d,r,ha,hr,hr',ht⟩ := H₁
  obtain ⟨b,e,s,hb,hs,hsr,hu⟩ := H₂
  obtain ⟨q,u,t,hq,hw,hw',hv⟩ := hp
  have H := C.two_base_contacts h hi hs' hg hm hgm ht hu rfl rfl
    ha hb hr' hsr hr hs hdiff
  by_cases hn : k = p
  · have I' := C.two_base_contacts h hi hs' hm I.2.2.1 hfm.symm hu hv rfl rfl
      hb hq hsr hw' hs hw (hn ▸ hdiff.symm)
    obtain rfl := H.symm.unique h.feasible I'
    obtain rfl := ha.same_input hq h.feasible hi
    exact hfg (common_partner_unique h hs' I.2.2.1 hg hv ht hw hr).1
  have I' := C.two_base_contacts h hi hs' hg I.2.2.1 hfg.symm ht hv rfl rfl
    ha hq hr' hw' hr hw hn
  obtain rfl := H.unique h.feasible I'
  obtain rfl := hb.same_input hq h.feasible hi
  exact hfm (common_partner_unique h hs' I.2.2.1 hm hv hu hw hs).1


theorem dispense_unique (hs' : {S} ∈ F) (I : C.Incidence S T f e) (hd : C.Dispensable S T)
    (J : C.Incidence S U g l) (hu : C.Dispensable S U) : g = f := by
  by_contra hn
  obtain ⟨κ,_,hb⟩ := dispense_bases h hi hs' I hd
  exact dispense_no_base h hi hs' J hu (hb ⟨_,J.2.2.1⟩ hn)

end
end Tuza.ColorPlan
