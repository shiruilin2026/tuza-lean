import Tuza.Paired

/-! # Selecting the common-vertex pair on a shared ordinary target (§3.2)

Opposite inputs use both pages of a book. The two resulting pairs on
common pages cannot both carry the key of the edge xy. Consequently
one of them is the pair on ux and uy.
-/

namespace Tuza
open Finset Sym2

/-- Two nonfixed edges on the same page of a book can be avoided
simultaneously by retaining the other page. -/
theorem same_page_avoid {E : Type*} [DecidableEq E] {b : PageGroup E} {d e : E}
    (hb : b.card = 2) (hd : d ∉ fixedEdges b) (he : e ∉ fixedEdges b)
    (hpage : ∃ t ∈ b, d ∈ t ∧ e ∈ t) :
    ∃ t ∈ b, d ∉ t ∧ e ∉ t := by
  obtain ⟨t,ht,hdt,het⟩ := hpage
  obtain ⟨p,q,_,rfl⟩ := card_eq_two.mp hb
  rw [fixed_pair] at hd he
  rcases mem_insert.mp ht with rfl|ht
  · exact ⟨q,by simp,fun h => hd (mem_inter.mpr ⟨hdt,h⟩),
      fun h => he (mem_inter.mpr ⟨het,h⟩)⟩
  obtain rfl := mem_singleton.mp ht
  exact ⟨p,by simp,fun h => hd (mem_inter.mpr ⟨h,hdt⟩),
    fun h => he (mem_inter.mpr ⟨h,het⟩)⟩

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {S T : Finset (Sym2 V)} {b : PageGroup (Sym2 V)}
    {s₀ : S} {t₀ : T} {d : S → Sym2 V} {e : T → Sym2 V}
    {κ : S → Sym2 V} {ℓ : T → Sym2 V} {u x y : V}

/-- The two opposite inputs from one side use both pages. -/
theorem IsFeasible.input_on_page (h : IsFeasible (triangles G) F)
    (hs : {S} ∈ F) (hb : b ∈ books F)
    (hd : ∀ i ≠ s₀, d i ∈ support b)
    (ha : ∀ i ≠ s₀, ∀ i' ≠ s₀, i ≠ i' → Apart (d i) (d i'))
    {t : Finset (Sym2 V)} (ht : t ∈ b) :
    ∃ i ≠ s₀, d i ∈ t := by
  have hc : (univ.erase s₀).card = 2 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_coe,
      triangles_triple G _ ((h.valid _ hs).subset (mem_singleton_self S))]
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (by omega : 1 < (univ.erase s₀).card)
  have hi' := (mem_erase.mp hi).1
  have hj' := (mem_erase.mp hj).1
  obtain ⟨p,hp,hdp⟩ := mem_biUnion.mp (hd i hi')
  obtain ⟨q,hq,hdq⟩ := mem_biUnion.mp (hd j hj')
  obtain ⟨hbf,hbc⟩ := mem_filter.mp hb
  have hpq : p ≠ q := by
    rintro rfl
    obtain ⟨v,hv,hv'⟩ := common_vertex_in_triangle ((h.valid _ hbf).subset hp) hdp hdq
    exact ha i hi' j hj' hij v hv hv'
  have heq : ({p,q} : PageGroup _) = b := eq_of_subset_of_card_le
    (insert_subset hp (singleton_subset_iff.mpr hq)) (by rw [card_pair hpq,hbc])
  rw [← heq,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact ⟨i,hi',hdp⟩
  · exact ⟨j,hj',hdq⟩

/-- If every pair on the same page is forbidden, one such pair must
be on the two demands through the common vertex. -/
theorem ColorPlan.same_page_pair (C : ColorPlan G F) (h : IsFeasible (triangles G) F)
    (hs : {S} ∈ F) (ht : {T} ∈ F) (hb : b ∈ books F)
    (hd : ∀ i ≠ s₀, d i ∈ support b ∧ d i ∉ fixedEdges b)
    (he : ∀ j ≠ t₀, e j ∈ support b ∧ e j ∉ fixedEdges b)
    (had : ∀ i ≠ s₀, ∀ i' ≠ s₀, i ≠ i' → Apart (d i) (d i'))
    (hae : ∀ j ≠ t₀, ∀ j' ≠ t₀, j ≠ j' → Apart (e j) (e j'))
    (hκ : Function.Injective κ) (hℓ : Function.Injective ℓ)
    (hbad : ∀ i ≠ s₀, ∀ j ≠ t₀, (∃ t ∈ b, d i ∈ t ∧ e j ∈ t) →
      (i.val = s(u,x) ∧ j.val = s(u,y)) ∨ (C.Tag s(x,y) (κ i) ∧ C.Tag s(x,y) (ℓ j))) :
    ∃ i ≠ s₀, ∃ j ≠ t₀, (∃ t ∈ b, d i ∈ t ∧ e j ∈ t) ∧ i.val = s(u,x) ∧ j.val = s(u,y) := by
  have hd' {t} (ht' : t ∈ b) := h.input_on_page hs hb (fun i hi => (hd i hi).1) had ht'
  have he' {t} (ht' : t ∈ b) := h.input_on_page ht hb (fun j hj => (he j hj).1) hae ht'
  obtain ⟨p,hp⟩ := (h.valid _ (mem_filter.mp hb).1).nonempty
  obtain ⟨i,hi,hdi⟩ := hd' hp
  obtain ⟨j,hj,hej⟩ := he' hp
  have hpage : ∃ t ∈ b, d i ∈ t ∧ e j ∈ t := ⟨p,hp,hdi,hej⟩
  rcases hbad i hi j hj hpage with hm | ⟨hix,hjy⟩
  · exact ⟨i,hi,j,hj,hpage,hm⟩
  obtain ⟨q,hq,hqdi,_⟩ := same_page_avoid (mem_filter.mp hb).2 (hd i hi).2 (he j hj).2 hpage
  obtain ⟨i',hi',hdi'⟩ := hd' hq
  obtain ⟨j',hj',hej'⟩ := he' hq
  have hpage' : ∃ t ∈ b, d i' ∈ t ∧ e j' ∈ t := ⟨q,hq,hdi',hej'⟩
  rcases hbad i' hi' j' hj' hpage' with hm | ⟨hix',hjy'⟩
  · exact ⟨i',hi',j',hj',hpage',hm⟩
  have heq : (i,j) = (i',j') := Prod.ext (hκ (C.tag_unique h hix hix'))
    (hℓ (C.tag_unique h hjy hjy'))
  cases heq
  exact False.elim (hqdi hdi')

end Tuza
