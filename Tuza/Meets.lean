import Tuza.MeetsFive
import Tuza.MeetsOrient

/-! # Every contact meets a single (Lemma 3.1, first assertion)

We also allow a block input as the third edge. In particular this
exchange applies to the auxiliary triangles used for reserves in §4.
No uniqueness assumption on the choices of sources is needed.
-/

namespace Tuza
open Finset Sym2

variable {E : Type*} [DecidableEq E] {H : Finset (Finset E)}
  {L : GroupFamily E} {k : PageGroup E} {X Y : Finset E}

private theorem request_hit (h : IsFeasible H L) (hk : k ∈ L)
    (hy : Y.card ≤ 1) (hcore : Disjoint (X ∪ Y) (core L))
    (hall : ∀ v ∈ k, ¬Disjoint (X ∪ Y) v) :
    k.card = 2 ∧ ∃ d ∈ X, d ∈ support k := by
  constructor
  · rcases h.valid k hk with ⟨t,_,rfl⟩ | ⟨t,_,u,_,hne,_,rfl⟩
    · obtain ⟨d,hd,hdt⟩ := not_disjoint_iff.mp (hall _ (mem_singleton_self _))
      exact False.elim (disjoint_left.mp hcore hd
        (mem_biUnion.mpr ⟨_,hk,by simpa using hdt⟩))
    · exact card_pair hne
  · by_contra! hn
    have each (v) (hv : v ∈ k) : ∃ d ∈ Y, d ∈ v := by
      obtain ⟨d,hd,hdv⟩ := not_disjoint_iff.mp (hall _ hv)
      exact ⟨_,(mem_union.mp hd).resolve_left (fun hm =>
        hn _ hm (subset_support hv hdv)),hdv⟩
    obtain ⟨v,hv⟩ := (h.valid _ hk).nonempty
    obtain ⟨d,hd,hdv⟩ := each _ hv
    apply disjoint_left.mp hcore (mem_union_right _ hd)
    refine mem_biUnion.mpr ⟨_,hk,mem_fixed_iff.mpr ⟨subset_support hv hdv,?_⟩⟩
    intro w hw
    obtain ⟨d',hd',hdw⟩ := each _ hw
    exact card_le_one.mp hy _ hd' _ hd ▸ hdw

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {g i : PageGroup (Sym2 V)}
  {T : Finset (Sym2 V)} {e f r : Sym2 V} {u v w : V}

/-- Label the two prescribed edges by their common endpoint. -/
theorem named_contact (ht : T ∈ triangles G) (heq : T = {e,f,r}) :
    ∃ u v w : V, e = s(u,v) ∧ f = s(u,w) ∧ r = s(v,w) ∧ T = tri u v w := by
  have he : e ∈ T := by simp [heq]
  have hf : f ∈ T := by simp [heq]
  have hr : r ∈ T := by simp [heq]
  have h3 := triangles_triple G _ ht
  have hne : e ≠ f ∧ e ≠ r ∧ f ≠ r := by
    rw [heq] at h3
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
    · rw [h,insert_idem] at h3
      exact (by decide : ¬(3 : ℕ) ≤ 2) (h3 ▸ (card_le_two : ({f,r} : Finset _).card ≤ 2))
    · rw [h,pair_comm f r,insert_idem] at h3
      exact (by decide : ¬(3 : ℕ) ≤ 2) (h3 ▸ (card_le_two : ({r,f} : Finset _).card ≤ 2))
    · rw [h,insert_eq_of_mem (mem_singleton_self _)] at h3
      exact (by decide : ¬(3 : ℕ) ≤ 2) (h3 ▸ (card_le_two : ({e,r} : Finset _).card ≤ 2))
  induction e using Sym2.ind with | h u v =>
  obtain ⟨a,b,c,_,_,_,rfl⟩ := (mem_triangles G).mp ht
  obtain ⟨w,hw⟩ := page_form he
  rw [hw,tri_edges,mem_insert,mem_insert,mem_singleton] at hf hr
  rcases hf with hf | hf | hf
  · exact False.elim (hne.1 hf.symm)
  · refine ⟨v,u,w,Sym2.eq_swap,hf,?_,hw.trans (tri_swap _ _ _)⟩
    exact (hr.resolve_left (Ne.symm hne.2.1)).resolve_left (fun he => hne.2.2 (hf.trans he.symm))
  · refine ⟨u,v,w,rfl,hf,?_,hw⟩
    exact (hr.resolve_left (Ne.symm hne.2.1)).resolve_right (fun he => hne.2.2 (hf.trans he.symm))

namespace ColorPlan
variable (C : ColorPlan G F)

/-- On a spoke retain the other page. On a released base rotate the
source, requiring one new edge. -/
private theorem resolve_book (h : IsFeasible (triangles G) F)
    (hg : g ∈ F \ C.B) (hgc : g.card = 2) (he : s(u,v) ∈ C.blue)
    (ht : tri u v w ∈ triangles G) (hr : s(v,w) ∉ occupied (F \ C.B))
    (hf : s(u,w) ∉ support g) :
    ∃ j D, ValidGroup (triangles G) j ∧ Disjoint (tri u v w) (support j) ∧
      support j ⊆ support g ∪ D ∧ D.card ≤ 1 ∧ score {j} = 3 + D.card ∧
      ∀ d ∈ D, s(u,v) ∈ fixedEdges g ∧ d ∈ closings G g ∧ d ∉ core (F \ C.B) := by
  have hv := h.valid _ (mem_sdiff.mp hg).1
  have hr' : s(v,w) ∉ support g := fun he => hr (support_subset_occupied hg he)
  by_cases hfix : s(u,v) ∈ fixedEdges g
  · have hrel : g ∈ C.release := by
      by_contra hn
      exact (mem_sdiff.mp he).2
        (mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨mem_filter.mpr ⟨hg,hgc⟩,hn⟩,hfix⟩)
    obtain ⟨d,hd,hdn⟩ := C.input _ hrel
    have hne : s(v,w) ≠ d := by
      rintro rfl
      have hmem : tri u v v ∈ g := by rw [hv.source_at hgc hfix hd]; simp
      exact (tri_distinct (hv.subset hmem)).2.1 rfl
    obtain ⟨j,hj,hjc,hs,hdj⟩ := hv.orient_away hgc hd ht
      (by simp [tri] : s(v,w) ∈ _) (by simp [hne,hr'])
    refine ⟨j,{d},hj,hdj.symm,?_,by simp,by simp [score_unit,hjc],?_⟩
    · rw [union_comm,singleton_union]
      exact hs
    · intro a ha
      obtain rfl := mem_singleton.mp ha
      exact ⟨hfix,hd,hdn⟩
  · have hav : ∃ t ∈ g, s(u,v) ∉ t := by
      by_contra! hall
      obtain ⟨t,ht⟩ := hv.nonempty
      exact hfix (mem_fixed_iff.mpr ⟨subset_support ht (hall t ht),hall⟩)
    obtain ⟨t,ht',hn⟩ := hav
    refine ⟨{t},∅,.inl ⟨_,hv.subset ht',rfl⟩,?_,by simpa using subset_support ht',
      by simp,by simp [score_single],by simp⟩
    rw [support_singleton,tri_edges,disjoint_insert_left,disjoint_insert_left,disjoint_singleton_left]
    exact ⟨hn,fun hm => hr' (subset_support ht' hm),fun hm => hf (subset_support ht' hm)⟩

/-- Two ordinary books cannot supply the two blue edges of a contact.
The third edge may be any edge outside the ordinary support. -/
theorem no_two_books (h : IsOptimal (triangles G) F) (ht : T ∈ triangles G)
    (heq : T = {e,f,r}) (hr : r ∉ occupied (F \ C.B)) (he : e ∈ C.blue)
    (hf : f ∈ C.blue) (hg : g ∈ books (F \ C.B)) (hi : i ∈ books (F \ C.B))
    (hne : g ≠ i) (heg : e ∈ support g) (hfi : f ∈ support i) : False := by
  obtain ⟨u,v,w,rfl,rfl,rfl,rfl⟩ := named_contact ht heq
  obtain ⟨hgO,hgc⟩ := mem_filter.mp hg
  obtain ⟨hiO,hic⟩ := mem_filter.mp hi
  have hgF := (mem_sdiff.mp hgO).1
  have hiF := (mem_sdiff.mp hiO).1
  have hdis := h.feasible.disjoint hgF hiF hne
  have hvg := h.feasible.valid g hgF
  have hvi := h.feasible.valid i hiF
  obtain ⟨j,D,hj,htj,hjs,hd,hjc,hD⟩ :=
    C.resolve_book h.feasible hgO hgc he ht hr (disjoint_right.mp hdis hfi)
  have ht' : tri u w v ∈ triangles G := by rw [tri_swap_last]; exact ht
  have hr' : s(w,v) ∉ occupied (F \ C.B) := by rw [Sym2.eq_swap]; exact hr
  obtain ⟨k,Q,hk,htk,hks,hq,hkc,hQ⟩ :=
    C.resolve_book h.feasible hiO hic hf ht' hr' (disjoint_left.mp hdis heg)
  rw [tri_swap_last] at htk
  have hdi : Disjoint D (support i) := by
    refine disjoint_left.mpr fun d hm => ?_
    obtain ⟨hfix,hdg,_⟩ := hD d hm
    exact hvg.no_joint_request hgc hfix hdg hvi hic ⟨_,hfi,by simp⟩ hdis
  have hqg : Disjoint Q (support g) := by
    refine disjoint_left.mpr fun d hm => ?_
    obtain ⟨hfix,hdi,_⟩ := hQ d hm
    exact hvi.no_joint_request hic hfix hdi hvg hgc ⟨_,heg,by simp⟩ hdis.symm
  have hdq : Disjoint D Q := by
    refine disjoint_left.mpr fun d hdm hqm => ?_
    obtain ⟨heg',hdg,_⟩ := hD d hdm
    obtain ⟨hfi',hdi',_⟩ := hQ d hqm
    exact h.feasible.distinct_requests hgF hiF hgc hic hne heg' hfi' hdg hdi'
  have hjk : Disjoint (support j) (support k) :=
    (disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hdis,hqg.symm⟩,
      disjoint_union_right.mpr ⟨hdi,hdq⟩⟩).mono hjs hks
  have hn : C.Nonface (tri u v w) := by
    intro l hl hsub
    exact disjoint_left.mp (C.rest_disjoint h.feasible hgO hl) heg (hsub (by simp [tri]))
  have hsize : (D ∪ Q).card ≤ 2 := (card_union_le _ _).trans (by omega)
  obtain ⟨F',ho,hsub,hro,hcore⟩ :=
    C.expose_requests h ht hn (by simp [tri] : s(v,w) ∈ _) hr hsize (by
      intro d hm
      rcases mem_union.mp hm with hm|hm
      · obtain ⟨he',hd',hn'⟩ := hD d hm
        exact ⟨hn',g,hg,hd',_,by simp [tri],he'⟩
      · obtain ⟨hf',hd',hn'⟩ := hQ d hm
        exact ⟨hn',i,hi,hd',_,tip_edge _ _ _,hf'⟩)
  have hgs : support g ⊆ occupied {g,i} := support_subset_occupied (by simp)
  have his : support i ⊆ occupied {g,i} := support_subset_occupied (by simp)
  have hts : tri u v w ⊆ insert s(v,w) (occupied {g,i}) := by
    rw [tri_edges]
    exact insert_subset (mem_insert_of_mem (hgs heg))
      (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem (his hfi))))
  have hav := ho.two_replacements (triangles_triple G) (hsub hgO) (hsub hiO)
    ht hro hj hk hjk htj htk hts
    (Subset.trans hjs (union_subset_union hgs (show D ⊆ D ∪ Q from subset_union_left)))
    (Subset.trans hks (union_subset_union his subset_union_right))
    (by rw [card_union_of_disjoint hdq]; omega)
  unfold Avoidable at hav
  push Not at hav
  obtain ⟨l,hl,hall⟩ := hav
  have hlF := (mem_sdiff.mp hl).1
  obtain ⟨hlc,d,hdD,hdl⟩ := request_hit ho.feasible hlF hq hcore hall
  rw [union_comm D Q] at hcore hall
  obtain ⟨_,q,hqQ,hql⟩ := request_hit ho.feasible hlF hd hcore hall
  obtain ⟨he',hd',_⟩ := hD d hdD
  obtain ⟨hf',hq',_⟩ := hQ q hqQ
  exact ho.no_joint_target ht hro (hsub hgO) (hsub hiO) hlF hne hgc hic hlc he' hf'
    hd' hq' hdl hql

/-- Lemma 3.1, first assertion. This also allows two released bases and
requires no additional hypothesis on which inputs have been selected. -/
theorem all_contacts_meet (h : IsOptimal (triangles G) F) (ht : T ∈ triangles G)
    (hc : C.Contact T) : ∃ S : Finset (Sym2 V), {S} ∈ F ∧ ¬Disjoint T S := by
  obtain ⟨r,_,hr,e,he,f,hf,heq,g,hg,i,hi,hne,heg,hfi⟩ := hc
  have book (j : PageGroup (Sym2 V)) (hj : j ∈ F \ C.B) {a}
      (ha : a ∈ T) (haj : a ∈ support j)
      (hn : ¬∃ S : Finset (Sym2 V), {S} ∈ F ∧ ¬Disjoint T S) :
      j ∈ books (F \ C.B) := by
    refine mem_filter.mpr ⟨hj,?_⟩
    have hjF := (mem_sdiff.mp hj).1
    rcases h.feasible.valid _ hjF with ⟨S,_,rfl⟩|⟨p,_,q,_,hne,_,rfl⟩
    · rw [support_singleton] at haj
      exact False.elim (hn ⟨_,hjF,not_disjoint_iff.mpr ⟨a,ha,haj⟩⟩)
    · exact card_pair hne
  by_contra hn
  exact C.no_two_books h ht heq (C.red_out h.feasible hr) he hf
    (book _ hg (by simp [heq]) heg hn) (book _ hi (by simp [heq]) hfi hn)
    hne heg hfi

end ColorPlan
end Tuza
