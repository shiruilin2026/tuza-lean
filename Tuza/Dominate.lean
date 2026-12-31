import Tuza.DominateTrade

/-! # A page forced at a neighboring single (Lemma 6.3)

The first single only needs a basic spoke witness and a tagged contact.
The neighboring single supplies a regular choice, which must use a
spoke on the opposite page except when that single contains yd.
-/
namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {T R : Finset (Sym2 V)} {m w r k : Sym2 V} {x y z d : V}
    {P : PageGroup (Sym2 V)}

namespace Neighbor
variable (J : C.Neighbor x y z d P T m R w r k)
include J

/-- The three spoke requests cannot be satisfied simultaneously. -/
theorem blocked (h : IsOptimal (triangles G) F) :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧
      ¬ Avoidable H (insert s(x,d) (R.erase m)) := by
  obtain ⟨e,he,hew,hem,l,⟨g,hg,t,ht,hZ⟩,hl,hl'⟩ := J.select h.feasible
  have htag : C.Tag s(z,d) s(z,d) := .inl ⟨J.exterior,rfl⟩
  obtain ⟨H,ho,hsub,hr,hd,ht'⟩ := C.expose_three_tags h J.tag htag ht
    (J.key_ne h.feasible) hl.symm hl'.symm
  refine ⟨H,ho,hsub,?_⟩
  let D : GroupFamily (Sym2 V) := {{tri x y z},{T}}
  let W : Finset (Sym2 V) := {s(y,z),w,r}
  let Q := ({R,tri x z d,W} : Finset (Finset (Sym2 V)))
  let X := insert s(x,d) (R.erase m)
  have hs := hsub (C.single_ordinary J.single)
  have hT := hsub (C.single_ordinary J.regular.single)
  have hD : D ⊆ H := insert_subset hs (singleton_subset_iff.mpr hT)
  have hST : ({tri x y z} : PageGroup _) ≠ {T} := fun heq => J.sep (singleton_injective heq)
  have hD6 : score D = 6 := by
    rw [show D = {{tri x y z}} ∪ {{T}} by simp [D],score_union
      (disjoint_singleton_left.mpr (by simpa using hST)),score_single,score_single]
  have hx : (insert s(x,d) (R.erase m)).card ≤ 3 :=
    (card_insert_le _ _).trans (by rw [J.regular.count])
  obtain ⟨hd₁,hd₂,hd₃⟩ := J.distinct_triangles h.feasible
  have hq : IsPacking (triangles G) Q := by
    refine IsPacking.insert ?_ J.regular.triangle (by simp [W,hd₁,hd₂])
    refine IsPacking.insert ?_ J.witness (by simpa [W] using hd₃)
    exact (empty_packing _).insert J.contact (by simp)
  have neq {p q : Finset (Sym2 V)} {a} (ha : a ∈ p) (hd : Disjoint p q) : p ≠ q :=
    fun heq => disjoint_left.mp hd ha (heq ▸ ha)
  have hq3 : Q.card = 3 := by
    simp [Q,W,neq J.regular.chosen hd₁,neq J.regular.chosen hd₂,neq (tip_edge _ _ _) hd₃]
  have hsd : tri x y z ⊆ occupied D := IsFeasible.single_sub (by simp [D])
  have htd : T ⊆ occupied D := IsFeasible.single_sub (by simp [D])
  have heq : Q.biUnion id = R ∪ (tri x z d ∪ W) := by simp [Q]
  have hfree (a) (ha : a ∈ Q.biUnion id) (hao : a ∈ occupied H) :
      a ∈ occupied D ∨ a ∈ X := by
    rw [heq] at ha
    rcases mem_union.mp ha with hR|ha
    · by_cases hm : a = m
      · exact .inl (htd (hm.symm ▸ J.regular.unused))
      exact .inr (mem_insert_of_mem (mem_erase.mpr ⟨hm,hR⟩))
    simp only [W,book_sides,mem_union,mem_insert,mem_singleton] at ha
    rcases ha with (rfl|rfl|rfl)|rfl|rfl|rfl
    · exact .inl (hsd (tip_edge _ _ _))
    · exact .inr (mem_insert_self _ _)
    · exact False.elim (hd hao)
    · exact .inl (hsd (by simp [tri]))
    · exact .inl (htd J.demand)
    · exact False.elim (hr hao)
  refine ho.last_witness (triangles_triple G) hD hq hfree (by rw [hD6,hq3]; omega) hZ
    (C.retain_nonbase ho.feasible hsub (Subset.refl _) hg) ?_ ?_
  · rw [heq]
    exact fun hm => (mem_union.mp hm).elim
      (disjoint_left.mp (ho.feasible.disjoint_parts hD) (htd he))
      (J.demand_clear h.feasible he hew hem)
  · rw [heq]
    exact fun hm => (mem_union.mp hm).elim
      (fun hh => ht' (occupied_mono sdiff_subset hh))
      (J.mark_clear h.feasible ht hl hl')

/-- Outside the exceptional case, one choice spoke lies in P, and
each page of P contains that spoke or the original witness spoke. -/
theorem forced (h : IsOptimal (triangles G) F) :
    ∃ f ∈ R.erase m, f ∈ support P ∧ f ≠ s(x,d) ∧ ∀ p ∈ P, f ∈ p ∨ s(x,d) ∈ p := by
  obtain ⟨H,ho,hsub,hbad⟩ := J.blocked h
  have hsp : C.OrdinarySpoke s(x,d) := ⟨_,J.book,J.partner,J.spoke⟩
  have hnot := J.spoke_clear h.feasible
  have liftBook {b} (hb : b ∈ books (F \ C.B)) : b ∈ books H :=
    mem_filter.mpr ⟨hsub (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩
  obtain ⟨u,v,a,i,j,hm,hR,L⟩ := J.regular.choice
  obtain ⟨huv,hva,hau⟩ := tri_distinct L.triangle
  have h₁ : s(u,a) ≠ s(u,v) := by simp only [Ne,Sym2.eq_iff]; grind only
  have h₂ : s(v,a) ≠ s(u,v) := by simp only [Ne,Sym2.eq_iff]; grind only
  have hside : R.erase m = {s(u,a),s(v,a)} := by
    rw [hR,hm,book_sides,erase_insert (by simp [h₁.symm,h₂.symm])]
  rw [hside] at hbad
  have hleft : C.OrdinarySpoke s(u,a) := ⟨_,L.left,L.first,L.first_spoke⟩
  have hright : C.OrdinarySpoke s(v,a) := ⟨_,L.right,L.second,L.second_spoke⟩
  obtain ⟨b,hb,hfb,hcase⟩ := ho.feasible.rigid_blocker
    (hsp.off_core ho.feasible hsub) (hleft.off_core ho.feasible hsub)
    (hright.off_core ho.feasible hsub) (liftBook L.left) (liftBook L.right)
    L.diff L.first L.second hbad
  obtain rfl := ho.feasible.owner (mem_filter.mp hb).1 (mem_filter.mp (liftBook J.book)).1
    hfb J.partner
  have hd (f) (hf : f ∈ R.erase m) : f ≠ s(x,d) :=
    fun heq => hnot (heq ▸ (mem_erase.mp hf).2)
  rcases hcase with ⟨hbi,hall⟩|⟨hbj,hall⟩
  · have hf : s(u,a) ∈ R.erase m := by simp [hside]
    exact ⟨_,hf,hbi.symm ▸ L.first,hd _ hf,fun p hp => (hall p hp).symm⟩
  · have hf : s(v,a) ∈ R.erase m := by simp [hside]
    exact ⟨_,hf,hbj.symm ▸ L.second,hd _ hf,fun p hp => (hall p hp).symm⟩

end Neighbor

variable (C)

/-- Lemma 6.3, allowing any tagged common contact. -/
theorem dominate (h : IsOptimal (triangles G) F)
    (hs : {tri x y z} ∈ F) (B : C.Regular T m R) (hne : tri x y z ≠ T)
    (hA : tri x z d ∈ triangles G) (hd : s(z,d) ∉ extended G F)
    (hP : P ∈ books (F \ C.B)) (hp : s(x,d) ∈ support P) (hn : s(x,d) ∉ core (F \ C.B))
    (hw : w ∈ T) (hW : {s(y,z),w,r} ∈ triangles G) (hr : C.Tag r k) (hexc : s(y,d) ∉ T) :
    ∃ f ∈ R.erase m, f ∈ support P ∧ f ≠ s(x,d) ∧ ∀ p ∈ P, f ∈ p ∨ s(x,d) ∈ p :=
  (show C.Neighbor x y z d P T m R w r k from
    ⟨hs,B,hne,hA,hd,hP,hp,hn,hw,hW,hr,hexc⟩).forced h

/-- A full contact forces the opposite page, with the possible exception
of the unique single containing yd. -/
theorem dominate_full (h : IsOptimal (triangles G) F)
    (hs : {tri x y z} ∈ F) (B : C.Regular T m R) (hne : tri x y z ≠ T)
    (hA : tri x z d ∈ triangles G) (hd : s(z,d) ∉ extended G F)
    (hP : P ∈ books (F \ C.B)) (hp : s(x,d) ∈ support P) (hn : s(x,d) ∉ core (F \ C.B))
    (hw : w ∈ T) (hW : {s(y,z),w,r} ∈ triangles G) (hr : C.Red r) :
    s(y,d) ∈ T ∨
      ∃ f ∈ R.erase m, f ∈ support P ∧ f ≠ s(x,d) ∧ ∀ p ∈ P, f ∈ p ∨ s(x,d) ∈ p := by
  obtain ⟨k,hk⟩ := C.tag_of_red hr
  exact or_iff_not_imp_left.mpr (C.dominate h hs B hne hA hd hP hp hn hw hW hk)

/-- The forced page is fixed before choosing the neighbor or its
ordinary choice. Its spoke lies on this page alone. -/
theorem dominate_page (h : IsOptimal (triangles G) F)
    (hs : {tri x y z} ∈ F)
    (hA : tri x z d ∈ triangles G) (hd : s(z,d) ∉ extended G F)
    (hP : P ∈ books (F \ C.B)) (hp : s(x,d) ∈ support P) (hn : s(x,d) ∉ core (F \ C.B)) :
    ∃ p ∈ P, s(x,d) ∉ p ∧ (∀ q ∈ P, q ≠ p → s(x,d) ∈ q) ∧
      ∀ {T m R w r k}, C.Regular T m R → tri x y z ≠ T → w ∈ T →
        {s(y,z),w,r} ∈ triangles G → C.Tag r k → s(y,d) ∈ T ∨
          ∃ f ∈ R.erase m, f ∈ p ∧ ∀ q ∈ P, q ≠ p → f ∉ q := by
  obtain ⟨hpo,hpc⟩ := mem_filter.mp hP
  have hnot : ¬∀ p ∈ P, s(x,d) ∈ p :=
    fun hall => hn (mem_biUnion.mpr ⟨P,hpo,mem_fixed_iff.mpr ⟨hp,hall⟩⟩)
  push Not at hnot
  obtain ⟨p,hpP,hxp⟩ := hnot
  have heq (q) (hq : q ∈ P) (hqp : q ≠ p) : P = {q,p} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hq (singleton_subset_iff.mpr hpP))
      (by rw [hpc,card_pair hqp])
  refine ⟨p,hpP,hxp,?_,?_⟩
  · intro q hq hqp
    have hu := hp
    rw [heq q hq hqp,support_pair] at hu
    exact (mem_union.mp hu).resolve_right hxp
  intro T m R w r k B hne hw hW hr
  refine or_iff_not_imp_left.mpr fun hexc => ?_
  obtain ⟨f,hf,hfP,_,hall⟩ := C.dominate h hs B hne hA hd hP hp hn hw hW hr hexc
  have hfp := (hall p hpP).resolve_right hxp
  refine ⟨_,hf,hfp,?_⟩
  intro q hq hqp hfq
  obtain ⟨_,_,_,hfn⟩ := B.spoke hf
  apply hfn
  refine mem_biUnion.mpr ⟨P,hpo,mem_fixed_iff.mpr ⟨hfP,?_⟩⟩
  intro a ha
  rw [heq q hq hqp,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact hfq
  · exact hfp

/-- Any two exceptional singles must coincide, by ownership of yd. -/
theorem dominate_exception_unique {T' : Finset (Sym2 V)} (h : IsFeasible (triangles G) F)
    (ht : {T} ∈ F) (ht' : {T'} ∈ F) (hy : s(y,d) ∈ T) (hy' : s(y,d) ∈ T') : T = T' :=
  singleton_injective (h.owner ht ht' (by simpa using hy : s(y,d) ∈ support {T})
    (by simpa using hy'))

end Tuza.ColorPlan
