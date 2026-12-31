import Tuza.FanBound
import Tuza.NoGrowth

/-! # The two short demands sharing a basic tip (§13.2)

The paired-spoke geometry requires neither three long tips nor
uniqueness of the tip on each short demand.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Finset (Sym2 V)}
    {e f g b k r d t : Sym2 V} {a x y u : V} {P Q : PageGroup (Sym2 V)}

/-- Two basic contacts suffice on the long demand. -/
theorem paired_no_growth (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (hl : Two (C.BasicKey e)) (A : C.BasicKey f b) (B : C.BasicKey g b) :
    C.fullTriangles g = C.basicTriangles g := by
  ext W
  rw [C.mem_fullTriangles,C.mem_basicTriangles]
  constructor
  · rintro ⟨ht,p,hp,s,hr,rfl⟩
    obtain ⟨k,hk⟩ := C.tag_of_red hr
    have hke : C.AnyKey g k := by
      by_cases hb : p ∈ bases (F \ C.B)
      · obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp hb
        have hrel := C.released_base hi hp hpi
        obtain ⟨d,hd,_⟩ := C.input _ hrel
        exact .inr ⟨_,_,_,⟨i,hrel,hpi,hd⟩,hk,hr,ht⟩
      exact .inl ⟨p,mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,hb⟩,s,hk,ht⟩
    have hkb : k = b := by
      by_contra hn
      obtain ⟨q,hq,hqk⟩ := hl.avoid k
      have hqb : q ≠ b := fun hh => C.exterior_pair h hs he hf hg hef heg hfg
        (hh ▸ hq.any) A.any B.any A.1
      exact C.no_list_triple h hs he hf hg hef heg hfg hq.plain A.plain hke hqb hqk (Ne.symm hn)
    subst k
    obtain rfl := C.exterior_tag hk B.1
    obtain ⟨ho,w,hw,H⟩ := B
    obtain rfl := partner_of_same_red ht H
    exact ⟨ht,_,hw,_,ho,rfl⟩
  rintro ⟨ht,p,hp,s,hr,rfl⟩
  exact ⟨ht,_,C.nonbase_blue hp,_,.inl hr,rfl⟩

theorem paired_full (h : IsOptimal (triangles G) F) (hs : {tri a x y} ∈ F)
    (hx : C.HasBasicTip a x u) (hy : C.HasBasicTip a y u)
    (hl : Two (C.HasBasicTip x y)) :
    C.fullTriangles s(a,x) = C.basicTriangles s(a,x) ∧
    C.fullTriangles s(a,y) = C.basicTriangles s(a,y) := by
  obtain ⟨A,B⟩ := C.fan_basic_keys h hs hx hy
  have hn := tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  have he : s(x,y) ∈ tri a x y := by simp [tri]
  have hf : s(a,x) ∈ tri a x y := by simp [tri]
  have hg := tip_edge a x y
  have hef : s(x,y) ≠ s(a,x) := by rw [ne_eq,Sym2.eq_iff]; grind only
  have heg : s(x,y) ≠ s(a,y) := by rw [ne_eq,Sym2.eq_iff]; grind only
  have hfg : s(a,x) ≠ s(a,y) := by rw [ne_eq,Sym2.eq_iff]; grind only
  exact ⟨paired_no_growth h hs he hg hf heg hef hfg.symm hl.basic_keys B A,
    paired_no_growth h hs he hf hg hef heg hfg hl.basic_keys A B⟩

/-- Lemma 13.2. Both sorts of exterior book contact have the joining red. -/
theorem FanJoin.book_red (J : C.FanJoin a x y u P Q T g t)
    (h : IsOptimal (triangles G) F) (hpq : P ≠ Q)
    (he : e ∈ T) (heg : e ≠ g) (hr : r ∉ extended G F)
    (hw : {e,b,r} ∈ triangles G) (hb : C.OrdinarySpoke b ∨ ∃ d, C.Calls b d) :
    r = t := by
  rcases hb with hb|⟨d,hc⟩
  · exact J.priority_spoke h hpq he heg hb hr hw
  exact J.priority_base h hpq he heg ⟨b,d,r,hc,.inl ⟨hr,rfl⟩,.inl hr,hw⟩

end Tuza.ColorPlan
