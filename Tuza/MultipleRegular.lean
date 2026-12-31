import Tuza.MultipleLengths

/-! # Regular contacts opposite the long edge in Lemma 16.1 -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

include h hinj in
theorem ShortSpoke.no_high_regular (A : C.ShortSpoke S f e a r i)
    (W : C.CommonContact S T f g t) (ht : t ∉ extended G F)
    (L : C.Regular T m R) (hs : Disjoint R (supplement G F))
    (hm : 3 ≤ (C.exteriorBases e).card) : False := by
  have B := W.exterior_bound h hinj ht L hs A.second A.diff.symm
  have hne : t ≠ r := by
    rintro rfl
    exact C.basic_not_base h A.single A.second ⟨A.outer,a,A.ordinary.nonbase,A.triangle⟩ (B.2 hm).2
  obtain ⟨p,hp,hpi⟩ := W.short_conflict h ht L A.second A.diff.symm A.ordinary
    A.outer A.triangle hne
  have hp' := conflict_support h.feasible A.book A.spoke hpi
  have hit (q) (hq : q ∈ (C.exteriorOptions e).erase t) :
      ∃ b d x, C.Calls b d ∧ {e,b,q} ∈ triangles G ∧ x ∈ R.erase m ∧
        Tuza.Opposed (F \ C.B) d x ∧ x ≠ p := by
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    have D := mem_exteriorOptions.mp hq
    obtain ⟨b,d,hb,hJ⟩ := D.triangle
    obtain ⟨x,hx,hopp⟩ := W.base_opposite h ht L hs A.second A.diff.symm hb D.1 hJ hne.symm
    refine ⟨b,d,x,hb,hJ,hx,hopp,?_⟩
    rintro rfl
    obtain ⟨j,hj,hdj,hxj,_⟩ := hopp
    obtain rfl := h.feasible.owner (mem_sdiff.mp hj).1
      (mem_sdiff.mp (mem_filter.mp A.book).1).1 hxj hp'
    obtain ⟨z,hz,hza⟩ := common_vertex_in_triangle A.triangle (by simp : e ∈ _) (by simp : a ∈ _)
    exact hb.ordinary_target h A.single A.second (.inl D.1) hJ A.book hdj
      (.inl hz) ⟨_,A.spoke,hza⟩
  rw [← card_exteriorOptions A.single A.second] at hm
  have h₂ : 1 < ((C.exteriorOptions e).erase t).card := by rw [card_erase_eq_ite]; split <;> omega
  obtain ⟨u,v,hu,hv,huv⟩ := one_lt_card_iff.mp h₂
  obtain ⟨b,d,x,hb,hU,hx,H,hxp⟩ := hit u hu
  obtain ⟨c,k,y,hc,hV,hy,H',hyp⟩ := hit v hv
  have h₁ := (mem_exteriorOptions.mp (mem_erase.mp hu).2).1
  have h₂ := (mem_exteriorOptions.mp (mem_erase.mp hv).2).1
  have hd := C.same_edge_inputs_of_tags h hinj hU hV rfl rfl hb hc (.inl h₁) (.inl h₂)
    (.inl ⟨h₁,rfl⟩) (.inl ⟨h₂,rfl⟩) huv
  have hxy : x ≠ y := fun he =>
    (L.spoke hx).opposed_meet h.feasible H (he.symm ▸ H') hd
  have h₃ := two_lt_card_iff.mpr ⟨x,y,p,hx,hy,hp,hxy,hxp,hyp⟩
  rw [L.count] at h₃
  exact lt_irrefl _ h₃

namespace MultipleLengths
variable (A : C.MultipleLengths u v x)
    (hm : 3 ≤ (C.exteriorBases s(u,x)).card)
include A h hinj hm

theorem regular_away (W : C.CommonContact (tri u v x) T s(v,x) g t)
    (ht : t ∉ extended G F) (L : C.Regular T m R) (hs : Disjoint R (supplement G F)) :
    (C.exteriorBases s(u,x)).card = 3 ∧ C.ExteriorOption s(u,x) t ∧
      ¬ C.BasicKey s(u,x) t := by
  obtain ⟨_,he,hef⟩ := A.arms h
  have B := W.exterior_bound h hinj ht L hs he hef
  exact ⟨le_antisymm B.1 hm,B.2 hm,fun H => C.basic_not_base h A.single he H (B.2 hm).2⟩

theorem regular_unique {U : Finset (Sym2 V)} (W : C.CommonContact (tri u v x) T s(v,x) g t)
    (W' : C.CommonContact (tri u v x) S s(v,x) b s) (ht : t ∉ extended G F)
    (hs : s ∉ extended G F) (L : C.Regular T m R) (L' : C.Regular S n U)
    (hR : Disjoint R (supplement G F)) (hR' : Disjoint U (supplement G F)) :
    T = S ∧ g = b ∧ t = s := by
  obtain ⟨_,_,hn⟩ := A.regular_away h hinj hm W ht L hR
  obtain ⟨_,_,hn'⟩ := A.regular_away h hinj hm W' hs L' hR'
  obtain ⟨c,hc,hc'⟩ := A.shared h (hm.trans (A.counts h hinj).2)
  have ht' : C.BasicKey s(v,x) t :=
    ⟨ht,_,C.single_nonbase h.feasible W.second W.right,W.triad⟩
  have hs' : C.BasicKey s(v,x) s :=
    ⟨hs,_,C.single_nonbase h.feasible W'.second W'.right,W'.triad⟩
  have heq : t = s := by
    by_contra hne
    have H := two_lt_card_iff.mpr ⟨_,_,_,C.mem_basicKeys.mpr ht',C.mem_basicKeys.mpr hs',
      C.mem_basicKeys.mpr hc',hne,fun he => hn (he.symm ▸ hc),fun he => hn' (he.symm ▸ hc)⟩
    rw [C.card_basicKeys A.single (A.arms h).1,A.two] at H
    exact lt_irrefl _ H
  subst s
  obtain ⟨h₁,h₂⟩ := (W.join ht).same_neighbor h (W'.join hs)
  exact ⟨h₁,h₂,rfl⟩

end MultipleLengths
end Tuza.ColorPlan
