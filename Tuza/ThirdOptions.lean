import Tuza.ThirdGrowth

/-! # Uniqueness of the extra option off the third demand (§17) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


include h in
theorem common_partner_unique (hs : {S} ∈ F) (he : e ∈ S) (hg : g ∈ S)
    (ht : {e,a,r} ∈ triangles G) (hu : {g,a,s} ∈ triangles G)
    (hr : C.Tag r k) (hz : C.Tag s l) : e = g ∧ r = s := by
  obtain ⟨x,y,z,rfl,rfl,rfl,_⟩ := named_contact ht rfl
  obtain ⟨c,α,β,rfl,hb,rfl,_⟩ := named_contact hu rfl
  have hn := C.tip_outside h.feasible hs he ht hr (v := z) (by simp) (by simp)
  have heq : z = β := by
    rcases Sym2.eq_iff.mp hb with ha|ha
    · exact ha.2
    · exact False.elim (hn ⟨s(c,α),by simpa using hg,by rw [ha.2]; simp⟩)
  subst β
  have hh := (C.same_tip_tag h hs he hg ht hu hr hz (v := z)
    (by simp) (by simp) (by simp) (by simp)).1
  refine ⟨?_,hh⟩
  rw [hh,insert_comm] at ht
  rw [insert_comm] at hu
  exact partner_of_same_red ht hu

namespace ThirdGrowth

variable (A : C.ThirdGrowth S f g m r)
include A h

theorem short_distinct (H : C.SideBase S f m a d s) (ho : s ∉ extended G F)
    (J : C.SideBase S f g b l t) (hk : C.Tag t k) : k ≠ r ∧ k ≠ s := by
  have hb : C.BaseKey g k := ⟨b,l,t,J.call,hk,J.red,J.triangle⟩
  have hn : k ≠ r := fun he => C.basic_not_base h A.single A.second A.basic (he ▸ hb)
  refine ⟨hn,?_⟩
  rintro rfl
  have hm : C.AnyKey m k := .inr (H.exterior ho).2
  exact C.exterior_pair h A.single A.first A.second A.last A.fg A.fm A.gm
    (A.different h hm hn).2.1.any (.inr hb) hm ho

theorem paired_extra (hinj : C.DistinctInputs) (H : C.SideBase S f m a d s)
    (ho : s ∉ extended G F) (he : e = f ∨ e = g)
    (J : C.SideBase S m e b l t) (hk : C.Tag t k) : C.Paired d l := by
  have hne : k ≠ s := by
    rcases he with rfl|rfl
    · rintro rfl
      have hb : C.BaseKey e k := ⟨b,l,t,J.call,hk,J.red,J.triangle⟩
      by_cases hn : k = r
      · exact A.missed h (hn ▸ (.inr (H.exterior ho).2 : C.AnyKey m k))
          (hn ▸ (.inr hb : C.AnyKey e k))
      exact C.basic_not_base h A.single A.first
        (A.different h (.inr (H.exterior ho).2) hn).2.1 hb
    · exact (A.short_distinct h H ho ⟨J.edge,A.fg.symm,J.triangle,J.call,J.red⟩ hk).2
  exact C.two_base_contacts h hinj A.single A.last J.edge J.other.symm H.triangle J.triangle
    rfl rfl H.call J.call H.red J.red (.inl ⟨ho,rfl⟩) hk hne.symm

theorem extra (hinj : C.DistinctInputs) (H : C.SideBase S f m a d s) (ho : s ∉ extended G F)
    (he : e = f ∨ e = g) (hx : e = f → s ≠ r)
    (ht : T ∈ C.fullTriangles e \ C.basicTriangles e) :
    ∃ b l t, C.SideBase S m e b l t ∧ C.Paired d l ∧ T = {e,b,t} := by
  obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
  obtain ⟨ht,b,hb,t,hr,rfl⟩ := C.mem_fullTriangles.mp ht
  obtain ⟨k,hk⟩ := C.tag_of_red hr
  have hed : e ∈ S ∧ e ≠ m := by
    rcases he with rfl|rfl
    · exact ⟨A.first,A.fm⟩
    · exact ⟨A.second,A.gm⟩
  by_cases hc : b ∈ bases (F \ C.B)
  · obtain ⟨i,hi,hbi⟩ := mem_biUnion.mp hc
    have hrel := C.released_base hi hb hbi
    obtain ⟨l,hl,_⟩ := C.input _ hrel
    have J : C.SideBase S m e b l t := ⟨hed.1,hed.2,ht,⟨i,hrel,hbi,hl⟩,hr⟩
    exact ⟨b,l,t,J,A.paired_extra h hinj H ho he J hk,rfl⟩
  have hh := mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1,hc⟩
  have hp : C.PlainKey e k := ⟨b,hh,t,hk,hr,ht⟩
  have hm : k ∉ extended G F := by
    rcases he with rfl|rfl
    · by_cases hkr : k = r
      · exact hkr.symm ▸ A.basic.1
      by_cases hks : k = s
      · exact hks.symm ▸ ho
      exact False.elim (C.no_list_triple h A.single A.first A.second A.last A.fg A.fm
        A.gm hp A.basic.plain (.inr (H.exterior ho).2) hkr hks (hx rfl).symm)
    exact (A.second_plain hp).symm ▸ A.basic.1
  exact False.elim (hn (C.mem_basicTriangles.mpr
    ⟨ht,b,hh,t,by rwa [C.exterior_tag hk hm],rfl⟩))

include hinj

theorem one_extra (H : C.SideBase S f m a d s) (ho : s ∉ extended G F)
    (hn : s ≠ r) :
    (C.fullTriangles f \ C.basicTriangles f).card +
    (C.fullTriangles g \ C.basicTriangles g).card ≤ 1 := by
  have one {e e' T T'} (he : e = f ∨ e = g) (he' : e' = f ∨ e' = g)
      (ht : T ∈ C.fullTriangles e \ C.basicTriangles e)
      (ht' : T' ∈ C.fullTriangles e' \ C.basicTriangles e') : e = e' ∧ T = T' := by
    obtain ⟨b,l,t,J,P,rfl⟩ := A.extra h hinj H ho he (fun _ => hn) ht
    obtain ⟨b',l',t',J',P',rfl⟩ := A.extra h hinj H ho he' (fun _ => hn) ht'
    obtain rfl := P.unique h.feasible P'
    obtain rfl := J.call.same_input J'.call h.feasible hinj
    obtain ⟨_,hk⟩ := C.tag_of_red J.red
    obtain ⟨_,hk'⟩ := C.tag_of_red J'.red
    obtain ⟨rfl,rfl⟩ := common_partner_unique h A.single J.edge J'.edge J.triangle J'.triangle hk hk'
    exact ⟨rfl,rfl⟩
  by_cases hf : (C.fullTriangles f \ C.basicTriangles f).Nonempty
  · obtain ⟨T,ht⟩ := hf
    have hz := eq_empty_of_forall_notMem fun U hu => A.fg
      (one (.inl rfl) (.inr rfl) ht hu).1
    rw [hz,card_empty,add_zero]
    exact card_le_one.mpr fun _ hx _ hy => (one (.inl rfl) (.inl rfl) hx hy).2
  · rw [not_nonempty_iff_eq_empty.mp hf,card_empty,zero_add]
    exact card_le_one.mpr fun _ hx _ hy => (one (.inr rfl) (.inr rfl) hx hy).2

end ThirdGrowth
end Tuza.ColorPlan
