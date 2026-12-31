import Tuza.MultipleReserveAlign

/-! # The reserve cannot share a base across an unshared priority contact -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T W R : Finset (Sym2 V)}
    {e f g k m n a b d l p q r s t r' a' d' b' l' s' : Sym2 V}
    {u v w x y z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
namespace GuardLink
variable (J : C.GuardLink u v x w y) (hn : [u,v,w,x,y].Nodup) (hs : tri u w y ∈ C.scarceSites)
    (A : C.SideBase (tri u v x) s(u,v) e a d r)
    (U : C.SideBase (tri u v x) s(u,v) e a' d' r')
    (B : C.SideBase (tri u w y) s(u,w) k b l s)
    (H : C.SideBase (tri u w y) s(u,w) m b' l' s')
    (hr : r ∉ extended G F) (hrt : r ≠ s(v,w)) (hst : s ≠ s(v,w))
    (hr' : r' ∉ extended G F) (hr't : r' ≠ s(v,w)) (hne : r ≠ r')

include h hinj J hn hs A U hr hrt hr' hr't hne hst
theorem no_shared_source (B : C.SideBase (tri u w y) s(u,w) k a l s)
    (H : C.SideBase (tri u w y) s(u,w) m b' l' s') (hss : s ≠ s') : False := by
  obtain ⟨c,hc,he,hk,ha,hrr,hss'⟩ := J.reserve_base h hn hs A hr hrt B
  have hsr' : s ≠ r' := by
    refine Ne.symm (U.avoid_red ?_)
    intro z hz hz'
    rw [he,Sym2.mem_iff] at hz
    rw [hss',Sym2.mem_iff] at hz'
    simp at hn hc
    grind only
  have hd := J.reserve_clash h hinj U B hr' hr't hst hsr' (A.other_base U hne)
  have hl := B.call.same_base A.call h.feasible
  subst l
  by_cases hst' : s' = s(v,w)
  · subst s'
    obtain ⟨hm,hb',_⟩ := H.reversed_join hn
    have hkm : k ≠ m := by rw [hk,hm,ne_eq,Sym2.eq_iff]; simp at hn; grind only
    obtain ⟨q,hq⟩ := C.tag_of_red B.red
    have hqt : q ≠ s(v,w) := fun hh => hst (C.exterior_tag (hh ▸ hq) J.outer)
    have H₁ := C.two_base_contacts h hinj J.right B.edge H.edge hkm
      B.triangle H.triangle rfl rfl B.call H.call B.red H.red hq (.inl ⟨J.outer,rfl⟩) hqt
    have H₂ : C.Paired d d' := ⟨A.apart h hinj U hr hr' hne,hd.flip.target⟩
    obtain rfl := H₁.unique h.feasible H₂
    have heq := H.call.same_input U.call h.feasible hinj
    obtain ⟨z,hz,hz'⟩ := common_vertex_in_triangle U.triangle (by simp : e ∈ _) (by simp : a' ∈ _)
    rw [he,Sym2.mem_iff] at hz
    rw [←heq,hb',Sym2.mem_iff] at hz'
    simp at hn
    grind only
  rcases J.reserve_collision h hinj A U H hr hrt hst' hr' hr't hne with ((hh|hh)|(hh|hh))
  · subst s'
    obtain ⟨z,_,_,_,_,_,hrz⟩ := J.reserve_red h hn hs A hr hrt H
    rw [hrr,Sym2.eq_iff] at hrz
    simp at hn hc
    grind only
  · have heq := (J.reserve_base h hn hs A hr hrt (hh ▸ H : C.SideBase _ _ _ a _ _))
    obtain ⟨_,_,_,hm,_⟩ := heq
    subst b'
    rw [←hk] at hm
    subst m
    exact B.other_base H hss rfl
  · subst s'
    obtain ⟨z,hz,_,_,hb',ha',_⟩ := J.reserve_red h hn hs U hr' hr't H
    have hba : b' ≠ a := by rw [hb',ha,ne_eq,Sym2.eq_iff]; simp at hn hc hz; grind only
    have hd' := J.reserve_clash h hinj A H hr hrt hst' hne.symm hba
    have heq := U.call.same_if_clash h hinj H.call (C.calls_free h.feasible A.call)
      hd.flip hd' (show z ∈ _ by simp [ha']) (by simp [hb'])
    rw [hb',ha',Sym2.eq_iff] at heq
    simp at hn
    grind only
  subst b'
  obtain ⟨_,_,_,_,ha',_⟩ := J.reserve_base h hn hs U hr' hr't H
  exact J.reserve_avoid h hinj U B hr' hr't hst hsr' (A.other_base U hne)
    u (by simp [ha']) (by simp [ha])

end GuardLink
end Tuza.ColorPlan
