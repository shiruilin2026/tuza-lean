import Tuza.MultipleReserveApart
import Tuza.DuoCrossUnshared

/-! # Precisely the two common exterior colors survive off the priority edge -/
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
include h hinj J hn hs A U hr hrt hr' hr't hne B hst

theorem reserve_colors (H : C.SideBase (tri u w y) s(u,w) m b' l' s') (hss : s ≠ s') :
    s = r ∨ s = r' := by
  rcases J.reserve_collision h hinj A U B hr hrt hst hr' hr't hne with ((hh|hh)|(hh|hh))
  · exact .inl hh
  · subst b
    exact (J.no_shared_source h hinj hn hs A U hr hrt hst hr' hr't hne B H hss).elim
  · exact .inr hh
  subst b
  exact (J.no_shared_source h hinj hn hs U A hr' hr't hst hr hrt hne.symm B H hss).elim

theorem reserve_no_join (H : C.SideBase (tri u w y) s(u,w) m b' l' s(v,w)) : False := by
  obtain ⟨hm,hb,_⟩ := H.reversed_join hn
  have hk := (J.reserve_side h hinj hn hs A U B hr hrt hst hr' hr't hne).2
  have hkm : k ≠ m := by rw [hk,hm,ne_eq,Sym2.eq_iff]; simp at hn; grind only
  obtain ⟨q,hq⟩ := C.tag_of_red B.red
  have hqt : q ≠ s(v,w) := fun hh => hst (C.exterior_tag (hh ▸ hq) J.outer)
  have HH := (C.two_base_contacts_apart h hinj J.right B.edge H.edge hkm
    B.triangle H.triangle rfl rfl B.call H.call B.red H.red hq (.inl ⟨J.outer,rfl⟩) hqt).2
  apply HH y _ (by simp [hb])
  rcases J.reserve_colors h hinj hn hs A U B hr hrt hst hr' hr't hne H hst with rfl|rfl
  · exact (J.scarce_align h hn hs A hr hrt B).2
  exact (J.scarce_align h hn hs U hr' hr't B).2

theorem reserve_key_side (hm : m ∈ tri u w y) (hmg : m ≠ s(u,w)) (hh : C.BaseKey m q) :
    m = s(u,y) := by
  obtain ⟨b',l',s',hc,_,hh',ht⟩ := hh
  have H : C.SideBase (tri u w y) s(u,w) m b' l' s' := ⟨hm,hmg,ht,hc,hh'⟩
  have hsj : s' ≠ s(v,w) := by
    rintro rfl
    exact J.reserve_no_join h hinj hn hs A U B hr hrt hst hr' hr't hne H
  exact (J.reserve_side h hinj hn hs A U H hr hrt hsj hr' hr't hne).2

omit B hst in
theorem reserve_unique_key (hk : k ∈ tri u w y) (hkg : k ≠ s(u,w)) (hb : C.BaseKey k p)
    (hm : m ∈ tri u w y) (hmg : m ≠ s(u,w)) (hh : C.BaseKey m q) : k = m := by
  obtain ⟨b,l,s,hc,htag,hs',ht⟩ := id hb
  obtain ⟨b',l',s',hc',htag',hs'',ht'⟩ := id hh
  have B : C.SideBase (tri u w y) s(u,w) k b l s := ⟨hk,hkg,ht,hc,hs'⟩
  have H : C.SideBase (tri u w y) s(u,w) m b' l' s' := ⟨hm,hmg,ht',hc',hs''⟩
  by_cases ht : s = s(v,w)
  · subst s
    by_cases ht' : s' = s(v,w)
    · subst s'
      exact (B.reversed_join hn).1.trans (H.reversed_join hn).1.symm
    exact (J.reserve_no_join h hinj hn hs A U H hr hrt ht' hr' hr't hne B).elim
  exact ((J.reserve_side h hinj hn hs A U B hr hrt ht hr' hr't hne).2.trans
    (J.reserve_key_side h hinj hn hs A U B hr hrt ht hr' hr't hne hm hmg hh).symm)

end GuardLink
end Tuza.ColorPlan
