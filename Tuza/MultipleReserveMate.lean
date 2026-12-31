import Tuza.MultipleReserveLink

/-! # An unshared blocked contact has a unique partner in the reserve -/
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
include h J hn hs A U hr hrt hr' hr't hne

theorem reserve_source_link (B : C.SideBase (tri u w y) s(u,w) k b l r)
    (H : C.SideBase (tri u w y) s(u,w) k b' l' r') (hi : C.DistinctInputs) :
    C.ReserveLink (tri u v x) k r r' := by
  obtain ⟨c,hc,he,hk,hb,ha,hrr⟩ := J.reserve_red h hn hs A hr hrt B
  obtain ⟨z,hz,_,_,hb',_,_⟩ := J.reserve_red h hn hs U hr' hr't H
  have hba : b' ≠ a := by
    rw [hb',ha,ne_eq,Sym2.eq_iff]
    simp at hn hc hz
    grind only
  refine ⟨_,A.edge,_,_,_,_,A.call,H.call,H.triangle,A.triangle,
    (J.reserve_clash h hi A H hr hrt hr't hne.symm hba).flip,c,by simp [ha],
    by simp [hrr],?_,u,by simp [hk],by simp [hrr]⟩
  simp at hc
  simp [hk,hc]

include hinj
theorem reserve_matched (B : C.SideBase (tri u w y) s(u,w) k b l r)
    (H : C.SideBase (tri u w y) s(u,w) k b' l' r') :
    C.ReserveMate (tri u v x) (tri u w y) := by
  have hside : ∀ m ∈ tri u w y, m ≠ s(u,w) → ∀ s, C.BaseKey m s → m = k :=
    fun _ hm hmg _ hs' => J.reserve_unique_key h hinj hn hs A U hr hrt hr' hr't hne
      hm hmg hs' B.edge B.other (B.exterior hr).2
  have hnc := J.no_cross_matched h hinj A U B H hr hr' hrt hr't hne hside
  refine ⟨hs,hnc,_,B.edge,_,_,(B.exterior hr).2,(H.exterior hr').2,hne,?_,
    J.reserve_source_link h hn hs A U hr hrt hr' hr't hne B H hinj,
    J.reserve_source_link h hn hs U A hr' hr't hr hrt hne.symm H B hinj⟩
  rintro q ⟨p,m,s,hp,hq,hr'',ht⟩
  have V : C.SideBase (tri u w y) s(u,w) k p m s := ⟨B.edge,B.other,ht,hp,hr''⟩
  by_cases hsr : s = r
  · subst s
    exact .inl (C.tag_exterior hr hq).symm
  have hsj : s ≠ s(v,w) := by
    rintro rfl
    exact J.reserve_no_join h hinj hn hs A U B hr hrt hrt hr' hr't hne V
  obtain rfl := (J.reserve_colors h hinj hn hs A U V hr hrt hsj hr' hr't hne B hsr).resolve_left hsr
  exact .inr (C.tag_exterior hr' hq).symm

theorem reserve_priority (hp : C.FanPriority (tri u w y) s(u,w)) :
    C.ReserveMate (tri u v x) (tri u w y) := by
  cases hp with
  | @double k hk hkg hh =>
    obtain ⟨p,q,⟨b,l,s,hB,ht,hR,hT⟩,⟨b',l',s',hH,ht',hR',hT'⟩,hn'⟩ := hh
    have B : C.SideBase (tri u w y) s(u,w) k b l s := ⟨hk,hkg,hT,hB,hR⟩
    have H : C.SideBase (tri u w y) s(u,w) k b' l' s' := ⟨hk,hkg,hT',hH,hR'⟩
    have hss : s ≠ s' := fun hh => hn' (C.tag_unique h.feasible (hh ▸ ht) ht')
    have hsne {s b l} (B : C.SideBase (tri u w y) s(u,w) k b l s) {s' b' l'}
        (H : C.SideBase (tri u w y) s(u,w) k b' l' s') (hne' : s ≠ s') : s ≠ s(v,w) := by
      rintro rfl
      exact J.reserve_no_join h hinj hn hs A U H hr hrt hne'.symm hr' hr't hne B
    have ha := J.reserve_colors h hinj hn hs A U B hr hrt (hsne B H hss) hr' hr't hne H hss
    have hu := J.reserve_colors h hinj hn hs A U H hr hrt (hsne H B hss.symm) hr' hr't hne B hss.symm
    rcases ha with rfl|rfl <;> rcases hu with rfl|rfl
    · contradiction
    · exact J.reserve_matched h hinj hn hs A U hr hrt hr' hr't hne B H
    · exact J.reserve_matched h hinj hn hs A U hr hrt hr' hr't hne H B
    contradiction
  | both hk hm hkg hmg hkm B H =>
    exact False.elim (hkm (J.reserve_unique_key h hinj hn hs A U hr hrt hr' hr't hne
      hk hkg B hm hmg H))
  | mixed _ hk _ hkg _ hb ho ht =>
    exact False.elim (J.scarce_quiet h hs _ hk hkg _ ⟨ho,_,hb.nonbase,ht⟩)

end GuardLink
end Tuza.ColorPlan
