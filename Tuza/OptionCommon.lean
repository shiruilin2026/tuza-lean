import Tuza.OptionGeometry

/-! # Option edges through the common terminal -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ : V}
variable {a' b' d' l' r' s' : Sym2 V}
variable (J : C.PriorityJoin (tri u v x) (tri u w y) s(u,v) s(u,w) s(v,w))
  (A : C.OptionSide (tri u v x) s(u,v) s(u,x)) (B : C.OptionSide (tri u w y) s(u,w) s(u,y))
  (hn : [u,v,w,x,y].Nodup)

theorem SideBase.other_base (U : C.SideBase S f e a d r) (W : C.SideBase S f e b l s)
    (hne : r ≠ s) : a ≠ b := by
  rintro rfl
  exact hne (partner_of_same_red (show {e,r,a} ∈ triangles G by rw [pair_comm]; exact U.triangle)
    (show {e,s,a} ∈ triangles G by rw [pair_comm]; exact W.triangle))

include h hinj in
theorem Calls.same_if_clash (U : C.Calls a d) (W : C.Calls b l) (hfree : m ∉ core (F \ C.B))
    (hd : C.Clashes m d) (hl : C.Clashes m l) (hu : u ∈ a) (hv : u ∈ b) : a = b := by
  by_cases he : d = l
  · subst l
    exact U.same_input W h.feasible hinj
  exact (U.bases_apart W h.feasible he (Clashes.meet h.feasible hfree hd hl) u hu hv).elim

include hn in
theorem SideBase.inner_ne (U : C.SideBase (tri u v x) s(u,v) s(u,x) a d r) : r ≠ s(v,w) := by
  apply U.avoid_red
  intro z hz hz'
  simp at hn
  rw [Sym2.mem_iff] at hz hz'
  grind only

include J h hinj A B hn in
theorem common_mate (U : C.SideBase (tri u v x) s(u,v) s(u,x) a d r)
    (hr : r ∉ extended G F) :
    ∃ b l s, C.SideBase (tri u w y) s(u,w) s(u,y) b l s ∧ s ∉ extended G F ∧
      LinkedTips u y x b s a r := by
  have J' := J.flip
  rw [Sym2.eq_swap (a := v) (b := w)] at J'
  have hn' : [u,w,v,y,x].Nodup := by simp at hn ⊢; grind only
  rcases option_fork h hinj J' B A hn' U hr
      (by rw [Sym2.eq_swap (a := w) (b := v)]; exact U.inner_ne hn) with ⟨he,_⟩|⟨_,_,hh⟩
  · rw [Sym2.eq_iff] at he
    simp at hn
    grind only
  exact hh

include J h hinj hn in
theorem common_trade (U : C.SideBase (tri u v x) s(u,v) s(u,x) a d r)
    (W : C.SideBase (tri u w y) s(u,w) s(u,y) b l s)
    (hr : r ∉ extended G F) (hs : s ∉ extended G F) (hrs : r ≠ s) (hab : a ≠ b) :
    C.Clashes d l ∧ Apart a b := by
  have hn' : [u,w,v,y,x].Nodup := by simp at hn ⊢; grind only
  have hst : s ≠ s(v,w) := by rw [Sym2.eq_swap (a := v) (b := w)]; exact W.inner_ne hn'
  have H := J.requests h U.contact W.contact hs (U.inner_ne hn) hst hrs hab
  exact ⟨H.two_bases h hinj U.call W.call (.of_out hr) (.of_out hr) hab,
    H.shared h hinj hr U.call W.call hab⟩

include J h hinj A B hn in
theorem no_common_base (U : C.SideBase (tri u v x) s(u,v) s(u,x) s(u,z) d s(x,z))
    (W : C.SideBase (tri u w y) s(u,w) s(u,y) s(u,z) l s(y,z))
    (hr : s(x,z) ∉ extended G F) (hs : s(y,z) ∉ extended G F) : False := by
  have hd := hn
  simp at hd
  have huz := (show G.Adj u z from triangle_subset_edges G U.triangle (by simp : s(u,z) ∈ _)).ne
  have hxz := (show G.Adj x z from triangle_subset_edges G U.triangle (by simp : s(x,z) ∈ _)).ne
  have hyz := (show G.Adj y z from triangle_subset_edges G W.triangle (by simp : s(y,z) ∈ _)).ne
  have he := U.call.same_base W.call h.feasible
  subst l
  obtain ⟨a',d',r',U',hr',hrn⟩ := A.away s(x,z)
  have han := U'.other_base U hrn
  have hrs : r' ≠ s(y,z) := by
    apply U'.avoid_red
    intro c hc hc'
    rw [Sym2.mem_iff] at hc hc'
    grind only
  obtain ⟨hc,hsep⟩ := common_trade h hinj J hn U' W hr' hs hrs han
  obtain ⟨b',l',s',W',hs',p,H⟩ := common_mate h hinj J A B hn U' hr'
  rcases H with ⟨_,ha,_⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact hsep u (by simp [ha]) (by simp)
  have hpx : s(u,p) ≠ s(x,z) := by rw [ne_eq,Sym2.eq_iff]; grind only
  have hpy : s(u,p) ≠ s(y,z) := by rw [ne_eq,Sym2.eq_iff]; grind only
  have hh := common_trade h hinj J hn U W' hr hs' hpx.symm (W'.other_base W hpy).symm
  have heq := U'.call.same_if_clash h hinj W'.call (C.calls_free h.feasible U.call)
    hc.flip hh.1 (show p ∈ _ by simp) (by simp)
  rw [Sym2.eq_iff] at heq
  grind only

end Tuza.ColorPlan

