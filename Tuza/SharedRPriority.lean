import Tuza.SharedR

/-! # Opposite priority demands at the shared R contact (§17) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

namespace SharedR
variable (A : C.SharedR u v x w y z d l)
include A h

theorem spoke_target (B : C.SideContact (tri u w y) s(u,w) k b s)
    (hb : C.OrdinarySpoke b) (hs : s ∉ extended G F) (hst : s ≠ s(v,w))
    (hi : i ∈ books (F \ C.B)) (hbi : b ∈ support i) : d ∈ support i := by
  by_cases he : d = b
  · exact he.symm ▸ hbi
  have H := A.join.requests h A.third.contact B hs A.red_ne hst (A.red_off B).symm
    (A.third.no_spoke hb)
  exact ((H.base_spoke h A.third.call hb (A.third.separate h A.join.left) he).at_book
    h.feasible hi hbi).1

include hinj

theorem rule (B : C.SideBase (tri u w y) s(u,w) k b m s)
    (hs : s ∉ extended G F) (hst : s ≠ s(v,w)) :
    (b = s(u,z) ∧ m = d ∧ k = s(u,y)) ∨ (C.Clashes d m ∧ Apart s(u,z) b) := by
  by_cases he : b = s(u,z)
  · subst b
    exact .inl ⟨rfl,B.call.same_base A.third.call h.feasible,
      B.contact.side.resolve_right (fun h => A.base_off (h ▸ B.contact) rfl)⟩
  have M := A.join.requests h A.third.contact B.contact hs A.red_ne hst
    (A.red_off B.contact).symm (Ne.symm he)
  exact .inr ⟨M.two_bases h hinj A.third.call B.call (.of_out A.outer) (.of_out A.outer)
    (Ne.symm he),M.shared h hinj A.outer A.third.call B.call (Ne.symm he)⟩

theorem no_giant_unshared (B : C.Giant (tri u w y) s(u,w) k n b s j)
    (U : C.SideBase (tri u w y) s(u,w) e a p r) (hr : r ∉ extended G F) :
    s = s(v,w) ∨ r = s(v,w) := by
  by_contra! hh
  have hd := A.spoke_target h (B.side h.feasible) B.ordinary B.outer hh.1 B.book B.spoke
  have hp := B.target_ne h U.edge U.other U.call U.red U.triangle
  rcases A.rule h hinj U hr hh.2 with ⟨_,rfl,_⟩|⟨hc,_⟩
  · exact hp hd
  exact hp (hc.flip.at_book h.feasible B.book hd)

theorem no_L (B : C.PriorityL (tri u w y) s(u,w) k r) : False :=
  A.red_ne (A.join.flip.force_L_red h hinj B A.third.edge A.third.other (A.third.exterior A.outer))

theorem no_P (B : C.PriorityP (tri u w y) s(u,w)) : False := by
  have J := A.join.flip
  rw [eq_swap (a := v) (b := w)] at J
  have hn : [u,w,v,y,x].Nodup := by have := A.nodup; simp at this ⊢; grind only
  obtain ⟨c,i,j,R⟩ := B.rows h.feasible J hn
  have hcz : z = c := by
    by_contra hh
    apply R.fixed_impossible h hinj A.third A.outer
    · rw [eq_swap (a := w) (b := v)]
      exact A.red_ne
    rw [ne_eq,Sym2.eq_iff]
    grind only
  subst c
  have hne : s(y,z) ≠ s(v,w) := by
    have := A.distinct
    simp at this
    rw [ne_eq,Sym2.eq_iff]
    grind only
  rcases A.rule h hinj R.right R.outer hne with ⟨he,_⟩|⟨_,ha⟩
  · exact A.base_off R.right.contact he
  exact ha z (by simp) (by simp)

theorem BC (B : C.OptionSide (tri u w y) s(u,w) k) :
    C.ExteriorOption k s(v,w) ∧ k = s(w,y) ∧
    ∀ b m s, C.SideBase (tri u w y) s(u,w) k b m s → s ∉ extended G F →
      s ≠ s(v,w) → C.Clashes d m := by
  have hhas : C.ExteriorOption k s(v,w) := by
    by_contra hn
    obtain ⟨r,s,hr,hs,hne⟩ := B.two
    obtain ⟨a,p,U⟩ := hr.side B.edge B.other
    obtain ⟨b,m,V⟩ := hs.side B.edge B.other
    have hrt : r ≠ s(v,w) := fun he => hn (he ▸ hr)
    have hst : s ≠ s(v,w) := fun he => hn (he ▸ hs)
    have hap := U.apart h hinj V hr.1 hs.1 hne
    have h₁ := A.rule h hinj U hr.1 hrt
    have h₂ := A.rule h hinj V hs.1 hst
    have H {b m s} (D : C.SideBase (tri u w y) s(u,w) k b m s)
        (hk : k = s(u,y)) (ha : Apart d m) (hc : C.Clashes d m) : False := by
      obtain rfl := A.pair.unique h.feasible (show C.Paired d m from ⟨ha,hc.target⟩)
      subst k
      exact A.short_off D.contact (D.call.same_input A.short.call h.feasible hinj)
    rcases h₁ with ⟨rfl,rfl,hk⟩|⟨h₁,_⟩ <;> rcases h₂ with ⟨rfl,rfl,hk'⟩|⟨h₂,_⟩
    · exact (U.other_base V hne) rfl
    · exact H V hk hap h₂
    · exact H U hk' hap.symm h₁
    exact Clashes.meet h.feasible (C.calls_free h.feasible A.third.call) h₁ h₂ hap
  obtain ⟨_,_,D⟩ := hhas.side B.edge B.other
  have hk := (D.reversed_join A.nodup).1
  subst k
  refine ⟨hhas,rfl,?_⟩
  intro a m r U hr hne
  exact ((A.rule h hinj U hr hne).resolve_left fun H => A.base_off U.contact H.1).1

end SharedR
end Tuza.ColorPlan
