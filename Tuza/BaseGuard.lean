import Tuza.OverlapGuard
import Tuza.OptionLengths
import Tuza.OptionCommon

/-! # Exterior base contacts opposite a dispensable incidence (Lemma 13.6) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {f g a d r b e s p l t q k m : Sym2 V}
    {u v w x y z i j c : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (J : C.GuardLink u v x w y) (B : C.GuardCertificate u v x w y a d r b e s)
    (hn : [u,v,w,x,y].Nodup)

namespace GuardCertificate
include h hinj J B

theorem no_avoiding (U : C.SideBase (tri u v x) s(u,v) f p l t)
    (ht : t ∉ extended G F) (htw : t ≠ s(v,w))
    (hrt : r ≠ t) (hap : a ≠ p) (hst : s ≠ t) (hbp : b ≠ p) : False :=
  J.flip.no_two_retained h hinj B.first B.second U ht htw ⟨B.left,hrt,hap⟩
    ⟨B.right,hst,hbp⟩ B.pair.ends (.inl B.diff)

theorem no_disjoint (U : C.SideBase (tri u v x) s(u,v) f p l t)
    (ht : t ∉ extended G F) (hW : Disjoint ({f,p,t} : Finset _) (tri u v w))
    (hH : Disjoint ({f,p,t} : Finset _) {s(u,y),a,r})
    (hI : Disjoint ({f,p,t} : Finset _) {s(w,y),b,s}) : False := by
  apply B.no_avoiding h hinj J U ht
  · exact fun he => disjoint_left.mp hW (by simp : t ∈ _) (by rw [he]; simp [book_sides])
  all_goals
    simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton] at hH hI
    grind only

include hn

/-- On the side opposite the common vertex, only the two tips
belonging to the opposite single can occur. -/
theorem outer_tip (U : C.SideBase (tri u v x) s(u,v) s(v,x) p l t)
    (ht : t ∉ extended G F) (hu : {s(v,x),p,t} = tri v x z) : z = w ∨ z = y := by
  by_contra! hz
  have hzu : z ≠ u := by
    intro he
    subst z
    have ho := U.contact.out h.feasible J.left
    have hh : s(v,u) ∈ ({s(v,x),p,t} : Finset _) := by rw [hu]; simp [book_sides]
    have hm : s(v,u) ∈ tri u v x := by rw [eq_swap]; exact J.first
    rw [mem_insert,mem_insert,mem_singleton] at hh
    have hx : s(v,u) ≠ s(v,x) := by simp at hn; rw [ne_eq,Sym2.eq_iff]; grind only
    rcases hh.resolve_left hx with hh|hh
    · exact ho.1 (hh ▸ hm)
    · exact ho.2 (hh ▸ hm)
  have off {o : Sym2 V} (ho : o ∈ ({s(v,x),p,t} : Finset _))
      {n : Sym2 V} (hm : n ∈ tri u w y) : Apart n o := by
    rw [hu] at ho
    intro c hc hc'
    have h₁ := endpoint_of_tri hm hc
    have h₂ := endpoint_of_tri ho hc'
    simp at hn
    grind only
  have hp := show p ∈ ({s(v,x),p,t} : Finset _) by simp
  have htt := show t ∈ ({s(v,x),p,t} : Finset _) by simp
  have hy := tip_edge u w y
  have hw : s(w,y) ∈ tri u w y := by simp [book_sides]
  apply B.no_avoiding h hinj J U ht _ (B.first.avoid_red (off htt hy))
    (B.first.avoid_base (off hp hy)) (B.second.avoid_red (off htt hw))
    (B.second.avoid_base (off hp hw))
  exact fun he => off htt hw w (by simp) (by rw [he]; simp)

end GuardCertificate
end Tuza.ColorPlan
