import Tuza.BaseGuard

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

include h in
theorem SideBase.common_tip
    (U : C.SideBase (tri u v x) s(u,v) s(u,x) p l t)
    (hs : {tri u v x} ∈ F) (ht : {tri u w y} ∈ F)
    (he : s(u,x) = s(i,j)) (hp : p = s(i,z)) (hr : t = s(j,z)) :
    z ∉ [u,v,w,x,y] := by
  subst p t
  have h₁ := U.contact.out h.feasible hs
  have h₂ := U.contact.out h.feasible ht
  have h₃ := U.triangle
  rw [he,← book_sides] at h₃
  have h₄ := tri_distinct h₃
  clear * - h₁ h₂ h₄ he
  simp only [book_sides,mem_insert,mem_singleton,Sym2.eq_iff,
    List.mem_cons,List.not_mem_nil] at *
  grind only

namespace GuardCertificate
include h J B hn

theorem inner_retained (U : C.SideBase (tri u v x) s(u,v) s(u,x) p l t) :
    Retained s(v,w) p t b s := by
  obtain ⟨i,j,z,he,hp,ht,_⟩ := named_contact U.triangle rfl
  have hz := U.common_tip h J.left J.right he hp ht
  have H : Apart s(w,y) t ∧ Apart s(w,y) p := by
    subst p t
    rw [Sym2.eq_iff] at he
    simp at hz hn
    constructor <;> intro c hc hc' <;> rw [Sym2.mem_iff] at hc hc' <;> grind only
  exact ⟨B.right,B.second.avoid_red H.1,B.second.avoid_base H.2⟩

include hinj

theorem inner_linked (U : C.SideBase (tri u v x) s(u,v) s(u,x) p l t)
    (ht : t ∉ extended G F) :
    ∃ z, z ∉ [u,v,w,x,y] ∧
      ((p = s(u,z) ∧ a = s(u,z) ∧ t = s(x,z) ∧ r = s(y,z)) ∨
       (t = s(u,z) ∧ r = s(u,z) ∧ p = s(x,z) ∧ a = s(y,z))) := by
  have H := B.inner_retained h J hn U
  have heq : r = t ∨ a = p := by
    by_contra! he
    exact B.no_avoiding h hinj J U ht (U.inner_ne hn) he.1 he.2 H.fixed H.base
  obtain ⟨i,j,z,he,hp,ht',_⟩ := named_contact U.triangle rfl
  have hz := U.common_tip h J.left J.right he hp ht'
  obtain ⟨i',j',z',he',ha,hr,_⟩ := named_contact B.first.triangle rfl
  have hz' := B.first.common_tip h J.right J.left he' ha hr
  refine ⟨z,hz,?_⟩
  subst p t a r
  clear * - hn hz hz' he he' heq
  simp only [Sym2.eq_iff,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at *
  grind (splits := 15) only

theorem inner_unique (U : C.SideBase (tri u v x) s(u,v) s(u,x) p l t)
    (W : C.SideBase (tri u v x) s(u,v) s(u,x) q k m)
    (ht : t ∉ extended G F) (hm : m ∉ extended G F) : t = m := by
  obtain ⟨z,hz,hz'⟩ := B.inner_linked h hinj J hn U ht
  obtain ⟨c,hc,hc'⟩ := B.inner_linked h hinj J hn W hm
  clear * - hn hz hz' hc hc'
  rcases hz' with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    rcases hc' with ⟨rfl,ha,rfl,hr⟩|⟨rfl,hr,rfl,ha⟩ <;>
    simp only [Sym2.eq_iff,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at * <;>
    grind only

end GuardCertificate
end Tuza.ColorPlan
