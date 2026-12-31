import Tuza.BookRelease

/-! # Forced base locations on the two sides with different reds -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ : V}

theorem SideBase.join_red (U : C.SideBase (tri u v x) s(u,v) e q d s(v,w))
    (hn : [u,v,w,x,y].Nodup) : e = s(v,x) ∧ q = s(x,w) := by
  have he := U.contact.side
  obtain ⟨i,j,z,rfl,rfl,hr,_⟩ := named_contact U.triangle rfl
  clear U
  simp only [OffPriority,Sym2.eq_iff,List.mem_cons,List.not_mem_nil,List.nodup_cons,List.nodup_nil] at *
  grind only

theorem SideBase.other_red (U : C.SideBase (tri u v x) s(u,v) e q d s)
    (B : C.SideContact (tri u w y) s(u,w) k b s) (hn : [u,v,w,x,y].Nodup)
    (hk : k = s(α,β)) (hb : b = s(α,γ)) (hs : s = s(β,γ))
    (ho : γ ∉ [u,w,v,y,x]) : e = s(u,x) ∧ k = s(u,y) ∧ b = s(y,γ) ∧ q = s(x,γ) := by
  subst k b s
  have he := U.contact.side
  have h₁ := B.side
  obtain ⟨i,j,z,rfl,rfl,hr,_⟩ := named_contact U.triangle rfl
  clear U B
  simp only [OffPriority,Sym2.eq_iff,List.mem_cons,List.not_mem_nil,List.nodup_cons,List.nodup_nil] at *
  grind (splits := 18) only

namespace PriorityJoin
variable (J : C.PriorityJoin (tri u v x) (tri u w y) s(u,v) s(u,w) s(v,w))
    (A : C.Giant (tri u v x) s(u,v) e m a r i)
    (B : C.Giant (tri u w y) s(u,w) k n b s j)
    (hrt : r ≠ s(v,w)) (hst : s ≠ s(v,w)) (hrs : r ≠ s) (hn : [u,v,w,x,y].Nodup)

include J h A B hrt hst hrs hn

theorem forced_location (U : C.SideBase (tri u v x) s(u,v) p q d l) :
    (e = s(v,x) ∧ q = s(x,w) ∧ l = s(v,w)) ∨
    (∃ z, e = s(u,x) ∧ k = s(u,y) ∧ b = s(y,z) ∧ q = s(x,z)) := by
  have hred := J.different_red h A B hrt hst hrs U
  have heq := A.side_on U (by grind only)
  subst p
  rcases hred with rfl|rfl
  · exact .inl ⟨(U.join_red hn).1,(U.join_red hn).2,rfl⟩
  obtain ⟨α,β,γ,hk,hb,hl,_⟩ := named_contact B.triangle rfl
  have J' := J.flip
  rw [Sym2.eq_swap (a := v) (b := w)] at J'
  have hn' : [u,w,v,y,x].Nodup := by simp at hn ⊢; grind only
  have ho := (B.side h.feasible).outer_tip h J' (A.quiet h) B.outer
    (by rw [Sym2.eq_swap]; exact hst) hn' hk hb hl
  exact .inr ⟨γ,U.other_red (B.side h.feasible) hn hk hb hl ho⟩

theorem forced_join (U : C.SideBase (tri u v x) s(u,v) p q d l) :
    e = s(v,x) ∧ q = s(x,w) ∧ l = s(v,w) := by
  rcases J.forced_location h A B hrt hst hrs hn U with H|⟨z,he,hk,hb,hq⟩
  · exact H
  obtain ⟨k',q',d',r',V⟩ := B.side_exists h.feasible
  have J' := J.flip
  rw [Sym2.eq_swap (a := v) (b := w)] at J'
  have hn' : [u,w,v,y,x].Nodup := by simp at hn ⊢; grind only
  have hh := J'.forced_location h B A (by rw [Sym2.eq_swap]; exact hst)
    (by rw [Sym2.eq_swap]; exact hrt) hrs.symm hn' V
  rcases hh with ⟨hh,_⟩|⟨z',_,_,ha,hq'⟩
  · rw [hk,Sym2.eq_iff] at hh
    simp at hn
    grind only
  have hi := J.spokes h A B hrt hst hrs
  subst j q q' a b
  have hxy : x ≠ y := by simp at hn; grind only
  exact (U.call.no_cross V.call h.feasible A.book A.spoke B.spoke hxy).elim

end PriorityJoin
end Tuza.ColorPlan

