import Tuza.DuoForcedShared
import Tuza.MultipleHigh

/-! # Priority exclusions even for marked opposite contacts -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {u v w x y c : V}

namespace GuardLink
variable (J : C.GuardLink u v x w y) (hn : [u,v,w,x,y].Nodup)
    (M : C.MultipleHigh (tri u v x) s(u,v) e s(v,w))

include h hi J hn M

theorem high_base (B : C.SideBase (tri u w y) s(u,w) k b m s) : s = s(v,w) := by
  by_contra hst
  have hs : s ∈ extended G F :=
    by_contra fun hs => hst (J.high_red h hi hn M B.contact hs (.inr ⟨_,B.call⟩))
  let Q := fun r => ∃ a d, C.SideBase (tri u v x) s(u,v) e a d r ∧ Retained s(v,w) b s a r
  have lost (r) (hr : C.ExteriorOption e r) (hq : ¬ Q r) :
      (e = s(v,x) ∧ r = s(v,w)) ∨ (e = s(u,x) ∧ {e,b,r} ∈ triangles G) := by
    obtain ⟨a,d,A⟩ := hr.side M.edge M.other
    obtain ⟨α,β,c,hk,hb,hs',_⟩ := named_contact B.triangle rfl
    have hl := fun hh => hq ⟨a,d,A,hh⟩
    rcases J.lost_option h hn M A B.contact hr.1 hl hb hs' hk with H|⟨he,_⟩
    · exact .inl H
    have hrt : r ≠ s(v,w) := by
      rintro rfl
      have hh := he.symm.trans (A.join_red hn).1
      simp at hn
      rw [Sym2.eq_iff] at hh
      grind only
    have hab : a = b := by_contra fun hh => hl ⟨hrt,fun he => hr.1 (he.symm ▸ hs),hh⟩
    exact .inr ⟨he,hab ▸ A.triangle⟩
  have H : Two (fun r => C.ExteriorOption e r ∧ Q r) := by
    rcases M.many with hh|⟨hh,hbasic⟩
    · apply hh.keep_two
      intro r q hr hq hr' hq'
      have hne : s(u,x) ≠ s(v,x) := by simp at hn; rw [ne_eq,Sym2.eq_iff]; grind only
      rcases lost _ hr hr' with ⟨h₁,rfl⟩|⟨h₁,ha⟩ <;>
        rcases lost _ hq hq' with ⟨h₂,rfl⟩|⟨h₂,hb⟩
      · rfl
      · exact (hne (h₂.symm.trans h₁)).elim
      · exact (hne (h₁.symm.trans h₂)).elim
      rw [pair_comm] at ha hb
      exact partner_of_same_red ha hb
    have all (r) (hr : C.ExteriorOption e r) : Q r := by
      by_contra hq
      rcases lost _ hr hq with ⟨_,rfl⟩|⟨he,_⟩
      · exact C.basic_not_base h J.left M.edge hbasic hr.2
      subst e
      obtain ⟨_,_,_,ht⟩ := hbasic
      obtain ⟨z,hz,hz'⟩ := common_vertex_in_triangle ht (by simp : s(u,x) ∈ _) (by simp : s(v,w) ∈ _)
      rw [Sym2.mem_iff] at hz hz'
      simp at hn
      grind only
    obtain ⟨r,q,hr,hq,hne⟩ := hh
    exact ⟨r,q,⟨hr,all r hr⟩,⟨hq,all q hq⟩,hne⟩
  obtain ⟨r,q,⟨hr,_,_,A,ha⟩,⟨hq,_,_,U,hu⟩,hne⟩ := H
  have hc := J.flip.retained_clash h hi B A hr.1 ha.join ⟨hst,ha.fixed.symm,ha.base.symm⟩
    (fun _ hB hd => False.elim ((A.ord_input h J.left).no_zone h.feasible hB hd))
  have hc' := J.flip.retained_clash h hi B U hq.1 hu.join ⟨hst,hu.fixed.symm,hu.base.symm⟩
    (fun _ hB hd => False.elim ((U.ord_input h J.left).no_zone h.feasible hB hd))
  exact Clashes.meet h.feasible (C.calls_free h.feasible B.call) hc.flip hc'.flip
    (A.apart h hi U hr.1 hq.1 hne)

end GuardLink

namespace MultipleHigh
variable (M : C.MultipleHigh S f e t) (J : C.PriorityJoin S T f g t)
include h hi M J

theorem key_red (hk : k ∈ T) (hkg : k ≠ g) (B : C.BaseKey k s) : s = t := by
  obtain ⟨b,m,q,hb,hs,hq,ht⟩ := B
  have H : C.SideBase T g k b m q := ⟨hk,hkg,ht,hb,hq⟩
  obtain ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  obtain rfl := GuardLink.high_base h hi J hn M H
  exact (C.tag_exterior J.outer hs).symm

theorem no_priority (hs : T ∈ C.scarceSites) : ¬ C.FanPriority T g := by
  intro hp
  cases hp with
  | double hk hkg hh =>
    obtain ⟨s,n,B,H,hn⟩ := hh
    exact hn ((M.key_red h hi J hk hkg B).trans (M.key_red h hi J hk hkg H).symm)
  | both hk hm hkg hmg hkm B H =>
    obtain rfl := M.key_red h hi J hk hkg B
    obtain rfl := M.key_red h hi J hm hmg H
    exact C.exterior_pair h J.right J.second hk hm hkg.symm hmg.symm hkm
      (J.flip.basic h.feasible).any (.inr B) (.inr H) J.outer
  | mixed _ hk _ hkg _ hb ho ht =>
    exact J.scarce_quiet h hs _ hk hkg _ ⟨ho,_,hb.nonbase,ht⟩

end MultipleHigh
end
end Tuza.ColorPlan
