import Tuza.DuoCheapWitness

/-! # Three possible collisions with a fixed opposing contact -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n b' l' s' : Sym2 V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
variable {α x y z w u v : V}


def DuoBaseHit (C : ColorPlan G F) (S : Edges V) (p a : Sym2 V) : Prop :=
  p ≠ a ∧ ∃ b, C.DuoMates a b ∧ ∃ u ∈ a, u ∈ p ∧ ∃ v ∈ b, s(u,v) ∈ S

def DuoRedHit (C : ColorPlan G F) (S : Edges V) (k s l : Sym2 V) : Prop :=
  ∃ f ∈ S, ∃ a d, C.Calls a d ∧ {f,a,s} ∈ triangles G ∧ C.Clashes l d ∧
    ∃ z ∈ a, z ∈ s ∧ z ∉ k ∧ ∃ x ∈ k, x ∈ s

def DuoThrough (C : ColorPlan G F) (S T : Edges V) (p k b s l : Sym2 V) : Prop :=
  (∃ e, C.PriorityJoin T S p e s) ∨ C.DuoBaseHit S p b ∨ C.DuoRedHit S k s l

include h hi

theorem DuoRedHit.unique (hs : {S} ∈ F) (hw : {W} ∈ F)
    (hl : C.Calls b l) (H : C.DuoRedHit S k s l) (J : C.DuoRedHit W k s l) : S = W := by
  obtain ⟨e,he,a,d,ha,hu,hc,z,hz,hzr,hzk,x,hx,hx'⟩ := H
  obtain ⟨e',he',a',d',ha',hu',hc',y,hy,hyr,hyk,_⟩ := J
  have hz' : z = y := by
    induction s using Sym2.ind with
    | h u v =>
      rw [Sym2.mem_iff] at hzr hyr hx'
      grind only
  subst y
  obtain rfl := ha.same_if_clash h hi ha' (C.calls_free h.feasible hl) hc hc' hz hy
  rw [insert_comm] at hu hu'
  obtain rfl := partner_of_same_red hu hu'
  exact singleton_injective (h.feasible.owner hs hw (by simpa using he) (by simpa using he'))

namespace GuardLink
variable (J : C.GuardLink u v x w y) (hn : [u,v,w,x,y].Nodup) (hs : tri u w y ∈ C.scarceSites)
    (A : C.SideBase (tri u v x) s(u,v) f a d r)
    (hr : r ∉ extended G F) (hrt : r ≠ s(v,w))
include J hn hs A hr hrt

theorem through_base (H : C.ExteriorOption s(u,v) q)
    (B : C.SideBase (tri u w y) s(u,w) k a l s) :
    C.DuoBaseHit (tri u v x) s(u,w) a := by
  obtain ⟨c,hc,_,_,ha,_⟩ := J.reserve_base h hn hs A hr hrt B
  obtain ⟨b',l',U⟩ := H.side J.first A.other.symm
  have hne : r ≠ q := by
    rintro rfl
    exact (show C.LinkedBase (tri u v x) s(u,v) f a d b' l' r from
      ⟨A,U,hr⟩).base_ne h J B.contact rfl
  obtain ⟨P,hap⟩ := C.two_base_contacts_apart h hi J.left A.edge U.edge A.other
    A.triangle U.triangle rfl rfl A.call U.call A.red U.red
    (.inl ⟨hr,rfl⟩) (.inl ⟨H.1,rfl⟩) hne
  obtain ⟨z,hz,hz'⟩ := common_vertex_in_triangle U.triangle
    (by simp : b' ∈ _) (by simp : s(u,v) ∈ _)
  obtain rfl := (Sym2.mem_iff.mp hz').resolve_left
    (fun h => hap u (by simp [ha]) (h ▸ hz))
  refine ⟨?_,_,⟨_,_,A.call,U.call,P⟩,u,by simp [ha],by simp,z,hz,J.first⟩
  rw [ha,ne_eq,Sym2.eq_iff]
  simp at hc
  grind only

theorem through_red (B : C.SideBase (tri u w y) s(u,w) k b l r)
    (D : C.SideBase (tri u w y) s(u,w) m b' l' s')
    (hap : Apart l l') (hst : s' ≠ s(v,w)) :
    C.DuoRedHit (tri u v x) k r l' := by
  obtain ⟨c,hc,_,hk,hb,ha,hrr⟩ := J.reserve_red h hn hs A hr hrt B
  have hba : b' ≠ a := by
    rintro rfl
    obtain ⟨z,hz,_,_,ha',_,_⟩ := J.reserve_base h hn hs A hr hrt D
    have hh := ha.symm.trans ha'
    rw [Sym2.eq_iff] at hh
    simp at hc hn hz
    grind only
  have hsr : s' ≠ r := by
    rintro rfl
    obtain ⟨_,_,_,hm,_⟩ := J.reserve_red h hn hs A hr hrt D
    have he : m = k := hm.trans hk.symm
    have ht := D.triangle
    rw [he] at ht
    obtain rfl := partner_of_same_red B.triangle ht
    obtain rfl := B.call.same_base D.call h.feasible
    induction l using Sym2.ind with | h u v => exact hap u (by simp) (by simp)
  refine ⟨_,A.edge,_,_,A.call,A.triangle,
    (J.reserve_clash h hi A D hr hrt hst hsr hba).flip,c,by simp [ha],
    by simp [hrr],?_,u,by simp [hk],by simp [hrr]⟩
  simp at hc
  simp [hk,hc]

end GuardLink

theorem DuoOpposed.through (H : C.DuoOpposed S T)
    (B : C.SideBase T p k b l s) (D : C.SideBase T p m b' l' s')
    (hp : C.NoBasicOff T p) (hap : Apart l l') :
    C.DuoThrough S T p k b s l' ∨ C.DuoThrough S T p m b' s' l := by
  obtain ⟨e,g,t,f,r,q,J,hs,hf,hfe,U,hrt,H,_⟩ := H
  have he : g = p := by
    by_contra hn
    exact hp _ J.second hn _ (J.flip.basic h.feasible)
  subst g
  obtain ⟨a,d,A⟩ := U.side hf hfe
  by_cases ht : s = t
  · subst s
    exact .inl (.inl ⟨_,J.flip⟩)
  by_cases ht' : s' = t
  · subst s'
    exact .inr (.inl ⟨_,J.flip⟩)
  obtain ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  by_cases hba : b = a
  · subst b
    exact .inl (.inr (.inl (GuardLink.through_base h hi J hn hs A U.1 hrt H B)))
  by_cases hba' : b' = a
  · subst b'
    exact .inr (.inr (.inl (GuardLink.through_base h hi J hn hs A U.1 hrt H D)))
  by_cases hsr : s = r
  · subst s
    exact .inl (.inr (.inr (GuardLink.through_red h hi J hn hs A U.1 hrt B D hap ht')))
  by_cases hsr' : s' = r
  · subst s'
    exact .inr (.inr (.inr (GuardLink.through_red h hi J hn hs A U.1 hrt D B hap.symm ht)))
  exact False.elim (Clashes.meet h.feasible (C.calls_free h.feasible A.call)
    (J.reserve_clash h hi A B U.1 hrt ht hsr hba)
    (J.reserve_clash h hi A D U.1 hrt ht' hsr' hba') hap)

end
end Tuza.ColorPlan
