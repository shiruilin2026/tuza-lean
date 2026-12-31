import Tuza.DuoLinkedForces

/-! # A priority opponent forces the second shared red -/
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


variable {α x y z w u v : V}
open Tuza.Requests
open scoped Classical

namespace PriorityJoin
variable (J : C.GuardLink u v x w y) (hn : [u,v,w,x,y].Nodup)
    (hs : tri u w y ∈ C.scarceSites)
    (U : C.SideBase (tri u v x) s(u,v) e a d r) (hr : r ∉ extended G F)
    (hrt : r ≠ s(v,w))
include h hi J hn hs U hr hrt

theorem scarce_unique {b' m' : Sym2 V}
    (B : C.SideBase (tri u w y) s(u,w) k b m s)
    (H : C.SideBase (tri u w y) s(u,w) g b' m' t)
    (hB : s = s(v,w) ∨ s = r) (hH : t = s(v,w) ∨ t = r) : k = g ∧ s = t := by
  have hu : s(u,y) ≠ s(w,y) := by simp at hn; rw [ne_eq,Sym2.eq_iff]; grind only
  rcases hB with rfl|rfl <;> rcases hH with rfl|rfl
  · exact ⟨(B.reversed_join hn).1.trans (H.reversed_join hn).1.symm,rfl⟩
  · obtain ⟨hk,hb,_⟩ := B.reversed_join hn
    obtain ⟨hg,hb'⟩ := J.scarce_align h hn hs U hr hrt H
    have hkg : k ≠ g := by rw [hk,hg]; exact hu.symm
    have hh := (C.two_base_contacts_apart h hi J.right B.edge H.edge hkg B.triangle H.triangle
      rfl rfl B.call H.call B.red H.red (.inl ⟨J.outer,rfl⟩) (.inl ⟨hr,rfl⟩) hrt.symm).2
    exact False.elim (hh y (by rw [hb]; simp) hb')
  · obtain ⟨hg,hb',_⟩ := H.reversed_join hn
    obtain ⟨hk,hb⟩ := J.scarce_align h hn hs U hr hrt B
    have hkg : k ≠ g := by rw [hk,hg]; exact hu
    have hh := (C.two_base_contacts_apart h hi J.right B.edge H.edge hkg B.triangle H.triangle
      rfl rfl B.call H.call B.red H.red (.inl ⟨hr,rfl⟩) (.inl ⟨J.outer,rfl⟩) hrt).2
    exact False.elim (hh y hb (by rw [hb']; simp))
  exact ⟨(J.scarce_align h hn hs U hr hrt B).1.trans (J.scarce_align h hn hs U hr hrt H).1.symm,rfl⟩

end PriorityJoin

namespace LinkedBase
variable {a' d' r' : Sym2 V}
variable (A : C.LinkedBase S f e a d p l r) (J : C.PriorityJoin S T f g t)
  (U : C.SideBase S f e a' d' r') (hr' : r' ∉ extended G F) (hne : r ≠ r')
include A J h hi U hr' hne

theorem opposite_unique (hrt : r' ≠ t) (hs : T ∈ C.scarceSites)
    (hk : k ∈ T) (hkg : k ≠ g) (B : C.BaseKey k s)
    (hm : m ∈ T) (hmg : m ≠ g) (H : C.BaseKey m n) : k = m ∧ s = n := by
  have hB := A.shared_limit_key h hi J U hr' hne hrt hk hkg B
  have hH := A.shared_limit_key h hi J U hr' hne hrt hm hmg H
  have ht : s ∉ extended G F := hB.elim (fun h => h.symm ▸ J.outer) (fun h => h.symm ▸ hr')
  have hu : n ∉ extended G F := hH.elim (fun h => h.symm ▸ J.outer) (fun h => h.symm ▸ hr')
  obtain ⟨_,_,W⟩ := (show C.ExteriorOption k s from ⟨ht,B⟩).side hk hkg
  obtain ⟨_,_,Z⟩ := (show C.ExteriorOption m n from ⟨hu,H⟩).side hm hmg
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  exact J.scarce_unique h hi hn hs U hr' hrt W Z hB hH

theorem priority_forces (hs : T ∈ C.scarceSites) (hp : C.FanPriority T g) : r' = t := by
  by_contra hrt
  cases hp with
  | double hk hkg hh =>
    obtain ⟨s,n,B,H,hn⟩ := hh
    exact hn (A.opposite_unique h hi J U hr' hne hrt hs hk hkg B hk hkg H).2
  | both hk hm hkg hmg hkm B H =>
    exact hkm (A.opposite_unique h hi J U hr' hne hrt hs hk hkg B hm hmg H).1
  | mixed _ hk _ hkg _ hb ho ht =>
    exact J.scarce_quiet h hs _ hk hkg _ ⟨ho,_,hb.nonbase,ht⟩

end LinkedBase

include h hi in
theorem ShortDuo.priority_exterior (A : C.ShortDuo S e f g r s)
    (he : 2 ≤ (C.exteriorBases e).card) (hf : 1 ≤ (C.exteriorBases f).card)
    (hp : C.DuoPriority S f s) : C.ExteriorOption e s := by
  obtain ⟨T,hs,b,J,hp⟩ := hp
  obtain ⟨_,hsub,_⟩ := A.both_grow h hi he hf
  rw [←card_exteriorOptions A.single A.left] at he
  rw [←card_exteriorOptions A.single A.right] at hf
  obtain ⟨k,hk⟩ := card_pos.mp hf
  obtain ⟨_,_,_,_,B⟩ := linked_of_exterior A.left A.right A.ef
    (mem_exteriorOptions.mp (hsub hk)) (mem_exteriorOptions.mp hk)
  obtain ⟨m,hm,hne⟩ := (option_two he).avoid k
  obtain ⟨_,_,U⟩ := hm.side A.left A.ef
  exact B.priority_forces h hi J U hm.1 hne.symm hs hp ▸ hm

end
end Tuza.ColorPlan
