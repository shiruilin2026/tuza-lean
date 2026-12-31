import Tuza.DuoThree
import Tuza.ScarceTargets
import Tuza.LinkedPriorities

/-! # Only two possible opposite reds with one common exterior addition -/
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

namespace LinkedBase
variable {a' d' r' : Sym2 V}
variable (A : C.LinkedBase S f e a d p l r) (J : C.PriorityJoin S T f g t)
  (U : C.SideBase S f e a' d' r') (hr' : r' ∉ extended G F) (hne : r ≠ r')
include A J h hi U hr' hne

theorem shared_limit (hrt : r' ≠ t) (B : C.SideBase T g k b m s) :
    s = t ∨ s = r' := by
  by_cases hs : s = t
  · exact .inl hs
  have hrs : s ≠ r := by
    rintro rfl
    exact A.reject_hit h hi J B.contact (.inr ⟨_,B.call⟩) U hr' hne
  have hc := J.flip.retained_clash h hi B A.side A.outer (A.join_ne h J)
    ⟨hs,hrs,A.base_ne h J B.contact⟩
    (fun _ hB hd => False.elim ((A.side.ord_input h J.left).no_zone h.feasible hB hd))
  have hab : b ≠ a' := by
    rintro rfl
    obtain rfl := B.call.same_base U.call h.feasible
    exact (A.separate_targets h hi U hr' hne J.left).2 hc.target
  right
  by_contra hh
  have hc' := J.flip.retained_clash h hi B U hr' hrt ⟨hs,hh,hab⟩
    (fun _ hB hd => False.elim ((U.ord_input h J.left).no_zone h.feasible hB hd))
  exact Clashes.meet h.feasible (C.calls_free h.feasible B.call) hc.flip hc'.flip
    (A.side.apart h hi U A.outer hr' hne)

theorem shared_limit_key (hrt : r' ≠ t) (hk : k ∈ T) (hkg : k ≠ g) (B : C.BaseKey k s) :
    s = t ∨ s = r' := by
  obtain ⟨b,m,y,hb,hs,hy,ht⟩ := B
  rcases A.shared_limit h hi J U hr' hne hrt
      (show C.SideBase T g k b m y from ⟨hk,hkg,ht,hb,hy⟩) with rfl|rfl
  · exact .inl (C.tag_exterior J.outer hs).symm
  exact .inr (C.tag_exterior hr' hs).symm

end LinkedBase

namespace PriorityJoin
include h

theorem scarce_quiet (J : C.PriorityJoin S T f g t) (hs : T ∈ C.scarceSites) :
    C.NoBasicOff T g := by
  intro k hk hkg r hr
  have hg := C.mem_basicTriangles.mpr ⟨J.flip.contact,_,C.single_nonbase h.feasible J.left J.first,
    _,J.outer,rfl⟩
  obtain ⟨hr,a,ha,ht⟩ := hr
  have hb := C.mem_basicTriangles.mpr ⟨ht,_,ha,_,hr,rfl⟩
  rcases (mem_filter.mp hs).2.2 _ hk _ J.second hkg with hh|hh
  · exact notMem_empty _ (hh ▸ hb)
  exact notMem_empty _ (hh ▸ hg)

theorem scarce_align (J : C.GuardLink u v x w y) (hn : [u,v,w,x,y].Nodup)
    (hs : tri u w y ∈ C.scarceSites)
    (U : C.SideBase (tri u v x) s(u,v) e a d r) (hr : r ∉ extended G F)
    (hrt : r ≠ s(v,w)) (B : C.SideBase (tri u w y) s(u,w) k b m r) :
    k = s(u,y) ∧ y ∈ b := by
  have J' := J.flip
  rw [Sym2.eq_swap (a := v) (b := w)] at J'
  have hn' : [u,w,v,y,x].Nodup := by simp at hn ⊢; grind only
  obtain ⟨_,_,hk,_,_,hb,_⟩ := J'.mixed_align h hn' B U.contact
    ((J.scarce_quiet h hs).quiet h) hr (by rw [Sym2.eq_swap]; exact hrt)
  exact ⟨hk,by rw [hb]; simp⟩

end PriorityJoin
end
end Tuza.ColorPlan
