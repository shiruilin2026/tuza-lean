import Tuza.MultipleUniform
import Tuza.DuoDraws

/-! # Both-demand exterior overlap excludes all three delegation rules (§16) -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


namespace DoubleLinked
variable (D : C.DoubleLinked S f e) (J : C.PriorityJoin S T f g r)
include D J h hinj

theorem strict_base (he : k ∈ T) (hne : k ≠ g) (hk : C.BaseKey k t) : t = r := by
  obtain ⟨b,d,s,hc,htag,hr,ht⟩ := hk
  have hh := D.book_red h hinj J (show C.SideBase T g k b d s from ⟨he,hne,ht,hc,hr⟩).contact (.inr ⟨_,hc⟩)
  subst s
  exact (C.tag_exterior J.outer htag).symm

theorem rigid : C.DuoRigid T g r :=
  fun _ _ _ B ho hb => D.book_red h hinj J B (hb.imp_left fun h => ⟨h,ho⟩)

theorem no_priority : ¬ C.FanPriority T g := by
  intro hp
  have key := J.flip.basic h.feasible
  cases hp with
  | double he heg hd =>
    obtain ⟨k,l,hk,hl,hkl⟩ := hd
    exact hkl ((D.strict_base h hinj J he heg hk).trans (D.strict_base h hinj J he heg hl).symm)
  | both he hf heg hfg hef hk hl =>
    rw [D.strict_base h hinj J he heg hk] at hk
    rw [D.strict_base h hinj J hf hfg hl] at hl
    exact C.exterior_pair h J.right J.second he hf heg.symm hfg.symm hef key.any
      (.inr hk) (.inr hl) J.outer
  | @mixed u v k b t he hf heg hfg hk hb hr ht =>
    rw [D.strict_base h hinj J he heg hk] at hk
    obtain ⟨i,hi,hb',_⟩ := id hb
    have hh := D.book_red h hinj J ⟨hf,hfg,ht,⟨i,hi,hb'⟩,.inl hr⟩ (.inl ⟨hb,hr⟩)
    subst t
    have key' : C.BasicKey v r := ⟨J.outer,_,hb.nonbase,ht⟩
    by_cases hh : u = v
    · exact C.basic_not_base h J.right he (hh.symm ▸ key') hk
    exact C.exterior_pair h J.right J.second he hf heg.symm hfg.symm hh key.any
      (.inr hk) key'.any J.outer

end DoubleLinked

namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}

variable (Z : C.KLabels X.shortMembers)
include h hinj

theorem linked_free (A : C.DoubleLinked (X.entry i) f e) (ht : T ∈ C.basicTriangles f)
    (w : JointDraw V) : ¬ X.Delegates X.paidSitesAll (X.selectedRule Z w) i T := by
  rintro H
  obtain ⟨S,_,g,y,r,J,rfl,_⟩ := id H
  have hy : y = f := by
    obtain ⟨_,p,_,s,_,heq⟩ := C.mem_basicTriangles.mp ht
    exact (X.join_right h J A.first (by rw [heq]; simp)).symm
  subst y
  have hd := A.rigid h hinj J.flip
  rcases (X.same_delegation h Z J H).2 with hy|hp|hk
  · exact hd.no_fan h J hy
  · exact A.no_priority h hinj J.flip hp.2.1
  exact no_short_rule h hd J hk.2.1

theorem linked_half (A : C.DoubleLinked (X.entry i) f e) (ht : T ∈ C.basicTriangles f) :
    X.OpenHalf X.paidSitesAll (X.selectedRule Z) i T := by
  norm_num [OpenHalf,X.linked_free h hinj Z A ht,bit]

theorem linked_near (A : C.DoubleLinked (X.entry i) f e) (ht : T ∈ C.basicTriangles f)
    (hn : X.Near X.paidSitesAll i T) (hr : ¬ X.ToRegular i T) :
    X.headRate X.paidSitesAll (X.selectedRule Z) i T = 0 := by
  rw [X.head_near _ _ hr hn]
  norm_num [X.linked_free h hinj Z A ht,bit]

end RegularIndex
end
end Tuza.ColorPlan
