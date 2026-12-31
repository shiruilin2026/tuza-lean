import Tuza.Extend19Improvement

/-! # Residual sites after exterior requests

A primary request facing any of the three funded classes is now
absent from the residual, whether the base shared a demand or shared
the exterior red. Hard selected sites have only scarce orientations
and every long list in such an orientation has at least six entries.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)




open MixedReceipts
variable [Nonempty V] (X : C.RegularIndex) (all : Bool)

abbrev ExteriorY19 := (X.MainY21 ⊕ ↥(fans (X.freshOrder19 X.fullMixed21))) ⊕
  ↥(fans (X.extOrder19 X.paidGZD19 all))
abbrev ExteriorK19 := (X.MainBook21 ⊕ ↥(rest (X.freshOrder19 X.fullMixed21))) ⊕
  ↥(rest (X.extOrder19 X.paidGZD19 all))

include h hi in
theorem registeredExt19 :
    X.OpenRegister19 (X.paidExt19 all) (X.creditGZD19 + X.extCredit19 X.paidGZD19 all)
      (X.ExteriorY19 all) (X.ExteriorK19 all) :=
  ((X.registeredGZ21 h hi).combine (X.fresh_registered19 h _) (X.fresh_disjoint19 _)).asOpen19.with_ext19
    h all

theorem necessary_ext19 {p : Sym2 V} (hu : i ∈ X.openClaims (X.paidExt19 true))
    (A : C.PrimeRule (X.entry i) {f,p,k} W e f r) (J : C.PriorityJoin (X.entry i) U f p k) :
    U ∉ X.mainGroup := by
  intro hs
  exact ((X.openExt19 true).mp hu).2 ⟨⟨e,f,p,k,r,W,⟨U,hs⟩,J,A⟩,.inr rfl⟩

include h in
theorem prime_boundary19 (hu : i ∈ X.openClaims (X.paidExt19 true))
    (A : C.PrimeRule (X.entry i) T W e f r) :
    ∃ U p k, C.PriorityJoin (X.entry i) U f p k ∧ T = {f,p,k} ∧ U ∉ X.mainGroup := by
  obtain ⟨ht,p,_,k,hk,rfl⟩ := C.mem_basicTriangles.mp A.primary
  obtain ⟨U,hU,hne,hm⟩ := A.partner
  have hu' : p ∈ U := by
    obtain ⟨a,ha,ha'⟩ := not_disjoint_iff.mp hm
    rw [mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact False.elim (hne (singleton_injective (h.feasible.owner hU A.single
        (show a ∈ support {U} by simpa using ha') (by simpa using A.short))))
    · exact ha'
    exact False.elim (hk (mem_union_left _ (IsFeasible.single_sub hU ha')))
  have J : C.PriorityJoin (X.entry i) U f p k := ⟨A.single,hU,A.short,hu',hk,ht⟩
  exact ⟨U,p,k,J,rfl,X.necessary_ext19 hu A J⟩

include h in
theorem common_boundary19 {p q d : Sym2 V} (hu : i ∈ X.openClaims (X.paidExt19 true))
    (A : C.ThirdGrowth (X.entry i) e f g r) (B : C.Primary f p r)
    (hp : SinglePartner F (X.entry i) {f,p,r}) (hf : C.fullTriangles f ⊆ C.basicTriangles f)
    (J : C.SideBase (X.entry i) e g q d r) (D : C.PriorityJoin (X.entry i) U f p r) :
    U ∉ X.mainGroup :=
  X.necessary_ext19 hu (A.common_rule h B hp hf J) D

include h in
theorem same_boundary19 {p : Sym2 V} (hu : i ∈ X.openClaims (X.paidExt19 true))
    (A : C.ThirdGrowth (X.entry i) e f g k) (hg : C.fullTriangles g = ∅)
    (hb : (C.baseTriangles f).card ≤ 1) (B : C.Primary f p k)
    (hp : SinglePartner F (X.entry i) {f,p,k}) :
    ∃ U, C.PriorityJoin (X.entry i) U f p k ∧ U ∉ X.mainGroup := by
  obtain ⟨U,D,hd⟩ := X.remaining_ext19 h true hu A hg hb B hp
  exact ⟨U,D,hd.resolve_right (fun hh => Bool.noConfusion hh.1)⟩

theorem hard_boundary19 {j : X.extGroup19 X.paidGZD19 all}
    (hj : j ∈ X.extHard19 X.paidGZD19 all) (A : X.Exterior19 j.val) :
    A.dest.val ∈ C.scarceSites ∧ 6 ≤ (C.fullTriangles A.e).card := by
  have hh : ¬ A.Cheap := fun hc => (X.ext_hard19 X.paidGZD19 all j).mp hj ⟨_,hc⟩
  exact ⟨not_not.mp (fun hn => hh (.inl hn)),Nat.lt_of_not_ge (fun hn => hh (.inr hn))⟩

def ExteriorObstacle19 (i : Fin (singleCount F)) : Prop :=
  X.OppositeResidual i ∨
    (X.PrimeResidual i ∧ ∃ W U e f p k r, C.PrimeRule (X.entry i) {f,p,k} W e f r ∧
      C.PriorityJoin (X.entry i) U f p k ∧ U ∉ X.mainGroup) ∨
    X.GiantResidual i ∨
    ((∃ e f g r t, C.ShortDuo (X.entry i) e f g r t) ∧ X.DuoResidual i) ∨
    X.MultipleResidual i ∨ 21 < (contactVertices G (X.entry i)).card

include h hi in
theorem exterior_obstacle19 (hu : i ∈ X.openClaims (X.paidExt19 true)) :
    X.ExteriorObstacle19 i := by
  rcases X.local_claim_obstruction h hi (mem_sdiff.mp hu).1 with
      (ha|ha|ha|ha|ha)|ha
  · exact .inl ha
  · refine .inr (.inl ⟨ha,?_⟩)
    obtain ⟨T,W,e,f,r,D,_⟩ := ha
    obtain ⟨U,p,k,J,rfl,hn⟩ := X.prime_boundary19 h hu D
    exact ⟨_,_,_,_,_,_,_,D,J,hn⟩
  · exact .inr (.inr (.inl ha))
  · exact .inr (.inr (.inr (.inl ha)))
  · exact .inr (.inr (.inr (.inr (.inl ha))))
  exact .inr (.inr (.inr (.inr (.inr ha))))

end
end Tuza.ColorPlan.RegularIndex

