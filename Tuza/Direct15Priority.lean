import Tuza.Direct15Target
import Tuza.ThirdGrant

/-! # §15. Common priority assignments and shared contacts
The long M rule tests the two edges of the same contact in the same
permutation used by the U and U₂ buyers. Shared R certifies the exact
red class needed for the long slot. -/
namespace Tuza.ColorPlan.RegularIndex.Direct15
open Finset Sym2 FullCut Tuza.Requests Draft14 Direct22 Draft19
open scoped BigOperators Classical
noncomputable section
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {P : X.Plans} {D : Direct20.Policy X} {T : Edges V}
    {o i : Fin (singleCount F)} {inbox : Finset (Edges V)} {allow : Allow V}
    {f g r e k p q a t l m : Sym2 V} {E : Finset (Fin (singleCount F))}
    {b : Bool} {s : Coin V} {w : JointDraw V} {u x v : V}
    {long : Fin (singleCount F) → Edges V → Prop} {U : JointDraw V → Supply F}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {L : Groups X} {O : L.other → Omission V} {N : Edges V → Tuza.Requests.Neighbor}

open Tuza.Credits.Priority (key)

open Tuza.Credits (bit)

theorem shared_of_rules {d : Sym2 V}
    (H : C.SharedRules (X.entry i) (X.entry o) g f t d) :
    SharedArm X o f t :=
  fun A Z hz => H.giant _ _ _ _ _ A _ _ _ _ Z hz

include h hi in
theorem shared_R {d n : Sym2 V}
    (A : C.ThirdGrowth (X.entry i) g e m r)
    (H : C.SideBase (X.entry i) g m a d r)
    (J : C.SideBase (X.entry i) g e p l t)
    (W : C.PriorityJoin (X.entry i) (X.entry o) g n t) :
    SharedArm X o n t :=
  shared_of_rules (A.shared_R h hi H J (W.common h.feasible) W.outer).geometry

section Supply
variable (Sel : Fin (singleCount F) → Sym2 V → Prop)

def meetsM (X : C.RegularIndex) (i : Fin (singleCount F)) (T : Edges V) : Prop :=
  ∃ o ∈ late X, ∃ f g t, Sel o f ∧ C.PriorityJoin (X.entry o) (X.entry i) f g t ∧ T = {f,g,t}

def beforeM (X : C.RegularIndex) (i : Fin (singleCount F)) (T : Edges V)
    (w : JointDraw V) : Prop :=
  ∀ o ∈ late X, ∀ f g t, Sel o f → C.PriorityJoin (X.entry o) (X.entry i) f g t →
    T = {f,g,t} → key w.1 g < key w.1 f

def priorityM (X : C.RegularIndex) (U : JointDraw V → Supply F)
    (w : JointDraw V) : Supply F := fun i T =>
  if meetsM Sel X i T then selectHead _ (beforeM Sel X i T) w else U w i T

theorem priorityM_apply (ho : o ∈ late X) (hf : Sel o f) :
    AgainstM X (priorityM Sel X U) o f := by
  intro i _ g t J _ w s ha
  have ht : meetsM Sel X i {f,g,t} := ⟨o,ho,f,g,t,hf,J,rfl⟩
  rw [priorityM,ite_eq_left ht] at ha
  exact ha o ho f g t hf J rfl

include h
theorem priorityM_mean (hu : MeanSupply X (early X) U) :
    MeanSupply X (early X) (priorityM Sel X U) := by
  intro i hi hp e A T ht hr h₁ h₂
  by_cases hm : meetsM Sel X i T
  case neg =>
    simp only [priorityM,ite_eq_right hm]
    exact hu i hi hp e A T ht hr h₁ h₂
  simp only [priorityM,ite_eq_left hm]
  obtain ⟨o,ho,f,g,t,hf,J,rfl⟩ := hm
  have he : beforeM Sel X i {f,g,t} = fun w => key w.1 g < key w.1 f := by
    funext w
    apply propext
    refine ⟨fun hh => hh o ho f g t hf J rfl,?_⟩
    intro hwin j _ p q y _ K ha
    obtain rfl := X.join_right h J K.second (by rw [ha];simp)
    obtain ⟨_,rfl⟩ := X.join_owner h J K ha
    exact hwin
  have hn : g ≠ f := by
    rintro rfl
    exact disjoint_left.mp (J.separate h.feasible) J.first J.second
  rw [selection_units,he,mean_first (fun π => bit (key π g < key π f)),priority_half hn]
  norm_num

end Supply

section Priority
variable {π : Order V} {permit permit' : Prop}
include h

theorem other_contact (J : C.PriorityJoin (X.entry o) (X.entry i) e g t)
    (H : otherLate X o f {e,g,t} π permit) :
    f = e ∧ X.AddedReceiver o e t ∧ ¬C.Dispensable (X.entry i) {e,g,t} ∧
      (permit ∨ (X.AddedReceiver i g t ∨ SharedArm X o e t → key π e < key π g)) := by
  obtain ⟨j,_,_,p,k,he,K,ha,hb,hq⟩ := H
  obtain rfl := X.join_right h J.flip K.first (by rw [insert_comm,he];simp)
  have he' : ({g,f,t} : Edges V) = {p,f,k} := by rw [insert_comm,he,insert_comm]
  obtain ⟨hi,rfl⟩ := X.join_owner h J.flip K.flip he'
  obtain rfl := X.entry.injective hi
  have hm : t ∈ ({f,g,k} : Edges V) := by rw [←he]; simp
  rw [mem_insert,mem_insert,mem_singleton] at hm
  have hf : t ≠ f := fun hh => J.outer (hh.symm ▸
    (mem_union_left _ (IsFeasible.single_sub J.left J.first)))
  have hg : t ≠ g := fun hh => J.outer (hh.symm ▸
    (mem_union_left _ (IsFeasible.single_sub J.right J.second)))
  obtain rfl := (hm.resolve_left hf).resolve_left hg
  exact ⟨rfl,ha,hb,hq⟩

theorem opposite_priority (J : C.PriorityJoin (X.entry o) (X.entry i) e g t)
    (H : otherLate X o f {e,g,t} π permit) (ha : ¬permit)
    (hb : X.AddedReceiver i g t ∨ SharedArm X o e t) :
    key π e < key π g :=
  ((other_contact h J H).2.2.2.resolve_left ha) hb

theorem no_both_long (hn : i ≠ o) (H : otherLate X o f T π permit)
    (H' : otherLate X i e T π permit') (ha : ¬permit) (hb : ¬permit') : False := by
  obtain ⟨j,_,hj,g,t,rfl,J,A,_,ha'⟩ := H
  have hm : ¬Disjoint {f,g,t} (X.entry i) := by
    obtain ⟨_,_,_,_,_,hu,K,_⟩ := H'
    exact not_disjoint_iff.mpr ⟨_,by rw [hu];simp,K.first⟩
  obtain rfl := X.other_unique h (J.incidence h.feasible) hm hn
    (X.incident_meets (partner J h.feasible)) hj
  rw [insert_comm] at H'
  obtain ⟨_,B,_,hb'⟩ := other_contact h J.flip H'
  exact lt_asymm ((ha'.resolve_left ha) (.inl B)) ((hb'.resolve_left hb) (.inl A))

end Priority

end
end Tuza.ColorPlan.RegularIndex.Direct15

