import Tuza.RouteTail
import Tuza.ThirdSplit

/-! # Permissions on actual designated long contacts at M (§14)
The page alternative uses the book draw itself and gives protection
on exactly half of the page draws, for every fixed coloring. -/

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


open ThirdGrowth (part before)
structure MPermission (C : ColorPlan G F) (S T : Finset (Sym2 V)) (f g t : Sym2 V) : Prop where
  joined : C.PriorityJoin S T f g t
  required : ¬ C.Dispensable T {f,g,t}
  noY : ¬ C.FacesY g
  noP : ¬ C.PriorityP T g
  noL : ∀ e r, ¬ C.PriorityL T g e r
  shared : C.PriorityBC T g →
    ∃ e ∈ T, e ≠ g ∧ C.ExteriorOption e t ∧ (C.baseTriangles e).card = 2
  regular : ∀ (X : C.RegularIndex) (P : X.Plans) (z : X.sites), X.single z = T →
    ∃ Q : X.Orders, X.totalOrders P Q ≤ 5 ∧ ∀ w, f ∈ (Q w z g).active true
  page : ∀ (X : C.RegularIndex) (P : X.Plans) (K : C.BlockKit) e m p r i,
    C.KMember T g e m p r i →
      (𝔼 π, bit (¬shortPage i p π)) = 1/2 ∧
      ∃ (Y : PageDraw V → C.MarkBuy) (Q : PageDraw V → X.Orders),
        (𝔼 π, ((markBill (C := C) (Y π) : ℝ) + X.totalOrders P (Q π))) ≤ 86 ∧
        ∀ σ c π, ¬shortPage i p π → ¬K.secured true σ c {f,g,t} →
          ¬ Disjoint {f,g,t} (Y π true σ c)
  priority : (𝔼 π, bit (before S T π)) = 1/2 ∧ (𝔼 π, bit (before T S π)) = 1/2 ∧
    ∀ π, before S T π ↔ ¬before T S π
  request : (1/2 ≤ 𝔼 a, bit (part f g t 44 (by decide) a)) ∧
    ∃ B : Purchase (Finset (Sym2 V)) V, Tuza.Requests.bill B = 11 ∧
      ∀ a c, part f g t 44 (by decide) a → act f g c → g ∈ B true a c

include h hinj in
theorem AtM.grant (A : C.AtM S f) (J : C.PriorityJoin S T f g t) :
    C.MPermission S T f g t := by
  have W := J.common h.feasible
  obtain ⟨hP,hL,hBC⟩ := A.priority h hinj J
  refine ⟨J,A.guard h hinj J,A.no_Y h J,hP,hL,hBC,?_,?_,ThirdGrowth.paired W,?_⟩
  · intro X P z hz
    subst T
    refine ⟨X.oneOrder h.feasible z S f false,?_,fun w => X.one_active h.feasible
      W.swap false w (.inr rfl)⟩
    rw [X.one_total h hinj P W.swap]
    norm_num
    linarith only [(P.p_bounds z).2]
  · intro X P K e m p r i D
    have hh : (𝔼 π, bit (shortPage i p π)) = 1/2 := D.toShortSpoke.selected_half
    obtain ⟨Y,Q,hQ,hY⟩ := D.individual_payment h hinj K X P False
    refine ⟨by simp only [bit_inverse,expect_sub_distrib,Fintype.expect_const,hh]; norm_num,
      Y,Q,by simpa using hQ,?_⟩
    intro σ c π hp hu hd
    have I : C.Incidence T {f,g,t} g t :=
      ⟨J.contact,W.contact h.feasible,J.second,C.single_edge_blue h.feasible J.right J.second,
        f,C.single_edge_blue h.feasible J.left J.first,t,.inl J.outer,.inl ⟨J.outer,rfl⟩,
        insert_comm _ _ _⟩
    exact hp (hY π true σ c _ _ _ I hu hd).2.2.2.1
  simpa [show (44 : ℚ)/4 = 11 by norm_num] using ThirdGrowth.portions W 44 (by decide) (by decide)

include h hinj in
theorem AtM.long_designation (A : C.AtM S f) (ht : W ∈ C.basicTriangles f)
    (hp : SinglePartner F S W) :
    ∃ T g t, W = {f,g,t} ∧ C.MPermission S T f g t := by
  obtain ⟨ht,g,_,t,ho,rfl⟩ := C.mem_basicTriangles.mp ht
  obtain ⟨T,hT,hne,hm⟩ := hp
  obtain ⟨a,ha,hT'⟩ := not_disjoint_iff.mp hm
  obtain ⟨_,_,_,_,B⟩ := id A
  rw [mem_insert,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · exact False.elim (hne (singleton_injective (h.feasible.owner hT B.lists.single
      (by simpa using hT') (by simpa using B.lists.long))))
  · exact ⟨T,_,_,rfl,A.grant h hinj ⟨B.lists.single,hT,B.lists.long,hT',ho,ht⟩⟩
  exact False.elim (ho (mem_union_left _ (IsFeasible.single_sub hT hT')))

include h hinj in
theorem PatternM.long_permissions {U Z : Finset (Sym2 V)}
    (D : C.PatternM S T U W Z f r) (A : C.AtM S f) :
    (∃ R g t, W = {f,g,t} ∧ C.MPermission S R f g t) ∧
    ((∃ R g t, Z = {f,g,t} ∧ C.MPermission S R f g t) ∨ SinglePartner F S T) := by
  exact ⟨A.long_designation h hinj (by rw [D.lists]; simp) D.designation.1,
    D.designation.2.imp_left (A.long_designation h hinj (by rw [D.lists]; simp))⟩

end
end Tuza.ColorPlan
