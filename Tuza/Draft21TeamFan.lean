import Tuza.Draft21TeamPool

namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)

namespace Draft14
open Tuza.Requests
open Tuza.Credits (Permission bit)
variable (D : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {T R W Z : Edges V} {e f r k : Sym2 V}

variable (L : C.KLabels X.shortMembers)


variable (A : X.DraftFamily K (late X))

variable {m : late X} {S : Edges V} {w : JointDraw V}

def fanClaim : Claim V := fun b _ T => b = true ∧ ∃ i : late X,
  T ∈ (A.row i).requests ∧ onY X i T

include h hi in
theorem fan_funded (ht : T ∈ (A.row m).requests)
    (hy : onY X m T) :
    9 ≤ (fund X K A m T : ℝ) - pageCost X L m T := by
  obtain ⟨S,hS,f,e,r,J,rfl,B⟩ := hy
  have hm : S ∈ X.mainGroup := mem_union_left _ hS
  have hn := X.delegate_near h X.mainGroup (fanLaw C) (i := m) (T := {f,e,r})
    ⟨_,hm,_,_,_,J,rfl,B⟩
  have hh : ¬∃ w, onPage X L m {f,e,r} w := by
    rintro ⟨w,U,_,g,a,t,W,he,hU,_⟩
    obtain rfl := X.join_right h W J.second (by rw [← he]; simp)
    obtain ⟨rfl,rfl⟩ := X.join_owner h J W he
    exact disjoint_left.mp X.no_repeat (mem_sdiff.mp hS).1 (mem_sdiff.mp hU).1
  rw [fund,ite_eq_left hn,pageCost,ite_eq_right hh,againstY X h hi K A ht J rfl B]
  norm_num [Offer.price,Offer.units]

abbrev Duties := Σ i : late X, (A.row i).requests

def tests (long : Edges V → Sym2 V) (S : Edges V) : Edges V :=
  univ.filter fun e => ∃ a : Duties X K A, ∃ r, C.PriorityJoin S (X.entry a.1) (long S) e r ∧
    a.2.val = {long S,e,r}

include h hi in
theorem tests_price (long : Edges V → Sym2 V)
    (H : ∀ S ∈ X.fanMembers, C.AtY S (long S)) :
    9 * (∑ S ∈ X.fanMembers, (tests X K A long S).card : ℕ) ≤ reserveY X K L A := by
  let Z := Σ S : X.fanMembers, tests X K A long S
  choose a r J he using fun z : Z => (mem_filter.mp z.2.property).2
  have hin : Function.Injective a := by
    intro u v huv
    have hv := J v
    have hv' := he v
    rw [← huv] at hv hv'
    have hh := (he u).symm.trans hv'
    have hg := X.join_right h hv (J u).second (by rw [← hh]; simp)
    rw [← hg] at hv hh
    have hS := (X.join_owner h (J u) hv hh).1
    obtain ⟨S,e⟩ := u
    obtain ⟨U,f⟩ := v
    change S.val = U.val at hS
    obtain rfl := Subtype.ext hS
    exact congrArg (Sigma.mk S) (Subtype.ext hg)
  let p (d : Duties X K A) := (fund X K A d.1 d.2 : ℝ) - pageCost X L d.1 d.2
  have hp (z : Z) : 9 ≤ p (a z) :=
    fan_funded X h hi K L A (a z).2.property ⟨_,z.1.property,_,_,_,J z,he z,H _ z.1.property⟩
  have ht : (∑ z : Z, (9 : ℝ)) ≤ ∑ d, p d := by
    refine (sum_le_sum (s := univ) (fun z _ => hp z)).trans ?_
    rw [←sum_image hin.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun d _ _ =>
      sub_nonneg.mpr (Rat.cast_le.mpr (page_funded X h hi K L A d.2.property))
  simp only [sum_const,nsmul_eq_mul,card_univ,Z,Fintype.card_sigma,Fintype.card_coe] at ht
  rw [sum_coe_sort X.fanMembers (fun S => (tests X K A long S).card),mul_comm] at ht
  rw [Fintype.sum_sigma] at ht
  exact ht


include h hi in
theorem paid_fans [Nonempty V] :
    X.LocalCare K P X.fanMembers (fanLaw C) (fanClaim X K A)
      (169/2 * X.fanMembers.card + reserveY X K L A) 12 X.fanMembers.card := by
  obtain ⟨long,H⟩ := X.choose_Y
  have HY : ∀ S ∈ X.fanMembers, C.AtY S (long S) := fun S hs => H S (mem_sdiff.mp hs).1
  have ht : ∀ S ∈ X.fanMembers, ∀ e ∈ tests X K A long S,
      ∃ U t, C.PriorityJoin S U (long S) e t := by
    intro S _ e he
    obtain ⟨_,a,r,J,_⟩ := mem_filter.mp he
    exact ⟨_,_,J⟩
  obtain ⟨B,Q,u,hl,hp,hc⟩ := X.pay_Y_local h hi P K long (tests X K A long) HY ht
  refine ⟨B,Q,u,hl,hp.trans (add_le_add le_rfl (tests_price X h hi K L A long HY)),?_,?_⟩
  · rintro b σ c T ⟨rfl,i,hq,S,hS,f,e,r,J,rfl,hY⟩ hn hd
    obtain ⟨hf,_,⟨U,g,t,W,he,hg⟩,_⟩ :=
      hc true σ c S hS _ f r (J.incidence h.feasible) hn hd
    obtain ⟨rfl,_⟩ := reverse_edges J.flip W ((insert_comm _ _ _).trans he) h
    subst f
    exact hg (mem_filter.mpr ⟨mem_univ _,⟨i,⟨_,hq⟩⟩,_,J,rfl⟩)
  intro b σ c S hs T e k I _ hn hd
  obtain ⟨he, rfl, ⟨U, f, r, J, rfl, _⟩, hq⟩ := hc b σ c S hs T e k I hn hd
  have hY : C.AtY S e := he.symm ▸ HY S hs
  refine ⟨rfl, U, f, r, J, rfl, hY, ?_, (hY.restrictions h hi J).1, ?_⟩
  · intro hu
    obtain ⟨hf, _⟩ := hc true σ c U hu _ f r (partner J h.feasible) hn hd
    have hz : C.AtY U f := hf.symm ▸ HY U hu
    exact hY.no_common h J hz.faces
  intro z hz
  subst U
  exact hq z f r J

end Draft14
end
end Tuza.ColorPlan.RegularIndex
