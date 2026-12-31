import Tuza.SupplyCollect

/-! # Paying each promised triangle at a designated single -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}




variable (E : Edges V) (R : SiteSet F)

def giveContract (j : Fin (singleCount F)) : Contract C :=
  fun i _ _ b _ T => (i = j ∧ X.publicDue E R b T) ∨ (i ∈ R ∧ b = false ∧ X.Gives i T)

def publicCharge (j i : Fin (singleCount F)) :=
  if i = j then X.publicCost E R else 0

theorem public_empty (hij : i ≠ j) (hr : i ∉ R) :
    ∀ w s b c T, ¬X.giveContract E R j i w s b c T := by
  rintro w s b c T (h|h)
  · exact hij h.1
  exact hr h.1

include h hi

theorem public_assist (he : E ⊆ C.blue) (hr : R ⊆ X.doubleGivers)
    (hj : j ∈ X.outsiders X.paidSitesAll) (hn : i ∉ R)
    {z : ℝ} (H : X.Assisted K P X.paidSitesAll L E i z) :
    X.NetClaim K P X.paidSitesAll L (X.giveContract E R j) i (z + X.publicCharge E R j i) := by
  obtain ⟨Y,hp,hY⟩ := X.public_supply h hi K E R he hr
  let Z : C.MarkBuy := if i = j then Y else fun _ _ _ => ∅
  have hz : (markBill (C := C) Z : ℝ) ≤ X.publicCharge E R j i := by
    by_cases h : i = j
    · simpa only [Z,publicCharge,h,↓reduceIte] using hp
    simp [Z,h,publicCharge,markBill]
  obtain ⟨R',Q,A,hq,hA,hR⟩ := H
  let B (w : JointDraw V) (s : Draw (ContactIndex V)) : C.MarkBuy :=
    fun b σ c => A w s b σ c ∪ Z b σ c
  refine ⟨R',Q,B,?_,?_,hR⟩
  · have hs (w) : X.ClaimCost P Q B w ≤ X.ClaimCost P Q A w + X.publicCharge E R j i := by
      have hu := expect_le_expect (s := univ) fun s _ =>
        MarkBuy.union_bound (C := C) (A w s) (Z)
      rw [expect_add_distrib,Fintype.expect_const] at hu
      have hv := (Rat.cast_le (K := ℝ)).mpr hu
      rw [Rat.cast_add] at hv
      unfold ClaimCost B
      linarith only [hv,hz]
    have ht := expect_le_expect (s := univ) fun w _ => hs w
    conv_rhs at ht => rw [expect_add_distrib,Fintype.expect_const]
    linarith only [ht,hq]
  intro w
  constructor
  · intro b σ c s T hm hx hh
    obtain ⟨hij,ht⟩ := hm.resolve_right (fun h => ‹i ∉ R› h.1)
    have h₀ := hh.mono_right subset_union_right
    rw [show Z = Y by simp [Z,hij]] at h₀
    exact hY _ _ _ _ ht hx h₀
  intro b σ c s T e k I hd hs hh
  refine (hA w b σ c s T e k I hd hs (hh.mono_right subset_union_left)).imp_left ?_
  rintro (ht|⟨rfl,a,ha,hg⟩)
  · exact ⟨j,hj,.inl ⟨rfl,.inl ht⟩⟩
  by_cases hx : a ∈ R
  · exact ⟨a,X.double_out h hi (hr hx),.inr ⟨hx,rfl,hg⟩⟩
  exact ⟨j,hj,.inl ⟨rfl,.inr ⟨rfl,a,mem_sdiff.mpr ⟨ha,hx⟩,hg⟩⟩⟩

theorem public_double (he : releasedEdges C ⊆ E) (hr : R ⊆ X.doubleGivers)
    (hj : j ∈ X.outsiders X.paidSitesAll) (hn : i ∈ R) (hij : i ≠ j) :
    X.NetClaim K P X.paidSitesAll L (X.giveContract E R j) i 69 := by
  obtain ⟨Y,hq,hY,hS⟩ := X.give_double h hi K (hr hn)
  let W := TicketSite.nil C (X.entry_single i)
  refine ⟨W,fun _ => X.noRequests,fun _ _ => Y,?_,?_,fun a => False.elim (notMem_empty _ a.property)⟩
  · refine (add_le_add le_rfl ((Rat.cast_le (K := ℝ)).mpr W.net_le)).trans ?_
    simp only [W,ClaimCost,Fintype.expect_const,X.no_orders,TicketSite.nil_fee,Rat.cast_zero,add_zero,zero_add]
    exact_mod_cast hq
  intro w
  constructor
  · intro b σ c s T hm hs
    obtain ⟨_,rfl,hg⟩ := hm.resolve_left (fun h => hij h.1)
    exact hY σ c T hg hs
  intro b σ c s T e k I hd hs hh
  obtain ⟨a,ha,ht⟩ := hS b σ c T e k I hd hs hh
  exact .inl ⟨j,hj,.inl ⟨rfl,.inl ⟨a,he ha,ht⟩⟩⟩

end
end Tuza.ColorPlan.RegularIndex
