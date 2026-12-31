import Tuza.PartialBill

/-! # One basic contact on heads, with an arbitrarily correlated page rule -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)

open Credits (bit)
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)


def headRate (i : Fin (singleCount F)) (T : Edges V) : ℚ :=
  (72 - (𝔼 w, units (onHeads (X.jointGate D L i T w)))) / 4 + X.designationFee i T false

theorem head_regular (hh : X.ToRegular i T) : X.headRate D L i T = 4 := by
  have he : X.jointGate D L i T = fun _ => X.permit i T := by
    funext w
    simp [jointGate,hh]
  rw [headRate,he,Fintype.expect_const,units,
    branches (fun b => 𝔼 s, Credits.bit (onHeads (X.permit i T) b s))]
  norm_num [onHeads,permit,issued,issuedType,hh,allow,designationFee]

theorem head_far (hh : ¬X.Near D i T) : X.headRate D L i T ≤ 9 := by
  have he : X.jointGate D L i T = fun _ => X.permit i T := by
    funext w
    simp [jointGate,hh]
  rw [headRate,he,Fintype.expect_const]
  have hn : 0 ≤ X.designationFee i T false := by
    unfold designationFee; split <;> norm_num
  linarith only [hn, X.permit_head i T]

theorem head_near (hh : ¬ X.ToRegular i T) (hn : X.Near D i T) :
    X.headRate D L i T = 18 * (1 - (𝔼 w, bit (¬X.Delegates D (L w) i T))) := by
  have he : X.jointGate D L i T =
      selectHead (ContactIndex V) (fun w => ¬ X.Delegates D (L w) i T) := by
    funext w
    simp only [jointGate,hh,hn,↓reduceIte]
  rw [headRate,he,designationFee,ite_eq_right hh,selection_units]
  ring

theorem head_half (hH : X.OpenHalf D L i T) : X.headRate D L i T ≤ 9 := by
  by_cases hh : X.ToRegular i T
  · rw [X.head_regular D L hh]
    norm_num
  by_cases hn : X.Near D i T
  · rw [X.head_near D L hh hn]
    unfold OpenHalf at hH
    linarith
  exact X.head_far D L hn

include h hi

theorem head_estimate {p : ℝ} (ht : T ∈ C.basicTriangles e) (he : e ∈ X.entry i)
    (hp : SinglePartner F (X.entry i) T) (hE : X.Cleared ∅ i T)
    (hH : (X.headRate D L i T : ℝ) ≤ p) : X.HeadBill K P D L i T p := by
  obtain ⟨ht,f,hf,r,_,rfl⟩ := C.mem_basicTriangles.mp ht
  let T : Edges V := {e,f,r}
  let B := X.jointGate D L i T
  obtain ⟨Q,hQ,hF⟩ := X.designation_order h hi P i T false
  let A (w : JointDraw V) : SplitPurchase V :=
    Tuza.Requests.buy (fun b s c => denied (includeTails (B w)) b s ∧ act e f c) e
  refine ⟨Q,A,?_,?_⟩
  · have hrate (w) : Tuza.Requests.bill (A w) = (72 - units (onHeads (B w))) / 4 := by
      unfold A
      rw [bill_buy,gate_bill,units_denied,units_include,Tuza.Requests.activation ht]
      ring
    have hh : X.designationFee i T false + (𝔼 w, Tuza.Requests.bill (A w)) =
        X.headRate D L i T := by
      simp only [hrate,div_eq_mul_inv,← expect_mul,expect_sub_distrib,Fintype.expect_const]
      exact add_comm _ _
    refine (add_le_add_left hQ _).trans ?_
    rw [← Rat.cast_add, hh]
    exact hH
  rintro w b σ c s U g k I hd hu ha ⟨rfl,rfl⟩
  have hg : X.jointGate D L i {e,f,r} w true s := by
    by_contra hn
    have hu' := BlockKit.unpaid_act hu (C.single_edge_blue h.feasible (X.entry_single i) he)
        (C.nonbase_blue hf)
    exact disjoint_left.mp ha (by simp : e ∈ ({e,f,r} : Edges V))
      (mem_buy ⟨fun ht => hn (ht.resolve_left (by decide)),hu'⟩)
  refine ⟨hF true (.inr rfl),fun ht => ⟨(X.adjacent_iff h I hp ht).mpr
    (fun hh => by simpa [Near] using hE I hd hh),?_⟩⟩
  by_cases hm : X.Near D i {e,f,r}
  · rw [ite_eq_left hm]
    exact .inr (by simpa [jointGate,ht,hm,selectHead] using hg)
  rw [ite_eq_right hm]
  simpa [jointGate,ht,hm,permit,issuedType,grants,splitRule] using hg

theorem head_bill (ht : T ∈ C.basicTriangles e) (he : e ∈ X.entry i)
    (hp : SinglePartner F (X.entry i) T) (hE : X.Cleared ∅ i T)
    (hH : X.OpenHalf D L i T) : X.HeadBill K P D L i T 9 :=
  X.head_estimate h hi K P D L ht he hp hE (by exact_mod_cast X.head_half D L hH)

end
end Tuza.ColorPlan.RegularIndex
