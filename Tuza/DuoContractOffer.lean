import Tuza.DuoContractPart

/-! # Implementing an agreed fraction of a head request -/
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


namespace RegularIndex
open Tuza.Requests
open Credits (bit)
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable (M : Contract C) {p' q' : ℝ} {U W' : Bool → Edges V → Prop}

def DuoCommitment (i : Fin (singleCount F)) (T : Edges V) (p : ℚ) : Prop :=
  ∃ Y : JointDraw V → Gate (ContactIndex V),
    (𝔼 w, units (Y w)) ≤ 4*p ∧
    (∀ w s c, M i w s true c T → Y w true s) ∧
    (∀ w s c, ¬Y w true s → X.Sponsored D M w s true c T)

include h in
theorem duo_contract_offer (A : C.DuoDuty (X.entry i) T o) {p : ℚ}
    (H : X.DuoCommitment D M i T p) :
    X.ContractPart K P D L M i (halfRequest T) p := by
  obtain ⟨Y,hY,hc,hf⟩ := H
  obtain ⟨e,he,ht,_⟩ := A.basic
  obtain ⟨ht,f,hf',r,_,rfl⟩ := C.mem_basicTriangles.mp ht
  let Z (w : JointDraw V) : SplitPurchase V :=
    Tuza.Requests.buy (fun b s c => Y w b s ∧ act e f c) e
  have hit (w : JointDraw V) (s : Draw (ContactIndex V)) (c : V → Bool)
      (σ : C.B → Fin 3) (hu : ¬K.secured true σ c {e,f,r}) (hs : Disjoint {e,f,r} (Z w true s c)) :
      ¬ Y w true s := by
    intro hy
    have ha := BlockKit.unpaid_act hu (C.single_edge_blue h.feasible (X.entry_single i) he)
      (C.nonbase_blue hf')
    exact disjoint_left.mp hs (by simp : e ∈ ({e,f,r} : Edges V)) (mem_buy ⟨hy,ha⟩)
  refine ⟨X.noRequests,Z,?_,?_,?_⟩
  · have hz (w) : Tuza.Requests.bill (Z w) = units (Y w) * (1/4) := by
      unfold Z
      rw [bill_buy,gate_bill,Tuza.Requests.activation ht]
    simp only [X.no_orders P,zero_add,hz,←expect_mul]
    exact Rat.cast_le.mpr (by linarith only [hY])
  · rintro w b σ c s T ⟨rfl,rfl⟩ hm hn hs
    exact hit w s c σ hn hs (hc w s c hm)
  rintro w b σ c s T d k I hd hu hh ⟨rfl,rfl⟩
  exact .inl (hf w s c (hit w s c σ hu hh))

theorem duo_contract_single (H : K.DuoPlan (X.entry i) (halfRequest T) o.price)
    (A : X.ContractPart K P D L M i (halfRequest T) o.price)
    (hm : ∀ w s b c U, M i w s b c U → b = true ∧ U = T) :
    X.NetClaim K P D L M i 86 :=
  X.contract_net K P D L M (X.duo_contract K P D L M H A le_rfl hm)

theorem duo_contract_pair (H : K.DuoPlan (X.entry i) (bothRequests T R) (2 * o.price))
    (A : X.ContractPart K P D L M i (halfRequest T) p')
    (B : X.ContractPart K P D L M i (halfRequest R) q')
    (hp : p' + q' ≤ 2 * (o.price : ℝ))
    (hm : ∀ w s b c U, M i w s b c U → b = true ∧ (U = T ∨ U = R)) :
    X.NetClaim K P D L M i 86 := by
  apply X.contract_net K P D L M
  refine X.duo_contract K P D L M H (X.merge_parts K P D L M A B) (by simpa using hp) ?_
  intro w s b c U hU
  obtain ⟨hb,he⟩ := hm w s b c U hU
  exact he.imp (fun he => ⟨hb,he⟩) (fun he => ⟨hb,he⟩)

end RegularIndex
end
end Tuza.ColorPlan
