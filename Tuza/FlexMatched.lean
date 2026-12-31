import Tuza.FlexPrices

/-! # Matched multiple sites can use the full credit for conditional receipts -/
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


namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}

open MultipleLengths
variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅)

include he A h hinj hg


omit hinj in
private theorem flex_mark {a : ℝ}
    (H : ∀ K P L, X.MarkPageBill K P X.paidSitesAll L i a) :
    X.HeadPrices i a a 78 := by
  intro K P Z N
  have hh := X.claim_mark K P _ _ (H K P (X.reserveSelected Z N))
  exact ⟨X.direct_net K P _ _ _ hh (fun _ _ _ _ _ => id),X.paid_mark K P _ _ true hh le_rfl,
    X.assist_shared K P _ _ (X.shared_partial K P _ _
      (X.multiple_bases h K P _ _ he A hg) le_rfl)⟩

theorem flex_matched (hx : (C.exteriorBases s(v,x)).card = 0)
    (H : X.HeadPrices i (385/4) (385/4) 78) :
    X.HeadPrices i (751/8) (751/8) 78 ∨ X.HeadPrices i (183/2) (183/2) 78 ∨
    X.HeadPrices i 97 97 67 ∨ X.HeadPrices i (399/4) 90 67 ∨
    X.FlexPrices i (189/2) (385/4) (385/4) 78 := by
  by_cases hy : (C.exteriorBases s(u,x)).card ≤ 1
  · exact .inl (X.flex_mark h he A hg (fun K P L =>
      X.reserve_small h hinj K P _ _ he A hg hx hy))
  right
  by_cases hb : 3 ≤ (C.baseTriangles s(u,x)).card
  · exact .inl (X.flex_mark h he A hg (fun K P L =>
      X.reserve_few h hinj K P _ _ he A hg hx (by omega) (A.few hb).2))
  right
  rcases A.short_kind h with hsg|⟨p,r,B,hp⟩
  case inr =>
    right; right
    intro K P Z N
    refine ⟨.inr ?_,(X.prime_of_heads H K P Z N).2⟩
    have := (A.counts h hinj).2
    exact X.reserve_spoke_fine h hinj K P _ _ he A hg B hp (by omega)
  have hb' : (C.baseTriangles s(u,x)).card = 2 := by have := A.bases; omega
  have hy' : (C.exteriorBases s(u,x)).card = 2 := by have := (A.counts h hinj).2; omega
  obtain ⟨W,hW⟩ := card_eq_one.mp A.short
  have hw : W ∈ C.basicTriangles s(u,x) := by rw [hW]; simp
  by_cases hp : X.promised i W
  · right; left
    intro K P Z N
    have H := X.reserve_net_sub K P _ _ Z N (X.reserve_selected Z N)
      (X.direct_net K P _ _ (fun _ _ _ _ _ _ => False) (X.multiple_ordinary h hinj K P Z he A hg)
        (fun _ _ _ _ _ => id))
    have J := X.fine_short_paid h hinj K P X.paidSitesAll (X.reserveSelected Z N) he A hg
      (q := 90) true hb' hx hsg hw (.inl rfl) (by rw [ite_eq_left hp,hy']; norm_num)
    exact ⟨H,by simpa using J,X.reserve_assisted h hinj K P _ _ he A hg hsg⟩
  left
  intro K P Z N
  have J := X.fine_short_paid h hinj K P X.paidSitesAll (X.reserveSelected Z N) he A hg
    (q := 97) false hb' hx hsg hw (.inr hp) (by rw [ite_eq_right hp,hy']; norm_num)
  have H := X.paid_free K P _ _ J (fun _ _ _ _ _ _ => False) (fun _ _ _ _ _ => id)
  exact ⟨by simpa using H,by simpa using X.paid_net K P _ _ true H,
    X.reserve_assisted h hinj K P _ _ he A hg hsg⟩

end RegularIndex
end
end Tuza.ColorPlan
