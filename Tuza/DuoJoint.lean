import Tuza.DuoUnconditional

/-! # Direct head purchase of the common old red -/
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


namespace ShortDuo
include h

theorem direct_pair (A : C.ShortDuo S e f g r r)
    (B : C.DuoDuty S T o) (E : C.DuoDuty S R o) (hn : T ≠ R) :
    C.PayTogether T R r := by
  obtain ⟨p,H⟩ := A.first.basic.primary
  obtain ⟨q,J⟩ := A.second.basic.primary
  have hh {U} (L : C.DuoDuty S U o) : U = {e,p,r} ∨ U = {f,q,r} := by
    obtain ⟨a,ha,ht,_⟩ := L.basic
    rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact .inl (H.singleton A.count_first ht)
    · exact .inr (J.singleton A.swap.count_first ht)
    exact False.elim (notMem_empty _ (A.gap ▸ ht))
  have hp := H.payment h J A.single A.left A.right A.ef
  rcases hh B with rfl|rfl <;> rcases hh E with rfl|rfl
  · exact False.elim (hn rfl)
  · exact ⟨_,_,hp⟩
  · exact ⟨_,_,hp.flip⟩
  exact False.elim (hn rfl)

end ShortDuo

namespace RegularIndex
open Tuza.Requests
open Credits (bit)
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

theorem duo_joint_direct (A : C.PayTogether T R r) :
    X.PartialBill K P D L i (bothRequests T R) 27 := by
  obtain ⟨E,F',H⟩ := A
  let Y : Gate (ContactIndex V) := fun b _ => b = false
  refine ⟨X.noRequests,fun _ => cancelPair Y Y E F' r,?_,?_⟩
  · have hy : units Y = 44 := by
      rw [units,branches (fun b => 𝔼 s, bit (Y b s))]
      norm_num [Y]
    have hyy : (fun b s => Y b s ∧ Y b s) = Y := by funext b s; simp
    have hp := H.rates.price Y Y r
    rw [hyy,hy] at hp
    have hh := (Rat.cast_le (K := ℝ)).mpr hp
    rw [X.no_orders P,Fintype.expect_const]
    push_cast at hh
    linarith only [hh]
  intro w b σ c s U a k I _ hn hs hh
  have hc := H.protects Y Y K b σ c s
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact False.elim ((show true ≠ false by decide) (hc.1 hn hs))
  exact False.elim ((show true ≠ false by decide) (hc.2 hn hs))

include h in
theorem duo_common_direct (A : C.ShortDuo (X.entry i) e f g r r)
    (B : C.DuoDuty (X.entry i) T o) (E : C.DuoDuty (X.entry i) R o) :
    X.PartialBill K P D L i (bothRequests T R) 27 := by
  by_cases hn : T = R
  · subst R
    have hh : bothRequests T T = halfRequest T := by funext b U; simp [bothRequests]
    rw [hh]
    obtain ⟨a,ha,ht,_⟩ := B.basic
    obtain ⟨Q,Z,hz,hZ⟩ := X.duo_any_full h K P D L ht ha
    exact ⟨Q,Z,hz.trans (by norm_num),hZ⟩
  exact X.duo_joint_direct K P D L (A.direct_pair h B E hn)

end RegularIndex
end
end Tuza.ColorPlan
