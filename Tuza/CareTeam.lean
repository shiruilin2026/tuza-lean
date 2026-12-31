import Tuza.BasicClaim
import Tuza.BulkRegister

/-! # Teams which additionally meet specified contact claims -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


open Tuza.Requests
variable (P : X.Plans)

variable (K : C.BlockKit) {D U : Finset (Edges V)} {p : ℝ}


abbrev Claim (V : Type*) := Bool → (V → Bool) → Edges V → Prop

def Honors (K : C.BlockKit) (A : C.MarkBuy) (Z : Claim V) :=
  ∀ b σ c T, Z b c T → ¬K.secured b σ c T → ¬Disjoint T (A b σ c)

def claimList (U : Finset (Fin (singleCount F))) (R : ∀ i, C.TicketSite (X.entry i)) : Claim V :=
  fun b c T => C.BasicClaim b T ∨ ∃ i ∈ U, (R i).Due T b c

def CareTeam (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : GroupLaw V) (Z : Claim V) (p : ℝ) : Prop :=
  ∃ (A : C.MarkBuy) (Q : X.Orders), (markBill (C := C) A : ℝ) + X.totalOrders P Q ≤ p ∧
    Honors K A Z ∧
    ∀ b σ c, ∀ S ∈ D, ∀ T e k, C.Incidence S T e k → ¬C.Dispensable S T → ¬K.secured b σ c T →
      Disjoint T (A b σ c) → b = true ∧
      ∃ U g t, C.PriorityJoin S U e g t ∧ T = {e,g,t} ∧ L S e g t ∧ U ∉ D ∧
        ¬C.Dispensable U T ∧
        ∀ z, U = X.single z → ∀ w, e ∈ (Q w z g).active true


def CarePages (P : X.Plans) (K : C.BlockKit) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) (Z : Claim V) (p : ℝ) : Prop :=
  ∃ q : JointDraw V → ℝ, (𝔼 w, q w) ≤ p ∧ ∀ w, X.CareTeam K P D (L w) Z (q w)

variable {E' : Finset (Edges V)} {L M : GroupLaw V} {q : ℝ}

include h

theorem join_care {Z : Claim V} (H : X.Team K P D L p) (B : X.CareTeam K P E' M Z q)
    (cross : ∀ S U e f r, C.PriorityJoin S U e f r → L S e f r → M U f e r → False) :
    X.CareTeam K P (D ∪ E') (fun S e f r => L S e f r ∨ M S e f r) Z (p + q) := by
  obtain ⟨A,Q,hA,hD⟩ := H
  obtain ⟨B,R,hB,hC,hE⟩ := B
  let W := fun j : Bool => if j then Q else R
  refine ⟨fun b σ c => A b σ c ∪ B b σ c,X.combineOrders W,?_,fun b σ c T hZ hu ha =>
    hC b σ c T hZ hu (ha.mono_right subset_union_right),?_⟩
  · have hp := (Rat.cast_le (K := ℝ)).mpr (MarkBuy.union_bound A B)
    rw [Rat.cast_add] at hp
    unfold W
    linarith only [hA,hB,hp,X.paired_price P Q R]
  intro b σ c S hs T e k I hdisp hn hd
  have ha := hd.mono_right subset_union_left
  have hb := hd.mono_right subset_union_right
  rcases mem_union.mp hs with hs|hs
  · obtain ⟨rfl,U,f,r,J,rfl,hL,hu,hn',hq⟩ := hD b σ c S hs T e k I hdisp hn ha
    refine ⟨rfl,U,f,r,J,rfl,.inl hL,?_,hn',
      fun z hz w => X.combineOrders_sub W true w z f true (hq z hz w)⟩
    intro hU
    obtain ⟨_,V',g,t,J',he,hM,_⟩ := hE true σ c U ((mem_union.mp hU).resolve_left hu) _
      f r (partner J h.feasible) hn' hn hb
    obtain ⟨rfl,rfl⟩ := reverse_edges J J' he h
    exact cross _ _ _ _ _ J hL hM
  obtain ⟨rfl,U,f,r,J,rfl,hM,hu,hn',hq⟩ := hE b σ c S hs T e k I hdisp hn hb
  refine ⟨rfl,U,f,r,J,rfl,.inr hM,?_,hn',
    fun z hz w => X.combineOrders_sub W false w z f true (hq z hz w)⟩
  intro hU
  obtain ⟨_,V',g,t,J',he,hL,_⟩ := hD true σ c U ((mem_union.mp hU).resolve_right hu) _
    f r (partner J h.feasible) hn' hn ha
  obtain ⟨rfl,rfl⟩ := reverse_edges J J' he h
  exact cross _ _ _ _ _ J.flip hL hM

end
end Tuza.ColorPlan.RegularIndex

