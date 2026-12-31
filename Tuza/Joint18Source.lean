import Tuza.Joint18Locate
import Tuza.SharedTicketsSites

/-! # Creating paired records from their actual basic and exterior triangles -/
namespace Tuza.ColorPlan
open FullCut Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


structure PairSource (C : ColorPlan G F) where
  r : V
  u : V
  w : V
  v : V
  z : V
  pair : C.RequestPair r u w v z
  first : Edges V
  second : Edges V
  left : C.LightEligible (tri r u v) first
  right : C.LightEligible (tri r w z) second
  meet₁ : ∃ e ∈ tri r u w, e ∈ first
  meet₂ : ∃ e ∈ tri r w u, e ∈ second
  short₁ : ∀ k, C.BasicKey s(r,u) k → k = s(w,u)
  short₂ : ∀ k, C.BasicKey s(r,w) k → k = s(u,w)

namespace PairSource
variable (h : IsOptimal (triangles G) F) (S : J → C.PairSource)

def single := Sum.elim (fun i => tri (S i).r (S i).u (S i).v)
    (fun i => tri (S i).r (S i).w (S i).z)
def baseContact := Sum.elim (fun i => (S i).first) (fun i => (S i).second)
def request (i : J) := tri (S i).r (S i).u (S i).w

omit [Fintype J] in
theorem single_mem (j : J ⊕ J) : {single S j} ∈ F := by
  cases j with
  | inl i => exact (S i).pair.first
  | inr i => exact (S i).pair.second

include h
theorem schedule (hs : Function.Injective (single S)) :
    ∃ (A : C.TicketSheet (J ⊕ J)) (P : A.Pairing J),
      P.request = request S ∧ (∀ j, (A.row j).contact = baseContact S j) ∧
      ∀ j, (A.row j).role = .prime ∧ (A.row j).paired = true := by
  choose L hL hT hD using fun i =>
    (S i).pair.nominate h (S i).left (S i).meet₁.choose_spec.1
      (S i).meet₁.choose_spec.2 (S i).short₂
  choose R hR hU hE using fun i =>
    (S i).pair.swap.nominate h (S i).right (S i).meet₂.choose_spec.1
      (S i).meet₂.choose_spec.2 (S i).short₁
  let N := Sum.elim L R
  have hm (j) : (N j).demand ∈ single S j := by
    cases j with
    | inl i => exact hD i
    | inr i => exact hE i
  have hi : Function.Injective (fun j => (N j).contact) := by
    intro j k he
    apply hs
    exact (N j).owner h.feasible (single_mem S j) (hm j) (single_mem S k) (hm k)
      (by change (N j).contact = (N k).contact at he; rw [he]; exact (N k).mem_demand)
  obtain ⟨A,ha⟩ := TicketSheet.make h.feasible N hi
  let P : A.Pairing J :=
    ⟨Sum.inl,Sum.inr,by intro i j; cases i <;> cases j <;> simp,
      by intro i _; cases i <;> simp,fun i => (S i).r,fun i => (S i).u,fun i => (S i).w,
      fun i => (S i).v,fun i => (S i).z,fun i => (S i).pair,
      by intro i; rw [ha]; exact hL i,by intro i; rw [ha]; exact hR i⟩
  refine ⟨A,P,rfl,?_,?_⟩
  · intro j
    rw [ha]
    cases j with
    | inl i => exact hT i
    | inr i => exact hU i
  intro j
  rw [ha]
  cases j with
  | inl i => exact ⟨(hL i).prime,(hL i).paired⟩
  | inr i => exact ⟨(hR i).prime,(hR i).paired⟩


/-- This direct corollary of the shared sheet theorem requires only the
actual graph data for the short pairs. In particular, different pairs
can use the very same released base in either direction. -/
theorem purchase (hs : Function.Injective (single S)) :
    ∃ (Y : C.MarkBuy) (t : C.MarkTally),
      C.MarkBound Y t 21 (C.release.card + 3 * Fintype.card J) ∧
      C.tallyWeight t ≤ 14 * C.release.card + 56 * Fintype.card J ∧
      (∀ (K : C.BlockKit) b σ c i, ¬K.secured b σ c (request S i) →
        ¬Disjoint (request S i) (Y b σ c)) ∧
      ∀ (K : C.BlockKit) b σ c j, ¬K.secured b σ c (baseContact S j) →
        ¬Disjoint (baseContact S j) (Y b σ c) := by
  obtain ⟨A,P,hp,hc,hr⟩ := schedule h S hs
  have hn (j) : (A.row j).role ≠ .both := by rw [(hr j).1]; decide
  have hd : A.Separate := fun j _ hj => (hn j hj).elim
  have hx : A.ready A.plain (fun _ _ _ => ∅) := by
    intro σ c
    apply A.clear_plain
    exact fun j hj => (hn j hj).elim
  have h₀ : C.MarkBound (fun _ _ _ => ∅) (fun _ _ _ => 0) 21 0 :=
    ⟨by simp, fun _ => Cut.IntegerBill.zero _ _⟩
  obtain ⟨Y,t,hb,hw,_,h₁,h₂⟩ := P.pay A.plain h hd hx h₀
  rw [hp] at h₁
  refine ⟨Y,t,by simpa using hb,?_,h₁,?_⟩
  · have he : A.unpairedRows = ∅ := by
      ext j
      simp [TicketSheet.unpairedRows,(hr j).2]
    simp only [he,sum_empty,Rat.cast_zero,add_zero,fun j => (hr j).1,TicketRole.rate,
      sum_const,card_univ,nsmul_eq_mul,Fintype.card_sum] at hw
    simp [tallyWeight] at hw
    unfold tallyWeight
    linarith only [hw]
  intro K b σ c j
  rw [← hc j]
  exact h₂ K b σ c j (mem_filter.mpr ⟨mem_univ _,(hr j).1⟩)

end PairSource

end
end Tuza.ColorPlan

