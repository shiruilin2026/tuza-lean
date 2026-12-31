import Tuza.Joint18Outside

/-! # Covering one D′ request with zero, one, or two registered ends -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}

namespace TicketSheet
variable {A : C.TicketSheet J} (U : A.Reserve) (h : IsOptimal (triangles G) F)

/-- The order of the singles is immaterial. If there is precisely one
ticket, put its owner first. The other end pays from its own budget. -/
structure Claim (A : C.TicketSheet J) where
  r : V
  u : V
  w : V
  v : V
  z : V
  pair : C.RequestPair r u w v z
  rows : Finset J
  geometry : rows = ∅ ∨
    (∃ j, rows = {j} ∧ (A.row j).PairedAt r u w v) ∨
    ∃ j k, j ≠ k ∧ rows = {j,k} ∧ (A.row j).PairedAt r u w v ∧ (A.row k).PairedAt r w u z

namespace Claim
variable (D : A.Claim)

def request := tri D.r D.u D.w
def outside : ℕ := 2 - D.rows.card
def termCap : ℕ := if D.rows.card = 2 then 3 else 1

theorem accounting : D.rows.card + D.outside = 2 ∧ D.termCap ≤ 3 := by
  have hh : D.rows.card ≤ 2 := by
    rcases D.geometry with he|⟨_,he,_⟩|⟨_,_,_,he,_⟩ <;> rw [he]
    · simp
    · simp
    exact card_le_two
  unfold outside termCap
  split <;> omega

omit [Fintype J] in
theorem triggered (hv : IsFeasible (triangles G) F) {K : C.BlockKit} {σ : C.B → Fin 3}
    (hn : ¬K.secured b σ c D.request) : joint D.r D.u D.w c := by
  refine ⟨Bool.eq_false_iff.mpr fun he => hn ⟨s(D.r,D.u),by simp [request,tri],
      .inl ⟨C.single_edge_blue hv D.pair.first (by simp [tri]),he⟩⟩,
    Bool.eq_false_iff.mpr fun he => hn ⟨s(D.r,D.w),tip_edge _ _ _,
      .inl ⟨C.single_edge_blue hv D.pair.second (by simp [tri]),he⟩⟩⟩

structure Paid (D : A.Claim) (hv : IsFeasible (triangles G) F) (U : A.Reserve)
    (Y : C.JointBill) : Prop where
  terms : Y.terms ≤ D.termCap
  price : Y.price ≤ (∑ j ∈ D.rows, A.requestRate hv U j) + 29/2 * D.outside
  requested : ∀ b σ c, joint D.r D.u D.w c → ¬Disjoint D.request (Y.edges b σ c)
  base : ∀ j ∈ D.rows, ∀ b σ c, A.protectedUse hv U j b c (Y.edges b σ c)

theorem payment : ∃ Y, D.Paid h.feasible U Y := by
  rcases D.geometry with he|⟨j,he,hj⟩|⟨j,k,hn,he,hj,hk⟩
  · obtain ⟨Y,ht,hp,hq⟩ := outside_payment h D.pair
    refine ⟨Y,⟨by simp [ht,termCap,he],?_,hq,?_⟩⟩
    · norm_num [hp,outside,he]
    simp [he]
  · obtain ⟨Y,ht,hp,hq,hb⟩ := A.one_payment U h D.pair hj
    refine ⟨Y,⟨by simp [ht,termCap,he],?_,hq,?_⟩⟩
    · simpa [outside,he] using hp
    simpa [he] using hb
  obtain ⟨Y,hY⟩ := A.pair_payment U h D.pair hj hk
  refine ⟨Y,⟨by simpa [termCap,he,hn] using hY.terms,?_,hY.request,?_⟩⟩
  · simpa [outside,he,hn] using hY.price
  rw [he]
  intro l hl
  rcases mem_insert.mp hl with rfl|hl
  · exact hY.first
  obtain rfl := mem_singleton.mp hl
  exact hY.second

end Claim
end TicketSheet

end
end Tuza.ColorPlan

