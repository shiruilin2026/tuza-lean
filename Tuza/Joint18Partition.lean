import Tuza.Joint18Mixed

/-! # A disjoint assembly indexed exactly by the duplicated short requests -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


namespace TicketSheet.Pairing
variable {A : C.TicketSheet J} {ι : Type*} [Fintype ι] (P : A.Pairing ι)

omit [Fintype ι] in
theorem split_ends (i j : ι) : P.left i ≠ P.right j := by
  intro hh
  have he : Sum.inl i = Sum.inr j := P.distinct (a₁ := .inl i) (a₂ := .inr j) hh
  contradiction

def claimAt (i : ι) : A.Claim :=
  ⟨P.r i,P.u i,P.w i,P.v i,P.z i,P.pair i,{P.left i,P.right i},.inr (.inr
    ⟨_,_,P.split_ends i i,rfl,P.first i,P.second i⟩)⟩

omit [Fintype ι] in
theorem member {i : ι} {j : J} :
    j ∈ (P.claimAt i).rows ↔ j = P.left i ∨ j = P.right i := by
  simp [claimAt]

def assembly : A.Assembly ι where
  claim := P.claimAt
  disjoint := by
    intro i _ k _ hn
    apply disjoint_left.mpr
    intro j hj hk
    rcases P.member.mp hj with rfl|rfl
    · rcases P.member.mp hk with he|he
      · exact hn (Sum.inl.inj (P.distinct (a₁ := .inl i) (a₂ := .inl k) he))
      exact P.split_ends i k he
    rcases P.member.mp hk with he|he
    · exact P.split_ends k i he.symm
    exact hn (Sum.inr.inj (P.distinct (a₁ := .inr i) (a₂ := .inr k) he))
  full := by
    rw [← P.image_eq]
    ext j
    constructor
    · intro hj
      obtain ⟨i,_,hm⟩ := mem_biUnion.mp hj
      rcases P.member.mp hm with rfl|rfl
      · exact mem_image.mpr ⟨.inl i,mem_univ _,rfl⟩
      exact mem_image.mpr ⟨.inr i,mem_univ _,rfl⟩
    intro hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    cases i with
    | inl i => exact mem_biUnion.mpr ⟨i,mem_univ _,P.member.mpr (.inl rfl)⟩
    | inr i => exact mem_biUnion.mpr ⟨i,mem_univ _,P.member.mpr (.inr rfl)⟩

theorem no_outside : P.assembly.outside = 0 := by
  have hh := P.assembly.accounting.1
  rw [P.pair_count] at hh
  omega

end TicketSheet.Pairing

open FullCut
namespace PrimeBatch
variable (B : C.PrimeBatch J) (h : IsOptimal (triangles G) F) {i j k : J}

variable {M : Type*} [Fintype M] (A : C.TicketSheet M)
    (hn : ∀ j, (A.row j).role ≠ .prime)
    (hd : ∀ i j, B.contact i ≠ (A.row j).contact)
    {X : C.MarkBuy}

include h hn hd in
theorem assembled :
    ∃ S : (B.merge h A hd).Assembly B.pairs, S.outside = 0 ∧
      (∀ T, (S.claim T).request = T.val) ∧ S.terms ≤ 3 * B.pairs.card := by
  obtain ⟨P,hp⟩ := B.merge_pairing h A hn hd
  exact ⟨P.assembly,P.no_outside,fun T => congrFun hp T,
    by simpa only [Fintype.card_coe] using P.assembly.accounting.2⟩

end PrimeBatch

end
end Tuza.ColorPlan

