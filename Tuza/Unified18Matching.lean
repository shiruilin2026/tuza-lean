import Tuza.Unified18Schema

/-! # Identifying the maximal matching and the charges on the combined sheet -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut
namespace WeakBatch
variable {K : C.BlockKit} (B : WeakBatch K) (h : IsOptimal (triangles G) F)
    (E : C.PrimeBatch J) {ι : Type*} [Fintype ι] (N : ι → C.Nomination)

namespace Schema
variable {B h E N} {A : C.TicketSheet (B.Line J ι)} (S : B.Schema h E N A)

include S

theorem all_primes (j) (hj : j ∈ A.primes) : ∃ i, B.loc ι i = j := by
  have hh := (mem_filter.mp hj).2
  rcases j with (i|i)|i
  · exact ⟨i,rfl⟩
  · rw [S.other] at hh
    exact (S.standard i hh).elim
  rw [(S.light i).2] at hh
  contradiction

theorem matching : ∃ P : A.Pairing E.pairs, P.request = Subtype.val := by
  obtain ⟨P,hp,_⟩ := E.install h A (B.loc ι) B.loc_inj S.prime
    (fun j hj => S.all_primes j (mem_filter.mp hj).1)
  exact ⟨P,hp⟩

theorem remainder :
    A.unpairedRows = E.singlesLeft.image (B.loc ι) := by
  ext j
  constructor
  · intro hj
    obtain ⟨hp,hu⟩ := mem_filter.mp hj
    obtain ⟨i,rfl⟩ := S.all_primes j hp
    rw [S.prime,Ne,E.row_paired] at hu
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩
  intro hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  obtain ⟨_,hn⟩ := mem_filter.mp hi
  rw [TicketSheet.unpairedRows,mem_filter,TicketSheet.primes,mem_filter,S.prime,Ne,E.row_paired]
  exact ⟨⟨mem_univ _,E.row_prime h i⟩,hn⟩

theorem charges :
    (∑ j, (A.row (.inl j)).role.rate) = 28 * Fintype.card J + ∑ k, (N k).role.rate := by
  rw [Fintype.sum_sum_type]
  have hh (i : J) : (A.row (.inl (.inl i))).role = .prime := by
    change (A.row (B.loc ι i)).role = .prime
    rw [S.prime,E.row_prime]
  simp only [hh,TicketRole.rate,sum_const,card_univ,nsmul_eq_mul,mul_comm _ (28 : ℚ),S.other]

theorem extra {π : Order V} {σ : C.B → Fin 3} {k : ι} (hk : (N k).required b c) :
    ¬Disjoint (N k).contact (B.shared h A A.plain (blank C) π b σ c) := by
  have hh : ¬ A.alone h.feasible A.plain (.inl (.inr k)) := by
    intro ha
    have hu := ha.1
    rw [S.other] at hu
    exact S.standard k hu
  rw [← S.other k] at hk ⊢
  exact fun hd => A.requested h _ A.plain (blank C π) σ hk hh
    (hd.mono_right subset_union_left)

end Schema
end WeakBatch

end
end Tuza.ColorPlan

