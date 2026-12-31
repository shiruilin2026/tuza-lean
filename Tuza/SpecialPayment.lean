import Tuza.FullCut

/-! # Paying only for noncrossing special bases on heads

The geometric hypothesis is local to triangles that touch a selected
edge. Every such triangle has another compulsory edge or consists
entirely of edges available on heads.
-/
namespace Tuza.FullCut.Plan
open Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {s a k D : ℕ} (P : Plan G s a k D) {E : Edges V}

def available : Edges V :=
  P.compulsory ∪ P.ordinary ∪ univ.biUnion fun j => (P.blocks j).edges

def SafeOnHeads (E : Edges V) : Prop :=
  ∀ T ∈ triangles G, ¬ Disjoint T E →
    ¬ Disjoint T (P.compulsory \ E) ∨ T ⊆ P.available

def heads (E : Edges V) (r : Fin k → Fin 3) (x : V → Bool) : Edges V :=
  ((P.compulsory \ E) ∪ Cut.select G x E true ∪ Cut.select G x P.ordinary true) ∪
    (univ.biUnion fun j => (P.blocks j).buy G true (r j) x) ∪
    (univ.biUnion fun i => (P.singles i).buy G true x)

theorem heads_pay (hE : E ⊆ P.compulsory) (r : Fin k → Fin 3) :
    Paid (P.heads E r) (P.price true - E.card) := by
  have hc : Paid (fun _ => P.compulsory \ E) (2 * (P.compulsory \ E).card) :=
    paid_point fun _ => le_rfl
  refine ((((hc.union (paid_select G E true)).union (paid_select G P.ordinary true)).union
    (Paid.many univ _ _ (fun j _ => (P.blocks j).pays G true (r j)))).union
    (Paid.many univ _ _ (fun i _ => (P.singles i).pays G true))).mono ?_
  rw [price,card_sdiff_of_subset hE]
  have := card_le_card hE
  omega

theorem heads_cover (h : P.SafeOnHeads E) (r : Fin k → Fin 3) (x : V → Bool) :
    IsCover (triangles G) (P.heads E r x) := by
  intro T ht
  by_cases hd : Disjoint T E
  · obtain ⟨e,he,hm⟩ := P.covers true r x T ht
    refine ⟨e,he,?_⟩
    simp only [buy,heads,mem_union,mem_sdiff] at hm ⊢
    exact hm.imp_left (fun hh => hh.imp_left (fun hh' => hh'.imp_left
      (fun hc => .inl ⟨hc,disjoint_left.mp hd he⟩)))
  rcases h T ht hd with hc|ha
  · obtain ⟨e,he,hm⟩ := not_disjoint_iff.mp hc
    exact ⟨e,he,mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hm)))⟩
  obtain ⟨e,he,hx⟩ := Cut.noncrossing ht x
  have heG := triangle_subset_edges G ht he
  refine ⟨e,he,mem_union_left _ ?_⟩
  rcases mem_union.mp (ha he) with ho|hb
  · refine mem_union_left _ ?_
    rcases mem_union.mp ho with hc|hs
    · refine mem_union_left _ ?_
      by_cases hm : e ∈ E
      · exact mem_union_right _ (paid_mem heG hm hx)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hc,hm⟩)
    exact mem_union_right _ (paid_mem heG hs hx)
  obtain ⟨j,hj,hb⟩ := mem_biUnion.mp hb
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨j,hj,(P.blocks j).buy_mem _ (.inl rfl) heG hb hx⟩)

def specialMean (E : Edges V) : ℚ :=
  𝔼 r : Fin k → Fin 3, 𝔼 b : Bool, 𝔼 x : V → Bool,
    (((if b then P.heads E r x else P.buy false r x).card) : ℚ)

theorem special_lower (h : P.SafeOnHeads E) : (coveringNumber G : ℚ) ≤ P.specialMean E := by
  apply le_expect univ_nonempty
  intro r _
  apply le_expect univ_nonempty
  intro b _
  apply le_expect univ_nonempty
  intro x _
  cases b
  · exact Nat.cast_le.mpr (P.covers false r x).tau_le
  exact Nat.cast_le.mpr (P.heads_cover h r x).tau_le

/-- Savings are in quarter-edge units for the full fair-coin mean. -/
theorem special_upper (hE : E ⊆ P.compulsory) :
    P.specialMean E ≤ (5/2 : ℚ)*s + 3*((a : ℚ)+k) - (D : ℚ)/2 - (E.card : ℚ)/4 := by
  apply expect_le univ_nonempty
  intro r _
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]
  simp only [ite_true,Bool.false_eq_true,ite_false]
  have hh := P.heads_pay hE r
  have ht := P.pays false r
  have hn : E.card ≤ P.price true := by
    unfold price
    have := card_le_card hE
    omega
  unfold Paid at hh ht
  rw [Nat.cast_sub hn] at hh
  have hs := (Nat.cast_le (α := ℚ)).mpr P.price_sum
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hs
  linarith only [hh,ht,hs]

theorem special_cut (hE : E ⊆ P.compulsory) (h : P.SafeOnHeads E) :
    4 * coveringNumber G + 2*D + E.card ≤ 10*s + 12*(a+k) := by
  have hh : 4 * (coveringNumber G : ℚ) + 2*D + E.card ≤ 10 * (s : ℚ) + 12 * ((a : ℚ) + k) := by
    linarith only [P.special_lower h,P.special_upper hE]
  exact_mod_cast hh

end
end Tuza.FullCut.Plan
