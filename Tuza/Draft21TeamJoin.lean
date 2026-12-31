import Tuza.Draft21TeamFan

namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)

namespace Draft14
open Tuza.Requests
open Tuza.Credits (Permission bit)
variable (D : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {T R W Z : Edges V} {e f r k : Sym2 V}

variable (L : C.KLabels X.shortMembers)


variable (A : X.DraftFamily K (late X))

include h in
theorem join_both {D E : Finset (Edges V)} {L M : GroupLaw V} {Z Z' : Claim V}
    {p q n m : ℝ} {d a : ℕ} (H : X.LocalCare K P D L Z' p d n)
    (B : X.LocalCare K P E M Z q a m)
    (cross : ∀ S U e f r, C.PriorityJoin S U e f r → L S e f r → M U f e r → False) :
    X.LocalCare K P (D ∪ E) (fun S e f r => L S e f r ∨ M S e f r) (fun b c T => Z b c T ∨ Z' b c T)
      (p + q) (max d a) (n + m) := by
  obtain ⟨A, Q, α, ha, hA, hC', hD⟩ := H
  obtain ⟨B, R, β, hb, hB, hC, hE⟩ := B
  let W := fun j : Bool => if j then Q else R
  refine ⟨_, X.combineOrders W, _, ha.union hb, ?_,
    ?_, ?_⟩
  · rw [C.tally_add]
    unfold W
    linarith only [hA, hB, X.paired_price P Q R]
  · rintro b σ c T (hz|hz) hu hd
    · exact hC b σ c T hz hu (hd.mono_right subset_union_right)
    exact hC' b σ c T hz hu (hd.mono_right subset_union_left)
  intro b σ c S hs T e k I hdisp hn hd
  have ha := hd.mono_right subset_union_left
  have hb := hd.mono_right subset_union_right
  rcases mem_union.mp hs with hs|hs
  · obtain ⟨rfl, U, f, r, J, rfl, hL, hu, hn', hq⟩ := hD b σ c S hs T e k I hdisp hn ha
    refine ⟨rfl, U, f, r, J, rfl, .inl hL, ?_, hn',
      fun z hz w => X.combineOrders_sub W true w z f true (hq z hz w)⟩
    intro hU
    obtain ⟨_, V', g, t, J', he, hM, _⟩ := hE true σ c U ((mem_union.mp hU).resolve_left hu) _
      f r (partner J h.feasible) hn' hn hb
    obtain ⟨rfl, rfl⟩ := reverse_edges J J' he h
    exact cross _ _ _ _ _ J hL hM
  obtain ⟨rfl, U, f, r, J, rfl, hM, hu, hn', hq⟩ := hE b σ c S hs T e k I hdisp hn hb
  refine ⟨rfl, U, f, r, J, rfl, .inr hM, ?_, hn',
    fun z hz w => X.combineOrders_sub W false w z f true (hq z hz w)⟩
  intro hU
  obtain ⟨_, V', g, t, J', he, hL, _⟩ := hD true σ c U ((mem_union.mp hU).resolve_right hu) _
    f r (partner J h.feasible) hn' hn ha
  obtain ⟨rfl, rfl⟩ := reverse_edges J J' he h
  exact cross _ _ _ _ _ J.flip hL hM

def allClaims : Claim V :=
  fun b c T => X.claimList (late X) A.tickets b c T ∨ fanClaim X K A b c T

include h hi in
theorem paid_team [Nonempty V] :
    X.LocalCarePages P K X.mainGroup (X.allRule L) (allClaims X K A)
      (86 * (team X).card + 14 * C.release.card + fees X A.tickets + reserveY X K L A)
      19 (3 * packingNumber G) := by
  have ho : ∀ i ∈ late X, X.entry i ∉ C.scarceSites := by
    intro i hm hs
    exact (mem_filter.mp (late_out X hm)).2 (mem_union_right _ (mem_union_left _ hs))
  obtain ⟨q,hq,hA⟩ := X.care_pair_local h hi P K L (late X) A.tickets A.flat ho X.short_external
  have hy := paid_fans X h hi K P L A
  refine ⟨fun w => 169/2 * X.fanMembers.card + reserveY X K L A + q w,?_,?_⟩
  · rw [expect_add_distrib,Fintype.expect_const,team_size,X.main_card,Nat.cast_add,Nat.cast_add,fees]
    linarith only [hq,Nat.cast_nonneg (α := ℝ) X.fanMembers.card]
  have hmain : X.mainGroup.card ≤ packingNumber G := by
    rw [← team_size]
    have hu := card_le_univ (team X)
    rw [Fintype.card_fin] at hu
    exact hu.trans ((show singleCount F ≤ F.card from Nat.sub_le _ _).trans
      (h.feasible.card_le_nu (triangles_triple G)))
  rw [X.main_card] at hmain
  intro w
  have H := join_both X h K P hy (hA w) (by
    rintro S T e f r J B (⟨_, hp, _⟩|⟨_, hk, _⟩)
    · exact main_cross J B (.inl hp) h hi
    exact main_cross J B (.inr hk) h hi)
  obtain ⟨B,Q,u,hu,hc,ha,hb⟩ := H
  refine ⟨B,Q,u,hu.relax le_rfl ?_,hc,ha,hb⟩
  exact_mod_cast (show X.fanMembers.card + (packingNumber G + 2 * X.shortMembers.card) ≤
    3 * packingNumber G by omega)

end Draft14
end
end Tuza.ColorPlan.RegularIndex
