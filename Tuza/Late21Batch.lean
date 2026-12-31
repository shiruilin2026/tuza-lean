import Tuza.Late21Destinations

/-! # Paying Z, D′ and late clients out of one §20 ledger -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex
variable (X : C.RegularIndex) (P : X.Plans) (K : C.BlockKit)
    {Z D : Finset (Edges V)} (A : ∀ i : Z, C.Z19Site i.val) (B : ∀ i : D, C.D19Site i.val)

variable {E U : Finset (Edges V)} {q n : ℝ} {J : Type*} [Fintype J]
    (R : J → C.Short19Request) (W : LatePair.RequestAccount C E U q n)
    (ho : Disjoint E C.scarceSites) (hs : ∀ T ∈ U, ∃ j, (R j).contact = T)

include h hi A B W ho hs in
theorem settle_clients21 [Nonempty V] (L : C.KLabels X.shortMembers) :
    X.LocalPageTeam P K (X.mainGroup ∪ (E ∪ (Z ∪ D))) (X.selectedRule L)
      (169/2 * X.fanMembers.card +
        (86 * C.scarceSites.card + 14 * C.release.card + 86 * X.shortMembers.card) +
        (q + 12 * Fintype.card J + 82 * Z.card + 151/2 * D.card))
      19 (X.fanMembers.card + (packingNumber G + n + 2 * X.shortMembers.card) +
        (Z.card + (D.card : ℝ))) := by
  let R' : (Z × Bool) ⊕ D → C.Short19Request :=
    Sum.elim (fun j => (A j.1).requests h j.2) (fun i => (B i).request)
  let u (i : Z) : C.MarkTally := fun b σ c => ((A i).long b σ c).card
  have hu : C.MarkBound (MarkBuy.pack (fun i => (A i).long)) (fun b σ c => ∑ i, u i b σ c)
      19 Z.card := by
    simpa [u] using MarkBound.pack (fun i => (A i).local_long)
  have hb : C.tallyWeight (fun b σ c => ∑ i, u i b σ c) ≤ 58 * Z.card := by
    rw [C.tally_sum u]
    simp [u,fun i => (A i).long_price h,mul_comm]
  choose Y hl hp ht using (fun i => (B i).payment h K)
  let v (i : D) : C.MarkTally := fun b σ c => (Y i b σ c).card
  have hv : C.MarkBound (MarkBuy.pack Y) (fun b σ c => ∑ i, v i b σ c) 19 D.card := by
    simpa [v] using MarkBound.pack hl
  have hc : C.tallyWeight (fun b σ c => ∑ i, v i b σ c) ≤ 127/2 * D.card := by
    rw [C.tally_sum v]
    simpa [v,mul_comm] using sum_le_sum (s := univ) (fun i _ => hp i)
  have hh := (C.tally_add (fun b σ c => ∑ i, u i b σ c)
    (fun b σ c => ∑ i, v i b σ c)).le.trans (add_le_add hb hc)
  let M := Sum.elim R R'
  have hM : ∀ T ∈ U, ∃ j, (M j).contact = T := by
    intro T hT
    obtain ⟨j,hj⟩ := hs T hT
    exact ⟨.inl j,hj⟩
  have aux : ∀ b σ c, ∀ S ∈ Z ∪ D, ∀ T e k, C.Incidence S T e k → ¬ C.Dispensable S T →
      ¬ K.secured b σ c T →
      Disjoint T (MarkBuy.pack (C := C) (fun i => (A i).long) b σ c ∪
        MarkBuy.pack (C := C) Y b σ c) → ∃ j, (M j).contact = T := by
    intro b σ c S hs T e k I _ hn hd
    rcases mem_union.mp hs with hs|hs
    · let i : Z := ⟨S,hs⟩
      have hm : (A i).long b σ c ⊆ MarkBuy.pack (fun i => (A i).long) b σ c :=
        subset_biUnion_of_mem (fun i => (A i).long b σ c) (mem_univ i)
      obtain ⟨j,hj⟩ := (A i).short_only h I hn (hd.mono_right (hm.trans subset_union_left))
      exact ⟨.inr (.inl (i,j)),hj⟩
    let i : D := ⟨S,hs⟩
    have hm : Y i b σ c ⊆ MarkBuy.pack Y b σ c :=
      subset_biUnion_of_mem (fun i => Y i b σ c) (mem_univ i)
    exact ⟨.inr (.inr i),ht i b σ c _ _ _ I hn (hd.mono_right (hm.trans subset_union_right))⟩
  obtain ⟨Y,hY⟩ := scarce_tail_table h hi
  obtain ⟨q,hq,hA⟩ :=
    (X.paid21 h hi P K L Y M W ho hM hY X.short_external).absorb h (hu.union hv) hh aux
  have hp : (∑ j, Y.debit19 M j) ≤ 12 * Fintype.card (J ⊕ ((Z × Bool) ⊕ D)) := by
    simpa [mul_comm] using sum_le_sum (s := univ) (fun j _ => (Y.debit_bounds M j).2)
  obtain ⟨long, H⟩ := X.choose_Y
  have A := X.head_team_local P K (X.fan_group_local h hi P K long
    (D := X.fanMembers) (fun S hs => H S (mem_sdiff.mp hs).1))
  rw [mainGroup,union_assoc,← union_assoc (C.scarceSites ∪ X.shortMembers) E,
    add_assoc _ _ (Z.card + (D.card : ℝ))]
  refine ⟨fun w => 169/2 * X.fanMembers.card + q w, ?_, ?_⟩
  · rw [expect_add_distrib, Fintype.expect_const]
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hp
    linarith only [hp,hq]
  intro w
  have AA : X.LocalTeam K P X.fanMembers (fun S e f r => S ∈ X.fanMembers ∧ fanLaw C S e f r)
      (169/2 * X.fanMembers.card) 12 X.fanMembers.card := by
    obtain ⟨D,Q,u,hl,hp,ht⟩ := A
    refine ⟨D,Q,u,hl,hp,?_⟩
    intro b σ c S hs T e k I hd hn ha
    obtain ⟨hb,U,f,r,J,he,hL,hu,hnd,hq⟩ := ht b σ c S hs T e k I hd hn ha
    exact ⟨hb,U,f,r,J,he,⟨hs,hL⟩,hu,hnd,hq⟩
  have H := X.union_team_local h P K AA (hA w) (by
    rintro S T e f r J ⟨_,B⟩ ⟨_,_,(⟨_,hp,_⟩|⟨_,hk,_⟩)⟩
    · exact main_cross J B (.inl hp) h hi
    exact main_cross J B (.inr hk) h hi)
  obtain ⟨D,Q,u,hl,hp,ht⟩ := H
  refine ⟨D,Q,u,hl,hp,?_⟩
  intro b σ c S hs T e k I hd hn ha
  obtain ⟨hb,U,f,r,J,he,hL,hu,hnd,hq⟩ := ht b σ c S hs T e k I hd hn ha
  refine ⟨hb,U,f,r,J,he,?_,hu,hnd,hq⟩
  rcases hL with ⟨hS,hf⟩|⟨_,hS,hf⟩
  · exact ⟨mem_union_left _ hS,.inl hf⟩
  exact ⟨mem_union_right _ hS,.inr hf⟩


variable (H : ∀ i : E, C.G21Site i.val)

include h hi A B H in
theorem settle_GDZ21 [Nonempty V] (L : C.KLabels X.shortMembers) :
    X.LocalPageTeam P K (X.mainGroup ∪ (E ∪ (Z ∪ D))) (X.selectedRule L)
      (169/2 * X.fanMembers.card +
        (86 * C.scarceSites.card + 14 * C.release.card + 86 * X.shortMembers.card) +
        (163/2 * E.card + 82 * Z.card + 151/2 * D.card))
      19 (X.fanMembers.card + (packingNumber G + E.card + 2 * X.shortMembers.card) +
        (Z.card + (D.card : ℝ))) := by
  obtain ⟨U,W,hU⟩ := G21Site.submit h hi H
  let R (j : E × Bool) := (H j.1).request j.2
  have he : 163/2 * (E.card : ℝ) = 115/2 * E.card + 12 * Fintype.card (E × Bool) := by
    simp; ring
  rw [he]
  refine X.settle_clients21 h hi P K A B R W (G21Site.disjoint h H) ?_ L
  intro T ht
  obtain ⟨i,b,hb⟩ := hU T ht
  exact ⟨(i,b),hb⟩

end RegularIndex

end
end Tuza.ColorPlan


