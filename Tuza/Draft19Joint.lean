import Tuza.Draft19Transfer

/-! ## A joint §19 account for all ungrouped G/Z members and exterior D′ users

All members use the common §18 register W, including its prior two-branch
conditional users. The 14-unit charge occurs once per original release.
The unpaired D′ tariff survives only on the contacts still outstanding.
Further D′ ends without an exterior use may be supplied as D. -/
namespace Tuza.ColorPlan.Draft19
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g k r : Sym2 V}
variable {J H : Type*} [Fintype J] [Fintype H]
    {E : Finset (Edges V)} {red : Edges V → Sym2 V}
    (h : IsOptimal (triangles G) F)
    (P : ∀ i : E, C.TicketSite i.val)
    (W : C.TicketSheet H)
    (B : C.PrimeBatch J)
variable (A : ∀ i : E, Front C i.val (red i.val)) (D : Finset (Edges V))
    (N M : E → Tuza.Requests.Neighbor)

include h
set_option maxHeartbeats 900000 in
theorem joint {X : C.MarkBuy} {d : ℕ} {n : ℝ} {x : C.MarkTally}
    (hr : Set.InjOn red ↑E)
    (ho : Fresh (fun i => (A i).ticket) W)
    (he : ∀ j, B.single j ∉ E) (hd : ∀ i j, B.contact i ≠ (W.row j).contact)
    (hn : ∀ j, (W.row j).role ≠ .prime) (hs : W.Separate)
    (hx : W.ready W.plain X) (hl : C.MarkBound X x d n) :
    ∃ (Y : Draw19 E → C.MarkBuy) (u : Draw19 E → C.MarkTally) (tariff : J → ℚ),
      (∀ s, C.MarkBound (Y s) (u s) (max d 21)
        (n + C.release.card + 3 * B.pairs.card + Fintype.card J + 2 * E.card)) ∧
      (∀ j, tariff j = 43/4 ∨ tariff j = 12) ∧
      (𝔼 s, C.tallyWeight (u s)) + outgoing A (requests B D) N M +
        ((∑ j ∈ unmatched B A, tariff j : ℚ) : ℝ) ≤
        C.tallyWeight x + 14 * C.release.card + 86 * (Fintype.card J + (E.card : ℝ)) +
        ((∑ j, (W.row j).role.rate : ℚ) : ℝ) + ((∑ T ∈ D, dueFrom A (requests B D) T : ℚ) : ℝ) ∧
      ∀ s b σ c,
      (∀ T, W.safe W.plain X b σ c T → ¬Disjoint T (Y s b σ c)) ∧
      (∀ j, (W.row j).required b c → ¬Disjoint (W.row j).contact (Y s b σ c)) ∧
      ∀ (K : C.BlockKit) T, ¬K.secured b σ c T → Disjoint T (Y s b σ c) →
        (∀ i : E, (A i).requested T → T ∉ D) ∧
        (∀ (i : E) p q, C.Incidence i.val T p q →
          uncovered A (requests B D) N M i b s T) ∧
        ∀ j p q, C.Incidence (B.single j) T p q → j ∈ unmatched B A ∧ T = B.request j := by
  let R := fun i => (A i).ticket
  have hR : Late R := fun i j => ((A i).late j).1
  obtain ⟨Z,v,p,hZ,hp,hv,h₀,h₁,h₂,h₃,h₄⟩ :=
    register h R W B ho hR he hd hn hs hx hl
  obtain ⟨L,w,hL,hw,hlong⟩ := long_payments h B
  obtain ⟨Y,u,hY,hu,hpair⟩ := pool A (requests B D) N M h
  let U (s : Draw19 E) : C.MarkBuy := fun b σ c => (Z b σ c ∪ L b σ c) ∪ Y s b σ c
  let t (s : Draw19 E) : C.MarkTally := fun b σ c => v b σ c + w b σ c + u s b σ c
  refine ⟨U,t,p,fun s => ((hZ.union hL).union (hY s)).relax (by omega) le_rfl,hp,?_,?_⟩
  · have hb := (Rat.cast_le (K := ℝ)).mpr (cancel h B A D hr p hp)
    simp only [Rat.cast_add] at hb
    simp only [t,C.tally_add,expect_add_distrib,Fintype.expect_const,hw]
    unfold R at hv
    linarith only [hv,hu,hb]
  intro s b σ c
  refine ⟨fun T hT hd => h₀ b σ c T hT (hd.mono_right (subset_union_left.trans subset_union_left)),
    fun j hr hd => h₁ b σ c j hr (hd.mono_right (subset_union_left.trans subset_union_left)),?_⟩
  intro K T hn hd
  obtain ⟨hZL,hY⟩ := disjoint_union_right.mp hd
  obtain ⟨hZ,hL⟩ := disjoint_union_right.mp hZL
  have hq := hpair s K b σ c T hn hY
  refine ⟨fun i ht hu => (hq i).1 ht (mem_union_right _ hu),?_,?_⟩
  · intro i p q I
    exact ((hq i).2 p q I).resolve_left fun ha => h₂ b σ c i T ha hZ
  intro j p q I
  rcases hlong K b σ c j T p q I hn hL with rfl|rfl
  · have hleft : j ∈ B.singlesLeft := mem_filter.mpr ⟨mem_univ _,
      fun hp => h₃ K b σ c j hp hn hZ⟩
    refine ⟨mem_filter.mpr ⟨hleft,?_⟩,rfl⟩
    rintro ⟨i,hi⟩
    exact (hq i).1 hi (matched B D j hleft)
  exact (h₄ K b σ c j hn hZ).elim

end
end Tuza.ColorPlan.Draft19
