import Tuza.Draft19Splice

/-! ## §19 on the original family of singles

Arbitrary other users of the §18 bases are kept on the same sheet. The
D′ contacts are grouped automatically, with zero, one or two exterior
ends per paired request. G and Z are grouped by the common red before
their permissions are assigned. The output records exactly which short
obligations still need an opposite end, with their outgoing transfers
or their unused allowances. -/
namespace Tuza.ColorPlan.Draft19
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g k r : Sym2 V}
namespace Batch
variable {J : Type*} [Fintype J] (B : Batch C J) (h : IsOptimal (triangles G) F)
    {i j k : J}
variable {E : Finset (Edges V)} (P : ∀ i : E, C.TicketSite i.val)
    (hn : ∀ i j, ((P i).request j).role ≠ .prime)
    (ho : ∀ j, B.single j ∉ E)

include h hn ho
set_option maxHeartbeats 1800000 in
theorem section19 (hi : C.DistinctInputs) (GZ : Finset (Edges V)) (L R : Edges V → Sym2 V)
    (Hgz : ∀ S ∈ GZ, C.LatePair S (L S) (R S))
    (hd : Disjoint E GZ) (he : ∀ j, B.single j ∉ GZ)
    {X : C.MarkBuy} {d : ℕ} {n : ℝ} {x : C.MarkTally}
    (hx : ∀ i j, ((P i).request j).role = .both → ((P i).request j).local18 X)
    (hl : C.MarkBound X x d n) :
    ∃ (U : Finset (Edges V)) (A : ∀ i : U, Front C i.val (R i.val))
      (tariff : J → ℚ),
      U ⊆ GZ ∧ Set.InjOn R ↑U ∧
      (∀ S ∈ U, ∀ T ∈ GZ, ∀ f g k, C.PriorityJoin S T f g k → f ≠ L S → g = L T) ∧
      (∀ j, tariff j = 43/4 ∨ tariff j = 12) ∧
      (∀ j ∈ B.bare, tariff j = 12) ∧
      ∀ (N M : U → Tuza.Requests.Neighbor),
      ∃ (Y : Draw19 U → C.MarkBuy) (u : Draw19 U → C.MarkTally),
      (∀ s, C.MarkBound (Y s) (u s) (max d 21)
        (n + Fintype.card J + C.release.card + 3 * B.pairs.card + 2 * GZ.card)) ∧
      (𝔼 s, C.tallyWeight (u s)) + outgoing A B.requests N M +
        ((∑ j ∈ B.unmatched A, tariff j : ℚ) : ℝ) ≤
        C.tallyWeight x + 14 * C.release.card + 86 * (Fintype.card J + (GZ.card : ℝ)) +
        ((∑ i, (P i).fee : ℚ) : ℝ) ∧
      ∀ s b σ c (K : C.BlockKit) T, ¬K.secured b σ c T → Disjoint T (Y s b σ c) →
        (∀ e ∈ T, e ∈ X b σ c → b = true ∧ ¬ C.BasicSpoke e T ∧
          ∃ i j, ((P i).request j).role = .both ∧ ((P i).request j).demand = e ∧
            T ≠ ((P i).request j).contact) ∧
        (∀ i : E, ¬(P i).Due T b c) ∧
        (∀ S ∈ GZ, ∀ p q, C.Incidence S T p q →
          ∃ i : U, i.val = S ∧ uncovered A B.requests N M i b s T) ∧
        ∀ j p q, C.Incidence (B.single j) T p q →
          j ∈ B.unmatched A ∧ T = B.request j := by
  obtain ⟨Q,U,hu,huq,HQ,hr,ht⟩ := LatePair.split h hi L R Hgz
  have subU : U ⊆ GZ := hu.symm ▸ (subset_union_right : U ⊆ Q ∪ U)
  have subQ : Q ⊆ GZ := hu.symm ▸ (subset_union_left : Q ⊆ Q ∪ U)
  have size : (GZ.card : ℝ) = Q.card + (U.card : ℝ) := by
    rw [hu,card_union_of_disjoint huq,Nat.cast_add]
  let A (i : U) := Classical.choice (fronts h hi (Hgz _ (subU i.property)))
  obtain ⟨W,Y₀,u₀,hW,hY₀,hu₀,hc⟩ := HQ
  let D := fun i => (A i).ticket
  let Z := splice (splice P W) D
  have hQ := hd.mono_right subQ
  have hU : Disjoint (E ∪ Q) U := disjoint_union_left.mpr ⟨hd.mono_right subU,huq⟩
  have ho' : ∀ j, B.single j ∉ (E ∪ Q) ∪ U := by
    intro j
    rw [union_assoc,←hu]
    exact fun hj => (mem_union.mp hj).elim (ho j) (he j)
  have hn' : ∀ i j, ((Z i).request j).role ≠ .prime := by
    refine splice_all _ D (p := fun m => m.role ≠ .prime) (splice_all P W (p := fun m => m.role ≠ .prime) hn ?_) ?_
    · intro i j
      rw [(hW i j).1]; decide
    intro i j
    change ((A i).ticket.request j).role ≠ .prime
    rw [((A i).late j).1]; decide
  obtain ⟨S⟩ := B.setup h Z hn' ho'
  refine ⟨U,A,S.tariff,subU,hr,ht,S.tariff_values,?_,?_⟩
  · intro j hj
    rw [Setup.tariff,dite_eq_right (mem_sdiff.mp hj).2]
  intro N M
  have hx' : ∀ i j, ((Z i).request j).role = .both → ((Z i).request j).local18 X := by
    refine splice_all _ D (p := fun m => m.role = .both → m.local18 X)
      (splice_all P W (p := fun m => m.role = .both → m.local18 X) hx ?_) ?_
    · intro i j hj
      rw [(hW i j).1] at hj
      contradiction
    intro i j hj
    change ((A i).ticket.request j).role = .both at hj
    rw [((A i).late j).1] at hj
    contradiction
  have hD : ∀ (i : U) T b c, (A i).ticket.Due T b c → ∃ j, (Z j).Due T b c :=
    fun i T b c ha => splice_due_right (splice P W) D hU (i := i) ha
  obtain ⟨Y,u,hY,hp,hcov⟩ := S.all_payments A N M hi ho' hr hD hx' hl
  refine ⟨fun s b σ c => Y s b σ c ∪ Y₀ b σ c,
    fun s b σ c => u s b σ c + u₀ b σ c,fun s => ((hY s).union hY₀).relax (by omega) ?_,?_,?_⟩
  · have hh : (S.assembly.terms : ℝ) ≤ 3 * B.pairs.card := by
      exact_mod_cast (show S.assembly.terms ≤ 3 * B.pairs.card by simpa using S.assembly.accounting.2)
    linarith only [hh,size,Nat.cast_nonneg (α := ℝ) Q.card]
  · unfold Z at hp
    rw [splice_fees _ _ hU,splice_fees _ _ hQ,Rat.cast_add,Rat.cast_add] at hp
    unfold D at hp
    simp only [C.tally_add,expect_add_distrib,Fintype.expect_const]
    linarith only [hp,hu₀,size]
  intro s b σ c K T hK hmiss
  obtain ⟨hy,hy₀⟩ := disjoint_union_right.mp hmiss
  obtain ⟨hsafe,hz,hA,hB⟩ := hcov s b σ c K T hK hy
  have hZ (i) : ¬(splice P W i).Due T b c := by
    intro ht
    obtain ⟨j,hj⟩ := splice_due_left (splice P W) D ht
    exact hz j hj
  refine ⟨?_,?_,?_,hB⟩
  · intro e he hex
    cases b
    · exact (hsafe (.inl (not_disjoint_iff.mpr ⟨_,he,hex⟩))).elim
    refine ⟨rfl,fun hh => hsafe (.inl ⟨_,he,hex,fun _ _ _ => .inr hh⟩),?_⟩
    by_contra hnz
    apply hsafe
    refine .inl ⟨_,he,hex,?_⟩
    rintro (i|⟨i,j⟩) hj hd
    · have hr := hj.1
      rw [S.first,(B.use_spec h i).2.2.1] at hr
      contradiction
    have hr := hj.1
    rw [S.other] at hd hr ⊢
    have hh : ∀ i j, ((Z i).request j).role = .both →
        ((Z i).request j).demand = e → T = ((Z i).request j).contact := by
      let p := fun m : C.Nomination => m.role = .both → m.demand = e → T = m.contact
      refine splice_all _ D (p := p) (splice_all P W (p := p) ?_ ?_) ?_
      · exact fun i j hr hd => by_contra fun ht => hnz ⟨i,j,hr,hd,ht⟩
      · intro i j hr
        rw [(hW i j).1] at hr
        contradiction
      intro i j hr
      change ((A i).ticket.request j).role = .both at hr
      rw [((A i).late j).1] at hr
      contradiction
    exact .inl (hh i j hr hd)
  · intro i ht
    obtain ⟨j,hj⟩ := splice_due_left P W ht
    exact hZ j hj
  intro S hS f k I
  rw [hu] at hS
  rcases mem_union.mp hS with hS|hS
  · obtain ⟨j,hj⟩ := splice_due_right P W hQ (hc K b σ c ⟨S,hS⟩ T f k I hK hy₀)
    exact (hZ j hj).elim
  exact ⟨⟨S,hS⟩,rfl,hA ⟨S,hS⟩ f k I⟩

end Batch
end
end Tuza.ColorPlan.Draft19
