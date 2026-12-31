import Tuza.Draft18Families
import Tuza.Draft19Splice

/-! ## Simultaneous conditional short, G/Z and D′ classes, §§15–19
The charges left outstanding are the long sides and the explicitly
identified unpaired requests or outgoing G/Z duties. All released bases are purchased here. -/
namespace Tuza.ColorPlan.Draft19.Batch
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type j} [Fintype J] (B : Batch C J) (h : IsOptimal (triangles G) F)
    (hi : C.DistinctInputs)
    {E : Finset (Edges V)} (f : E → Sym2 V) (cost : E → ℝ)
    (P : ∀ i : E, C.TicketSite i.val) (Y : E → C.MarkBuy) (y : E → C.MarkTally)
    (H : ∀ i : E, Tuza.ColorPlan.Short18.{v,max v j} C i.val (f i) (P i) (Y i) (y i) (cost i))


theorem splice_row {W : Finset (Edges V)} (Q : ∀ i : W, C.TicketSite i.val)
    (i : E) (j : (P i).contacts) :
    ∃ (i' : ↥(E ∪ W)) (j' : (splice P Q i').contacts),
      (splice P Q i').request j' = (P i).request j := by
  refine ⟨⟨i.val,mem_union_left _ i.property⟩,?_⟩
  rw [splice_left]
  exact ⟨j,rfl⟩

include h hi H
set_option maxHeartbeats 1800000 in
theorem together18 (ho : ∀ i, B.single i ∉ E) (GZ : Finset (Edges V)) (L R : Edges V → Sym2 V)
    (Hgz : ∀ S ∈ GZ, C.LatePair S (L S) (R S))
    (hd : Disjoint E GZ) (he : ∀ j, B.single j ∉ GZ) :
    ∃ (U : Finset (Edges V)) (A : ∀ i : U, Front C i.val (R i.val))
      (tariff : J → ℚ),
      U ⊆ GZ ∧ Set.InjOn R ↑U ∧
      (∀ S ∈ U, ∀ T ∈ GZ, ∀ f g k, C.PriorityJoin S T f g k → f ≠ L S → g = L T) ∧
      (∀ j, tariff j = 43/4 ∨ tariff j = 12) ∧
      (∀ j ∈ B.bare, tariff j = 12) ∧
      ∀ (N M : U → Tuza.Requests.Neighbor),
      ∃ (Y : Draw19 U → C.MarkBuy) (u : Draw19 U → C.MarkTally),
      (∀ s, C.MarkBound (Y s) (u s) 21
        ((E.card : ℝ) + Fintype.card J + C.release.card + 3 * B.pairs.card + 2 * GZ.card)) ∧
      (𝔼 s, C.tallyWeight (u s)) + outgoing A B.requests N M +
        ((∑ j ∈ B.unmatched A, tariff j : ℚ) : ℝ) ≤
        (∑ i, cost i) + 14 * C.release.card + 86 * (Fintype.card J + (GZ.card : ℝ)) ∧
      ∀ s b σ c (K : C.BlockKit) T, ¬K.secured b σ c T → Disjoint T (Y s b σ c) →
        (∀ (i : E) p q, C.Incidence i.val T p q → p = f i) ∧
        (∀ S ∈ GZ, ∀ p q, C.Incidence S T p q →
          ∃ i : U, i.val = S ∧ uncovered A B.requests N M i b s T) ∧
        ∀ j p q, C.Incidence (B.single j) T p q →
          j ∈ B.unmatched A ∧ T = B.request j := by
  have hn := Short18.nonprime f cost P Y y H
  obtain ⟨hl,hfees⟩ := Short18.pooled18 f cost P Y y H
  let X := MarkBuy.pack Y
  have hx (i) (j : (P i).contacts) (_ : ((P i).request j).role = .both) :
      ((P i).request j).local18 X :=
    Short18.local18 f cost P Y y H (X := X) (fun _ _ _ => Subset.rfl) i j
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
  obtain ⟨Z₁,u,hY,hp,hcov⟩ := S.all_payments A N M hi ho' hr hD hx' hl
  refine ⟨fun s b σ c => Z₁ s b σ c ∪ Y₀ b σ c,
    fun s b σ c => u s b σ c + u₀ b σ c,fun s => ((hY s).union hY₀).relax (by omega) ?_,?_,?_⟩
  · have hh : (S.assembly.terms : ℝ) ≤ 3 * B.pairs.card := by
      exact_mod_cast (show S.assembly.terms ≤ 3 * B.pairs.card by simpa using S.assembly.accounting.2)
    linarith only [hh,size,Nat.cast_nonneg (α := ℝ) Q.card]
  · unfold Z at hp
    rw [splice_fees _ _ hU,splice_fees _ _ hQ,Rat.cast_add,Rat.cast_add] at hp
    unfold D at hp
    simp only [C.tally_add,expect_add_distrib,Fintype.expect_const]
    linarith only [hp,hu₀,size,hfees]
  intro s b σ c K T hK hmiss
  obtain ⟨hy,hy₀⟩ := disjoint_union_right.mp hmiss
  obtain ⟨hm,hz,hA,hB⟩ := hcov s b σ c K T hK hy
  have hZ (i) : ¬(splice P W i).Due T b c := by
    intro ht
    obtain ⟨j,hj⟩ := splice_due_left (splice P W) D ht
    exact hz j hj
  refine ⟨?_,?_,hB⟩
  · intro i p q I
    by_contra hn
    have hs : ∀ i j, ∃ k, S.A.row k = (P i).request j := by
      intro i j
      obtain ⟨i',j',hh⟩ := splice_row P W i j
      obtain ⟨i'',j'',hh'⟩ := splice_row (splice P W) D i' j'
      exact ⟨.inr ⟨i'',j''⟩,(S.other _ _).trans (hh'.trans hh)⟩
    exact hm (Short18.duties18 f cost P Y y H S.A hs (X := X)
      (fun _ _ _ => Subset.rfl) (S.A.guard18 h hi) S.separate K b σ c i T p q I hK hn).route
  intro S hS f k I
  rw [hu] at hS
  rcases mem_union.mp hS with hS|hS
  · obtain ⟨j,hj⟩ := splice_due_right P W hQ (hc K b σ c ⟨S,hS⟩ T f k I hK hy₀)
    exact (hZ j hj).elim
  exact ⟨⟨S,hS⟩,rfl,hA ⟨S,hS⟩ f k I⟩

end
end Tuza.ColorPlan.Draft19.Batch

