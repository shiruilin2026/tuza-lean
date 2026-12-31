import Tuza.Draft14Exact
import Tuza.Draft19Choice

/-! # §§14, 19, 22. Synchronizing the two ends at D′

Use the designation selected by the ordinary neighbor. Its unpaired
D′ requester buys on tails for a short designation, and on the
permitted half of heads for a long one. This choice uses no vertex bits.
-/
namespace Tuza.ColorPlan.RegularIndex.Draft14
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)
    (D' : ∀ j : late X, Draft19.Client C (X.entry j))
    (long : Fin (singleCount F) → Edges V → Prop)

include h in
theorem select19 :
    ∃ a : late X → Option (Fin (singleCount F)),
      ∀ (j : late X) T e k, C.Incidence (X.entry j) T e k → T = (D' j).request →
      ∀ i ∈ early X, i ≠ j.val → ¬ Disjoint T (X.entry i) →
      ∀ b s, branch X long i T b s → primeGate X T (a j) b s := by
  let L (j : late X) (i : Fin (singleCount F)) :=
    i ∈ early X ∧ i ≠ j.val ∧ ¬ Disjoint (D' j).request (X.entry i) ∧ long i (D' j).request
  refine ⟨fun j => if H : ∃ i, L j i then some H.choose else none,?_⟩
  rintro j T e k I rfl i hi' hn hm b s hb
  dsimp only
  split
  · rename_i H
    have hs : L j H.choose := H.choose_spec
    have he := X.other_unique h I hs.2.2.1 hs.2.1 hm hn
    have hx : long i (D' j).request := he ▸ hs.2.2.2
    rw [he]
    simpa [branch,hx,primeGate] using hb
  rename_i H
  have hx : ¬ long i (D' j).request := fun hx => H ⟨i,hi',hn,hm,hx⟩
  simpa [branch,hx,primeGate] using hb

theorem outside19 (hn : X.mainGroup = ∅) {i : Fin (singleCount F)}
    (hu : i ∈ X.unsettled) (ho : i ∉ early X) : i ∈ late X := by
  have ht : i ∉ team X := fun he => notMem_empty _ (hn ▸ (in_team X).mp he)
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu,fun hf => ho (mem_sdiff.mpr ⟨hf,ht⟩)⟩,ht⟩

include h hi in
theorem prime_all (hn : X.mainGroup = ∅) (hs : partners X D') :
    ∃ A : X.Balanced K P, Cut.IntegerBill 21 (11 * packingNumber G)
      (fun x => A.rule.count true (Cut.color x)) := by
  obtain ⟨long,Q,Y,u,hl,hq,hd,_⟩ := exact_joint X h hi P (early X)
    (fun _ ht => early_sub X ht) (fun _ ht => (mem_filter.mp (mem_sdiff.mp ht).1).2)
  obtain ⟨a,ha⟩ := select19 X h D' long
  let B := clients X D'
  obtain ⟨Z,z,hz,hz',hb⟩ := B.alone h hi X
  obtain ⟨R,W,v,hv,hr,hw⟩ := unpaired_choice X h hi K P D' a
  obtain ⟨E,t,ht,ht',he⟩ := retained X h hi K
  have hc : (𝔼 s, (C.tallyWeight (u s) + C.tallyWeight (v s))) ≤
      86 * (early X).card + 12 * B.singlesLeft.card -
        X.totalOrders P Q - X.totalOrders P R := by
    rw [expect_add_distrib]
    change _ ≤ 12 * (B.singlesLeft.card : ℝ) at hr
    linarith only [hq,hr]
  obtain ⟨s,_,hs'⟩ := exists_le_of_expect_le univ_nonempty hc
  have hnum : ((X.further \ X.unsettled).card : ℝ) + (early X).card +
      (4 * packingNumber G + (packingNumber G : ℝ)) ≤ 6 * packingNumber G := by
    linarith only [first_terms X h]
  have hu := ((ht.union (hl s)).union (hz.union (hv s))).relax le_rfl hnum
  have hfinal : X.Complementary22 K (merge X Q R)
      (fun b σ c => E b σ c ∪ Y s b σ c ∪ (Z b σ c ∪ W s b σ c))
      (fun i _ _ => i ∈ X.unsettled) := by
    intro b σ c i hf T e k I hI hsec hdis
    obtain ⟨hey,hzw⟩ := disjoint_union_right.mp hdis
    obtain ⟨hE,hY⟩ := disjoint_union_right.mp hey
    obtain ⟨hZ,hW⟩ := disjoint_union_right.mp hzw
    have hmem : i ∈ X.unsettled :=
      by_contra fun hx => he b σ c i hf hx T e k I hsec hE
    have no_turn {j l f g} (hj : j ∈ early X) (hl : l ∈ late X)
        (hne : j ≠ l) (J : C.Incidence (X.entry l) T f g)
        (hm : ¬Disjoint T (X.entry j)) (hgate : branch X long j T b s) : False := by
      let w : late X := ⟨l,hl⟩
      obtain ⟨hw',heq⟩ := hb K b σ c w T f g J hsec hZ
      have heq' : T = (D' w).request := heq
      rcases hw w hw' s b σ c (heq' ▸ hsec) (heq' ▸ hW) with hreg|hmiss
      · exact X.no_partner_regular h J (early_sub X hj) hne hm (heq'.symm ▸ hreg.1)
      exact hmiss.2 (heq' ▸ ha w T f g J heq' j hj hne hm b s hgate)
    by_cases hi' : i ∈ early X
    · rcases hd s K b σ c i hi' T e k I hsec hY with hr'|⟨_,j,hj,hout,hne,⟨f,J⟩,hg⟩
      · exact .inl ⟨hr'.1,X.fulfill_lift (B := fun b : Bool => if b then Q else R) true hr'.2⟩
      have hj' : j ∉ X.unsettled := fun hu =>
        no_turn hi' (outside19 X hn hu hout) hne.symm J (X.incident_meets I) hg
      exact .inr ⟨hmem,j,hj,hne.symm,hj',fun d => hj' (disp_unsettled X h hi J d),f,k,J⟩
    have hlate := outside19 X hn hmem hi'
    let w : late X := ⟨i,hlate⟩
    obtain ⟨hw',heq⟩ := hb K b σ c w T e k I hsec hZ
    have heq' : T = (D' w).request := heq
    rcases hw w hw' s b σ c (heq' ▸ hsec) (heq' ▸ hW) with hreg|hmiss
    · rw [heq']
      exact .inl ⟨hreg.1,X.fulfill_lift (B := fun b : Bool => if b then Q else R) false hreg.2⟩
    obtain ⟨j,hj,hne,f,r,_,_,J⟩ := X.opposite_outside h I
      (show SinglePartner F (X.entry i) T from heq'.symm ▸ hs w)
      (show ¬X.ToRegular i T from heq'.symm ▸ hmiss.1)
    by_cases hj' : j ∈ X.unsettled
    · by_cases hm : j ∈ early X
      · rcases hd s K b σ c j hm T f k J hsec hY with hr'|⟨_,_,_,_,_,_,hg⟩
        · exact (X.no_partner_regular h J (X.further_outside hf) hne.symm
            (X.incident_meets I) hr'.1).elim
        exact (no_turn hm hlate hne I (X.incident_meets J) hg).elim
      let v : late X := ⟨j,outside19 X hn hj' hm⟩
      have heqv := (hb K b σ c v T f k J hsec hZ).2
      exact (unpaired B hw' (show v ≠ w from fun hv => hne (congrArg Subtype.val hv))
        (heqv.symm.trans heq)).elim
    exact .inr ⟨hmem,j,hj,hne.symm,hj',fun d => hj' (disp_unsettled X h hi J d),f,k,J⟩
  have bill := finish X h hi K P hfinal hu (by
    rw [tally_add,tally_add,tally_add]
    rw [Fintype.card_coe] at hz'
    linarith only [hs',ht',hz',sum_budget X h hi,merge_cost X P Q R,
      Nat.cast_nonneg (α := ℝ) (team X).card])
  norm_num at bill
  exact bill

end
end Tuza.ColorPlan.RegularIndex.Draft14
