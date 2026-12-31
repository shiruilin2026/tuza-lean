import Tuza.Direct19Pool

/-! ## §§18–19. Withhold the bases of all exceptional substitutions at once.

Only the geometry of the mixed base and the price are used here. A sole
priority request, a tails designation and the large class can therefore
all be processed on the same sheet. -/
namespace Tuza.ColorPlan.Draft19.Batch
open Finset Sym2 FullCut RegularIndex
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {B : Batch C J} {h : IsOptimal (triangles G) F}
    {E : Finset (Edges V)} {P : ∀ i : E, C.TicketSite i.val}
    {T S : Edges V} {p q r : Sym2 V}
namespace Setup
variable {R : B.Setup h P} {X : C.RegularIndex} {K : C.BlockKit}
    {hi : C.DistinctInputs} {Y : C.ScarceTable}
    {Q : C.scarceSites → Finset (Sym2 V)} {U : C.MarkBuy}


structure Withheld (R : B.Setup h P) where
  senders : Finset J
  unpaired : senders ⊆ B.singlesLeft
  price : ∀ i : senders, R.tariff i = 43/4

namespace Withheld
variable (A : R.Withheld)
theorem outer (i : A.senders) : i.val ∈ B.exposed := by
  by_contra hh
  have hp := A.price i
  rw [tariff,dite_eq_right hh] at hp
  norm_num at hp

def sender (i : A.senders) : B.Index P := .inl ⟨i.val,A.outer i⟩
def book (i : A.senders) := (R.A.row (A.sender i)).book

theorem paid (i : A.senders) : R.A.restricted18 (A.book i) := by
  by_contra hn
  unfold book sender at hn
  have hp := A.price i
  rw [tariff,dite_eq_left (A.outer i),TicketSheet.tariff18,ite_eq_right hn] at hp
  norm_num at hp

theorem prime (i : A.senders) : (R.A.row (A.sender i)).role = .prime := by
  rw [sender,R.first,(B.use_spec h _).2.2.1]


theorem bases : Function.Injective A.book := by
  intro i j he
  have hp := (A.paid j).1
  have hh := R.A.at_pair (A.sender i) h.feasible he (card_le_one.mp hp.le _
    ((R.A.belongs _).mpr ⟨_,he,A.prime i,rfl⟩) _
    ((R.A.belongs _).mpr ⟨_,rfl,A.prime j,rfl⟩))
  unfold sender at hh
  have hu := congrArg Subtype.val (Sum.inl.inj hh)
  exact Subtype.ext hu

variable (D : R.A.Reserve)
open Credits (bit)

def canceled := univ.image A.book
def other := univ \ A.canceled

theorem count : A.canceled.card = A.senders.card := by
  rw [canceled,card_image_of_injective _ A.bases,card_univ,Fintype.card_coe]

theorem available (i : A.senders) :
    let N := R.A.portfolio h.feasible D (A.book i)
    (∑ a ∈ N.I, N.rate18 a) = 43/4 ∧ 14 + N.gross = 195/4 := by
  have hh : A.sender i ∈ R.A.unpairedRows := by
    rw [R.remaining]
    exact mem_image.mpr ⟨⟨i.val,A.outer i⟩,
      mem_filter.mpr ⟨mem_univ _,A.unpaired i.property⟩,rfl⟩
  have he : R.A.rangeAt (A.book i) .prime = {(R.A.row (A.sender i)).a} :=
    by
      obtain ⟨a,ha⟩ := card_eq_one.mp (A.paid i).1
      have hb : (R.A.row (A.sender i)).a ∈ R.A.rangeAt (A.book i) .prime :=
        (R.A.belongs _).mpr ⟨A.sender i,rfl,A.prime i,rfl⟩
      rw [ha,mem_singleton] at hb
      rw [ha,hb]
  dsimp only
  constructor
  · change (∑ a ∈ R.A.rangeAt (A.book i) .prime, _) = _
    rw [he,sum_singleton]
    change R.A.rate18 h.feasible D (A.sender i) = _
    rw [R.A.unpaired18 h.feasible D hh,TicketSheet.tariff18]
    exact ite_eq_left (A.paid i)
  obtain ⟨hp,hz,hb,hh,hl⟩ := A.paid i
  norm_num [TicketPortfolio.gross,TicketPortfolio.contribution,Credits.C,TicketSheet.portfolio,
    hp,hz,hb,hh,hl]

def net (i : C.release) := (R.A.portfolio h.feasible D i).outlay -
    72 * Tickets.mass (R.A.portfolio h.feasible D i).switch

theorem cap :
    (∑ i ∈ A.other, net D i) + (∑ j ∈ R.A.pairedRows, R.A.requestRate h.feasible D j) +
      (∑ j ∈ R.A.unpairedRows, R.A.tariff18 j) + 38 * A.senders.card ≤
      14 * C.release.card + ∑ j, (R.A.row j).role.rate := by
  have hh (i : C.release) :
      (if i ∉ A.canceled then net D i else 0) +
        (∑ a ∈ (R.A.portfolio h.feasible D i).I, (R.A.portfolio h.feasible D i).rate18 a) +
        (if i ∈ A.canceled then 38 else 0) ≤ 14 + (R.A.portfolio h.feasible D i).gross := by
    by_cases he : i ∈ A.canceled
    · rw [ite_eq_right (not_not.mpr he),ite_eq_left he]
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      rw [(A.available D i).1,(A.available D i).2]; norm_num
    rw [ite_eq_left he,ite_eq_right he,add_zero]
    exact (R.A.portfolio h.feasible D i).base18 h
  have hg : (∑ i, (R.A.portfolio h.feasible D i).gross) = ∑ j, (R.A.row j).role.rate :=
    R.A.rate_sum h.feasible D
  have ht := sum_le_sum (s := univ) fun i _ => hh i
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,
    R.A.sum18 h.feasible D,hg,filter_mem_eq_inter,univ_inter,
    sum_const,sum_const,card_univ,Fintype.card_coe,A.count,nsmul_eq_mul,nsmul_eq_mul] at ht
  have he : univ.filter (fun i => i ∉ A.canceled) = A.other := by ext; simp [other]
  rw [he] at ht
  linarith only [ht]

theorem switch_ok {i : C.release} {c : V → Bool}
    (hs : (R.A.portfolio h.feasible D i).switch c) : i ∈ A.other := by
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hm
  obtain ⟨i,_,rfl⟩ := mem_image.mp hm
  exact one_ne_zero (((A.paid i).1).symm.trans (card_eq_zero.mpr hs.1.2.2.1))

def take (b : Bool) (c : V → Bool) :=
  A.other.biUnion fun i => (R.A.portfolio h.feasible D i).edges b c

def finish (U : C.MarkBuy) : C.MarkBuy :=
  let G := R.A.register h.feasible D
  fun b σ c => (if b then (U b σ c \ G.remove c) ∪ G.insertSpokes c else U b σ c) ∪ A.take D b c

def bill : C.MarkTally := fun b _ c =>
  ∑ i ∈ A.other, if b then ((R.A.portfolio h.feasible D i).increment c : ℝ)
    else ((R.A.portfolio h.feasible D i).edges false c).card

theorem mean : C.tallyWeight (A.bill D) = ((∑ i ∈ A.other, net D i : ℚ) : ℝ) := by
  have he (i : C.release) := congrArg (fun f : (V → Bool) → ℚ => 𝔼 c, f c)
    (funext ((R.A.portfolio h.feasible D i).increment_eq h))
  simp only [tallyWeight,bill,ite_true,Bool.false_eq_true,ite_false,Fintype.expect_const,
    expect_sum_comm,mul_sum,←sum_add_distrib,Rat.cast_sum]
  apply sum_congr rfl
  intro i _
  have hh := he i
  rw [expect_add_distrib] at hh
  unfold net TicketPortfolio.outlay Tickets.mass
  rw [←hh]
  simp [Fintype.expect_eq_sum_div_card]
  ring

theorem bound {x : C.MarkTally} {d : ℕ} {n : ℝ} (hx : C.MarkBound U x d n)
    (hr : R.A.ready18 h.feasible D U) :
    C.MarkBound (A.finish D U) (fun b σ c => x b σ c + A.bill D b σ c)
      (max d 19) (n + A.other.card) := by
  let G := R.A.register h.feasible D
  refine ⟨?_,fun σ => (hx.terms σ).add ?_⟩
  · rintro (_|_) σ c
    · have he : ((A.take D false c).card : ℝ) ≤ A.bill D false σ c := by
        simp only [bill,Bool.false_eq_true,ite_false,←Nat.cast_sum]
        exact_mod_cast (show (A.take D false c).card ≤
          ∑ i ∈ A.other, ((R.A.portfolio h.feasible D i).edges false c).card from card_biUnion_le)
      exact (Nat.cast_le.mpr (card_union_le (U false σ c) (A.take D false c))).trans
        (by rw [Nat.cast_add];exact add_le_add (hx.upper _ _ _) he)
    have hh : ((A.finish D U true σ c).card : ℚ) ≤ (U true σ c).card +
        ∑ i ∈ A.other, ((G.portfolio i).increment c : ℚ) := by
      have hm : ((U true σ c \ G.remove c).card : ℚ) + (G.remove c).card = (U true σ c).card :=
        by exact_mod_cast card_sdiff_add_card_eq_card (hr σ c)
      rw [G.remove_card h (R.A.unique h.feasible D R.separate)] at hm
      have hi := G.insert_card h c
      have ht : ((A.finish D U true σ c).card : ℚ) ≤
          (↑(U true σ c \ G.remove c).card + (G.insertSpokes c).card : ℚ) +
          ∑ i ∈ A.other, (((G.portfolio i).edges true c).card : ℚ) := by
        rw [←Nat.cast_sum]
        exact_mod_cast (card_union_le ((U true σ c \ G.remove c) ∪ G.insertSpokes c) (A.take D true c)).trans (Nat.add_le_add (card_union_le _ _)
          (show (A.take D true c).card ≤ ∑ i ∈ A.other, ((G.portfolio i).edges true c).card
            from card_biUnion_le))
      have he := sum_le_sum (s := A.other) fun i _ => ((G.portfolio i).increment_eq h c).ge
      rw [sum_add_distrib] at he
      have hb : (∑ i ∈ A.other, bit ((G.portfolio i).switch c)) ≤
          ∑ i, bit ((G.portfolio i).switch c) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by unfold bit;split <;> norm_num)
      linarith only [hm,hi,ht,he,hb]
    have hu := (Rat.cast_le (K := ℝ)).mpr hh
    simp only [Rat.cast_natCast,Rat.cast_add,Rat.cast_sum] at hu
    exact hu.trans (add_le_add (hx.upper _ _ _) le_rfl)
  have ht := Cut.IntegerBill.list A.other
    (fun i c => (((G.portfolio i).increment (Cut.color c)) : ℝ))
    (fun i _ => Cut.IntegerBill.natural (G.portfolio i).increment_reads)
  rw [mul_one] at ht
  exact ht

theorem keep_edge (j : B.Index P) {e : Sym2 V} {b : Bool} {c : V → Bool}
    (hw : (R.A.row j).book ∈ A.other)
    (ht : e ∈ (R.A.row j).contact) (he : e ∈ (R.A.register h.feasible D).edges b c) :
    e ∈ A.take D b c := by
  obtain ⟨t,_,ht'⟩ := mem_biUnion.mp he
  have hh : e = (R.A.register h.feasible D).edge t := by
    unfold TicketPortfolio.edges at ht'
    split at ht'
    · exact mem_singleton.mp ht'
    simp at ht'
  have he' : e ∈ fixedEdges t.val := hh.symm ▸ (R.A.register h.feasible D).base t
  obtain ⟨ho,hc⟩ := mem_filter.mp (C.ordinary t.property)
  have hf := (mem_sdiff.mp ho).1
  have hmem := fixed_subset _ he'
  have hbook : t = (R.A.row j).book := by
    rw [Nomination.contact,book_sides,mem_insert,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact Subtype.ext (h.feasible.owner hf
        (mem_sdiff.mp (mem_filter.mp (C.ordinary (R.A.row j).book.property)).1).1
        hmem (fixed_subset _ (R.A.row j).fixed))
    · obtain ⟨T,hT,heT⟩ := (R.A.row j).single
      have hg := h.feasible.owner hf hT hmem (by simpa [Nomination.demand] using heT)
      rw [hg] at hc
      simp at hc
    exact ((R.A.row j).use.red.out (mem_union_left _ (mem_biUnion.mpr ⟨_,hf,hmem⟩))).elim
  exact mem_biUnion.mpr ⟨t,hbook.symm ▸ hw,ht'⟩

theorem survives {b : Bool} {σ : C.B → Fin 3} {c : V → Bool}
    (hs : R.A.safe D U b σ c T) :
    ¬Disjoint T (A.finish D U b σ c) := by
  cases b
  · exact fun hd => hs (hd.mono_right subset_union_left)
  let G := R.A.register h.feasible D
  change R.A.stable D _ _ _ at hs
  obtain ⟨e,he,hx,ha⟩ := hs
  by_cases hm : e ∈ G.remove c
  case neg =>
    exact not_disjoint_iff.mpr ⟨e,he,mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hx,hm⟩))⟩
  obtain ⟨j,hj,rfl,hs⟩ := R.A.removed h D hm
  have hu := R.A.member j
  rw [hj.1] at hu
  have hh := (R.A.portfolio h.feasible D _).switched h hs hu
  rcases ha j hj rfl with rfl|ht
  · have hb : G.edge (R.A.row j).book ∈ A.take D true c :=
      mem_biUnion.mpr ⟨_,A.switch_ok D hs,hh.1⟩
    unfold G at hb
    rw [R.A.edge j h.feasible D] at hb
    exact not_disjoint_iff.mpr ⟨_,(R.A.row j).mem_base,mem_union_right _ hb⟩
  rw [←R.A.demand j h.feasible] at ht
  obtain ⟨f,hf,hg⟩ := not_disjoint_iff.mp (hh.2.2.2 T ht)
  exact not_disjoint_iff.mpr ⟨_,hf,mem_union_left _
    (mem_union_right _ (mem_biUnion.mpr ⟨_,mem_univ _,hg⟩))⟩

theorem row {L : C.JointBill} (hl : R.assembly.Paid h.feasible D L)
    {b : Bool} {σ : C.B → Fin 3} {c : V → Bool}
    (k : B.Index P) (hk : (R.A.row k).book ∈ A.other)
    (hr : (R.A.row k).required b c) :
    ¬Disjoint (R.A.row k).contact (A.finish D U b σ c ∪ L.edges b σ c) := by
  have hh : ¬Disjoint (R.A.row k).contact
      ((R.A.register h.feasible D).edges b c ∪ L.edges b σ c) := by
    by_cases ha : R.A.alone h.feasible D k
    · exact hl.active k (mem_filter.mpr ⟨mem_univ _,ha.1⟩) b σ c hr.1
    exact fun hg => R.A.hits k h.feasible D hr ha (hg.mono_right subset_union_left)
  obtain ⟨e,he,hg⟩ := not_disjoint_iff.mp hh
  exact not_disjoint_iff.mpr ⟨e,he,(mem_union.mp hg).elim
    (fun hf => mem_union_left _ (mem_union_right _ (A.keep_edge D k hk he hf)))
    (fun hf => mem_union_right _ hf)⟩


end Withheld
end Setup
end
end Tuza.ColorPlan.Draft19.Batch
