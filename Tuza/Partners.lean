import Tuza.Core

/-!
# The no-base transversal exchange (§§3 and 4)

A contact incident to a fixed single meets the remaining groups on one
edge. Distinct contacts may have the same partner. Grouping the contacts by
partner handles repetitions. The exchange below needs no graph geometry.
-/
namespace Tuza
open Finset
variable {E : Type*} [DecidableEq E] {H P Q : Finset (Finset E)}
  {F R : GroupFamily E} {g : PageGroup E} {t u : Finset E}

/-- One occupied partner edge. A book must be used on a spoke. -/
def SpokeUse (g : PageGroup E) (t : Finset E) : Prop :=
  (t ∩ support g).card = 1 ∧ (g.card = 2 → ∃ u ∈ g, Disjoint t u)

/-- The replacement gains one point per contact and at equality uses
no more groups than the old partners. -/
def PartnerGain (H : Finset (Finset E)) (F : GroupFamily E) (P : Finset (Finset E)) : Prop :=
  ∃ L, IsFeasible H L ∧ occupied L ⊆ occupied F ∪ P.biUnion id ∧
    score F + P.card ≤ score L ∧ (score F + P.card = score L → L.card ≤ F.card)

theorem occupied_union (F R : GroupFamily E) : occupied (F ∪ R) = occupied F ∪ occupied R := by
  ext
  simp [occupied, or_and_right, exists_or]

omit [DecidableEq E] in
theorem score_unit (g : PageGroup E) : score {g} = 3 + if g.card = 2 then 1 else 0 := by
  unfold score books
  by_cases h : g.card = 2
  · rw [filter_eq_self.mpr (by simpa using h)]
    simp [h]
  · rw [filter_eq_empty_iff.mpr (by simpa using h)]
    simp [h]

omit [DecidableEq E] in
theorem IsPacking.restrictTo (h : IsPacking H P) (hQ : Q ⊆ P) : IsPacking H Q :=
  ⟨Subset.trans hQ h.1, fun _ ht _ hu => h.2 (hQ ht) (hQ hu)⟩

theorem single_book (ht : t ∈ H) (hu : u ∈ H) (h3 : TripleSystem H)
    (hc : (t ∩ u).card = 1) : t ≠ u ∧ ValidGroup H {t,u} := by
  have hn : t ≠ u := by
    rintro rfl
    simp [h3 t ht] at hc
  exact ⟨hn, Or.inr ⟨t,ht,u,hu,hn,hc,rfl⟩⟩

private theorem gain_of_two (h3 : TripleSystem H) (hv : ValidGroup H g) (hc : g.card = 2)
    (hp : IsPacking H {t,u}) (hne : t ≠ u) (ht : SpokeUse g t) (hu : SpokeUse g u) :
    PartnerGain H {g} {t,u} := by
  have hsc : score {g} = 4 := by simp [score_unit,hc]
  have ht' := hp.1 (mem_insert_self _ _)
  have hu' := hp.1 (mem_insert_of_mem (mem_singleton_self _))
  have hd := hp.2 (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hne
  obtain ⟨v,hv',hdv⟩ := ht.2 hc
  have hvH := hv.subset hv'
  have hvs := subset_support hv'
  have hps : IsFeasible H {{t}} := (show ValidGroup H {t} from Or.inl ⟨t,ht',rfl⟩).feasible
  by_cases huv : Disjoint u v
  · have hnp : v ∉ ({t,u} : Finset (Finset E)) := by
      intro he
      obtain ⟨x,hx⟩ := h3.ne hvH
      rcases mem_insert.mp he with he|he
      · exact disjoint_left.mp hdv (he ▸ hx) hx
      · exact disjoint_left.mp huv ((mem_singleton.mp he) ▸ hx) hx
    have hpack := hp.insert hvH (by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl|rfl
      · exact hdv.symm
      · exact huv.symm)
    refine ⟨_, hpack.feasible, ?_, ?_, ?_⟩
    · rw [occupied_allSingles, biUnion_insert, occupied_singleton]
      exact union_subset_union hvs (Subset.refl _)
    · rw [score_allSingles, card_insert_of_notMem hnp, hsc, card_pair hne]
      decide
    · rw [score_allSingles, card_insert_of_notMem hnp, hsc, card_pair hne]
      simp
  · have hle := card_le_card (inter_subset_inter (Subset.refl u) hvs)
    have hpos := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp huv)
    have hcard := hu.1
    obtain ⟨huv',hb⟩ := single_book hu' hvH h3 (by omega)
    have hs : Disjoint (occupied {{t}}) (occupied {{u,v}}) := by
      simpa using disjoint_union_right.mpr ⟨hd,hdv⟩
    have hj := hps.disjoint_of_occupied h3 hs
    refine ⟨_,hps.union hb.feasible hs,?_,?_,?_⟩
    · rw [occupied_union,occupied_singleton,occupied_singleton,occupied_singleton,
        support_singleton,support_pair,biUnion_insert,singleton_biUnion]
      intro e he
      simp only [id_eq,mem_union] at he ⊢
      exact he.elim (fun h => .inr (.inl h))
        (fun h => h.elim (fun h => .inr (.inr h)) (fun h => .inl (hvs h)))
    · rw [score_union hj, score_single, score_book huv',hsc,card_pair hne]
      decide
    · rw [score_union hj, score_single, score_book huv',hsc,card_pair hne]
      simp

theorem partner_one (h3 : TripleSystem H) (hv : ValidGroup H g)
    (hp : IsPacking H P) (hu : ∀ t ∈ P, SpokeUse g t) : PartnerGain H {g} P := by
  by_cases he : P = ∅
  · subst P
    exact ⟨_, hv.feasible, subset_union_left, by simp, fun _ => le_rfl⟩
  by_cases hone : P.card = 1
  · obtain ⟨t,rfl⟩ := card_eq_one.mp hone
    have ht := hp.1 (mem_singleton_self t)
    have ha := hu t (mem_singleton_self t)
    by_cases hb : g.card = 2
    · obtain ⟨v,hv',hd⟩ := ha.2 hb
      have hvH := hv.subset hv'
      have hne : t ≠ v := by
        rintro rfl
        obtain ⟨a,ha⟩ := h3.ne ht
        exact disjoint_left.mp hd ha ha
      have hpack := hp.insert hvH (by simpa using hd.symm)
      refine ⟨_,hpack.feasible,?_,?_,?_⟩
      · rw [occupied_allSingles,biUnion_insert,occupied_singleton]
        exact union_subset_union (subset_support hv') (Subset.refl _)
      · rw [score_unit, score_allSingles, card_pair hne.symm]
        simp [hb]
      · rw [score_unit, score_allSingles, card_pair hne.symm]
        simp [hb]
    · rcases hv with ⟨u,huH,rfl⟩ | ⟨v,_,w,_,hne,_,rfl⟩
      · obtain ⟨hn,hnew⟩ := single_book ht huH h3 (by simpa using ha.1)
        refine ⟨_, hnew.feasible, ?_, ?_, ?_⟩
        · simp [union_comm]
        · rw [score_single, score_book hn, card_singleton]
        · simp
      · exact (hb (card_pair hne)).elim
  by_cases htwo : P.card = 2 ∧ g.card = 2
  · obtain ⟨t,u,hn,rfl⟩ := card_eq_two.mp htwo.1
    exact gain_of_two h3 hv htwo.2 hp hn (hu t (by simp)) (hu u (by simp))
  have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  have hlt : score {g} + P.card < score (allSingles P) := by
    rw [score_unit,score_allSingles]
    split <;> omega
  exact ⟨_,hp.feasible, by rw [occupied_allSingles]; exact subset_union_right,
    hlt.le,fun h => (hlt.ne h).elim⟩


theorem PartnerGain.paste (h3 : TripleSystem H) (hf : IsFeasible H F)
    (h : PartnerGain H F P) (k : PartnerGain H R Q)
    (hd : Disjoint (occupied F ∪ P.biUnion id) (occupied R ∪ Q.biUnion id))
    (hpq : Disjoint P Q) : PartnerGain H (F ∪ R) (P ∪ Q) := by
  obtain ⟨A,ha,hs,hle,he⟩ := h
  obtain ⟨B,hb,ht,hge,hf'⟩ := k
  have hab := hd.mono hs ht
  have hfg := hf.disjoint_of_occupied (G := R) h3
    (hd.mono subset_union_left subset_union_left)
  have hd' := ha.disjoint_of_occupied h3 hab
  refine ⟨_, ha.union hb hab, ?_, ?_, ?_⟩
  · rw [occupied_union, occupied_union]
    intro e hm
    have he' := union_subset_union hs ht hm
    simp only [mem_union,mem_biUnion,id_eq, or_and_right,exists_or] at he' ⊢
    grind only
  · rw [score_union hd',score_union hfg,card_union_of_disjoint hpq]
    omega
  · rw [score_union hd',score_union hfg,card_union_of_disjoint hpq,
      card_union_of_disjoint hd',card_union_of_disjoint hfg]
    omega

def HasPartner (F : GroupFamily E) (t : Finset E) : Prop :=
  ∃ g ∈ F, SpokeUse g t ∧ ∀ j ∈ F, j ≠ g → Disjoint t (support j)


theorem partner_gain (h3 : TripleSystem H) (hf : IsFeasible H F)
    (hp : IsPacking H P) (ht : ∀ t ∈ P, HasPartner F t) : PartnerGain H F P := by
  induction F using Finset.induction_on generalizing P with
  | empty =>
    have hp0 : P = ∅ := eq_empty_iff_forall_notMem.mpr (fun t h => by
      obtain ⟨g,hg,_⟩ := ht t h
      simp at hg)
    subst P
    exact ⟨_, hf, subset_union_left, by simp, fun _ => le_rfl⟩
  | @insert g F hg ih =>
    let Q := P.filter fun t => ¬Disjoint t (support g)
    have hsub : Q ⊆ P := filter_subset _ _
    have hgF := hf.valid _ (mem_insert_self g F)
    have hfront : ∀ t ∈ Q, SpokeUse g t ∧ Disjoint t (occupied F) := by
      intro t hm
      obtain ⟨hpt,hnd⟩ := mem_filter.mp hm
      obtain ⟨i,hi,hiu,hio⟩ := ht t hpt
      have heq : g = i := by_contra fun hn => hnd (hio g (mem_insert_self _ _) hn)
      subst i
      refine ⟨hiu,(disjoint_biUnion_right _ _ _).mpr ?_⟩
      exact fun j hj => hio j (mem_insert_of_mem hj) (fun he => hg (he ▸ hj))
    have hback : ∀ t ∈ P \ Q, HasPartner F t ∧ Disjoint t (support g) := by
      intro t hm
      obtain ⟨hpt,hnd⟩ := mem_sdiff.mp hm
      have hd : Disjoint t (support g) := by_contra fun h => hnd (mem_filter.mpr ⟨hpt,h⟩)
      obtain ⟨i,hi,hiu,hio⟩ := ht t hpt
      rcases mem_insert.mp hi with rfl|hi
      · have hc := hiu.1
        rw [disjoint_iff_inter_eq_empty.mp hd,card_empty] at hc
        contradiction
      exact ⟨⟨i,hi,hiu,fun j hj => hio j (mem_insert_of_mem hj)⟩,hd⟩
    have hh := partner_one h3 hgF (hp.restrictTo hsub) fun t hm => (hfront t hm).1
    have hk := ih (hf.mono (subset_insert _ _)) (hp.restrictTo (Q := P \ Q) sdiff_subset)
      fun t hm => (hback t hm).1
    have hd : Disjoint (occupied {g} ∪ Q.biUnion id) (occupied F ∪ (P \ Q).biUnion id) := by
      rw [occupied_singleton,disjoint_union_left,disjoint_union_right,disjoint_union_right]
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
      · exact (disjoint_biUnion_right _ _ _).mpr fun i hi =>
          hf.disjoint (mem_insert_self _ _) (mem_insert_of_mem hi) (fun h => hg (h.symm ▸ hi))
      · exact (disjoint_biUnion_right _ _ _).mpr fun t hm => (hback t hm).2.symm
      · exact (disjoint_biUnion_left _ _ _).mpr fun t hm => (hfront t hm).2
      · exact (disjoint_biUnion_left _ _ _).mpr fun t hm =>
          (disjoint_biUnion_right _ _ _).mpr fun u hu =>
            hp.2 (hsub hm) (mem_sdiff.mp hu).1 (fun h => (mem_sdiff.mp hu).2 ((show t = u from h) ▸ hm))
    simpa only [singleton_union,union_sdiff_of_subset hsub] using
      PartnerGain.paste h3 hgF.feasible hh hk hd disjoint_sdiff_self_right

/-- A transversal on a single with all three partners used away from
book bases contradicts the secondary optimization even in a tie. -/
theorem IsOptimal.no_three (h : IsOptimal H F) (h3 : TripleSystem H)
    (hs : {t} ∈ F) (hp : IsPacking H P) (hc : P.card = 3)
    (ht : ∀ u ∈ P, HasPartner (F \ {{t}}) u) : False := by
  obtain ⟨L,hL,_,hle,he⟩ := partner_gain h3 (h.feasible.mono sdiff_subset) hp ht
  have hd : Disjoint (F \ {{t}}) {{t}} := disjoint_sdiff_self_left
  have hsub := singleton_subset_iff.mpr hs
  have heq := score_union hd
  rw [sdiff_union_of_subset hsub,score_single] at heq
  have hm := h.maximal hL
  have hlo := h.fewest hL (by omega)
  have hc' := card_union_of_disjoint hd
  rw [sdiff_union_of_subset hsub,card_singleton] at hc'
  omega

end Tuza
