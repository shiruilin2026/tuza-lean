import Tuza.Structured
import Tuza.ForceTarget

/-! # Dispensable incidences and the preliminary bound

This closes the structural hypotheses in the fair cut argument
of Section 3 for every finite simple graph.
-/
namespace Tuza
open Finset Sym2
namespace ColorPlan
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {s₀ i : S} {t₀ j : T}
    {p : S → Finset (Sym2 V)} {q : T → Finset (Sym2 V)}
    {κ f r d : S → Sym2 V} {ℓ g a e : T → Sym2 V}
    (A : C.Branch S s₀ p κ f r d) (Y : C.Branch T t₀ q ℓ g a e)
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (hw : p s₀ = q t₀) (hne : S ≠ T) (hi : i ≠ s₀) (hj : j ≠ t₀)

include A Y h hinj hw hne in
theorem Branch.incompatible : False := by
  obtain ⟨u,v,w,x,y,J,_,_,hk,hclass⟩ :=
    classify_conflicts h A.single Y.single hne A.trans Y.trans hw
  obtain ⟨m,hm,n,hn,hdis,hneq⟩ := admissible_pair h A.single Y.single hne A.trans Y.trans hw
  obtain ⟨b,hb,hdm,hen,_⟩ := A.force_target Y h hinj hw hne hm hn hk hdis hneq
  obtain ⟨hbo,hb2⟩ := mem_filter.mp hb
  obtain ⟨hbF,hbn⟩ := mem_sdiff.mp hbo
  have hb' : b ∈ books F := mem_filter.mpr ⟨hbF,hb2⟩
  have hd := A.common_target h.feasible hb hm hdm
  have he := Y.common_target h.feasible hb hn hen
  have hbad (i) (hi : i ≠ s₀) (j) (hj : j ≠ t₀) (hpage : ∃ t ∈ b, d i ∈ t ∧ e j ∈ t) :
      ¬Disjoint (p i) (q j) ∨ κ i = ℓ j := by
    by_cases ht : Disjoint (p i) (q j)
    · right
      by_contra hne'
      obtain ⟨c,hc,hdc,_,hh⟩ := A.force_target Y h hinj hw hne hi hj hk ht hne'
      have hcb := h.feasible.owner (mem_sdiff.mp (mem_filter.mp hc).1).1 hbF
        hdc (hd i hi).1
      subst c
      obtain ⟨t,ht,hdt,het⟩ := hpage
      exact hh t ht hdt het
    exact .inl ht
  obtain ⟨i,hi,j,hj,hpage,hux,huy⟩ := C.same_page_pair (u := u) (x := x) (y := y)
    h.feasible A.single Y.single hb' hd he
    (fun i hi m hm him => (A.paired i hi m hm him).1.ends)
    (fun j hj n hn hjn => (Y.paired j hj n hn hjn).1.ends)
    A.trans.1 Y.trans.1 (fun i hi j hj hpage =>
      hclass (i,j) (mem_clashingPairs.mpr ⟨⟨hi,hj⟩,hbad i hi j hj hpage⟩))
  have hz : C.zone b = support b := by rw [zone,ite_eq_right hbn]
  have hfg := (A.same_target Y h hinj hw hne i hi j hj b hb'
    (by rw [hz]; exact (hd i hi).1) (by rw [hz]; exact (he j hj).1)).2
  have ha := A.trans.2 i
  have hy := Y.trans.2 j
  have ha' := A.eq i
  have hy' := Y.eq j
  rw [hux] at ha ha'
  rw [huy] at hy hy'
  obtain ⟨hdis',hthrough⟩ := J.base_pair h.feasible ha hy ha' hy'
    (A.partner_base _ hi) (Y.partner_base _ hj) hfg
  have heq := (hbad i hi j hj hpage).resolve_left (not_not.mpr hdis')
  obtain ⟨hu,hu',_⟩ := hthrough heq
  exact A.shared_impossible Y h hinj hw hne hi hj hb (hd i hi).2 (he j hj).2
    hpage hdis' heq ⟨u,hu,hu'⟩

include h hinj in
/-- Lemma 3.2. A contact cannot be dispensable at two different singles. -/
theorem assign {W : Finset (Sym2 V)} (hs : {S} ∈ F) (ht : {T} ∈ F)
    (hds : C.Dispensable S W) (hdt : C.Dispensable T W) : S = T := by
  by_contra hne
  obtain ⟨hs',p,k,hp,s₀,hps⟩ := hds
  obtain ⟨ht',q,l,hq,t₀,hqt⟩ := hdt
  obtain ⟨f,r,d,A⟩ := C.branch_at h hs hp hinj s₀ (by rw [hps]; exact hs')
  obtain ⟨g,a,e,Y⟩ := C.branch_at h ht hq hinj t₀ (by rw [hqt]; exact ht')
  exact A.incompatible Y h hinj (hps.trans hqt.symm) hne

include h hinj in
theorem structural : C.Structural :=
  ⟨fun _ ht hc => C.all_contacts_meet h ht hc,
    fun _ hs _ _ hp => C.transversal_partner h hs hp hinj,
    fun _ _ _ _ _ hs ht => assign h hinj hs ht⟩

end ColorPlan

open Components

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Price of the preliminary cover with all initial releases. -/
theorem NormalBlocks.preliminary {G : SimpleGraph V} {O B : GroupFamily (Sym2 V)}
    (N : NormalBlocks G O B) :
    2 * coveringNumber G + (supplement G (B ∪ O)).card ≤
      5 * (B ∪ O).card + (books (B ∪ O)).card ∧
    5 * coveringNumber G + 7 * deficit (triangles G) + (supplement G (B ∪ O)).card ≤
      13 * packingNumber G := by
  by_cases ht : (triangles G).Nonempty
  · obtain ⟨t,ht⟩ := ht
    obtain ⟨v,_⟩ := (mem_triangles G).mp ht
    obtain ⟨X⟩ := N.sources
    obtain ⟨C,hb,hm,hr⟩ := N.coloring_for X ⟨v⟩
    have hst := ColorPlan.structural N.optimal (C.distinct_of_sources N.optimal.feasible X hr)
    have hcount := (congrArg card hr).trans (card_image_of_injOn X.inj)
    exact ⟨N.fair_cut C hb hm hcount hst,N.fair_six C hb hm hcount hst⟩
  have hD := N.optimal.feasible.supplement_card
  have hcard := N.optimal.feasible.card_le_nu (triangles_triple G)
  have hbook := card_le_card (show books (B ∪ O) ⊆ B ∪ O from filter_subset _ _)
  have hcut := N.optimal.deterministic_six
  rw [deficit_eq N.optimal]
  unfold packingNumber coveringNumber at *
  have hz : nu (triangles G) = 0 := by
    obtain ⟨P,hP,hp⟩ := exists_packing (triangles G)
    rw [← hp]
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t ht' => ht ⟨t,hP.1 ht'⟩)
  omega

/-- The preliminary cut, with its packing deficit term. -/
theorem thirteen_fifths_deficit (G : SimpleGraph V) :
    5 * coveringNumber G + 7 * deficit (triangles G) ≤ 13 * packingNumber G := by
  apply fair_cut_reduction G
  intro O B N X C _ _ hr
  exact ColorPlan.structural N.optimal (C.distinct_of_sources N.optimal.feasible X hr)

/-- The unconditional 13/5 bound for finite simple graphs. -/
theorem thirteen_fifths (G : SimpleGraph V) :
    5 * coveringNumber G ≤ 13 * packingNumber G :=
  (Nat.le_add_right _ _).trans (thirteen_fifths_deficit G)

end Tuza
