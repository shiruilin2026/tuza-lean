import Tuza.TwoRequests

/-!
# A base contact beside an ordinary choice (§4.2)

The two contacts and the choice replace the original single and a
partner single. The source book rotates onto its closing. Any spoke
supplied by this source is paid for in the rotation, leaving only the
requests outside its support to be charged to the remaining groups.
-/

namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {b i j : PageGroup (Sym2 V)}
    {S P T U R : Finset (Sym2 V)} {d f e e' e'' w r z g₁ g₂ : Sym2 V}

/-- If the rotating source supplies at most one of the two spokes,
its retained score exceeds the number of external requests. -/
theorem ValidGroup.turn_two (hv : ValidGroup (triangles G) b) (hc : b.card = 2)
    (hd : d ∈ closings G b) (hd₁ : d ≠ g₁) (hd₂ : d ≠ g₂)
    (hn : ¬ (g₁ ∈ support b ∧ g₂ ∈ support b)) :
    ∃ k, ValidGroup (triangles G) k ∧ support k ⊆ insert d (support b) ∧
      Disjoint (support k) (fixedEdges b) ∧ g₁ ∉ support k ∧ g₂ ∉ support k ∧
      ({d,g₁,g₂} \ support b).card < score {k} := by
  obtain ⟨a,c,hac,hout⟩ : ∃ a c, ({g₁,g₂} : Finset (Sym2 V)) = {a,c} ∧ c ∉ support b := by
    by_cases h₂ : g₂ ∈ support b
    · exact ⟨g₂,g₁,pair_comm _ _,fun h₁ => hn ⟨h₁,h₂⟩⟩
    · exact ⟨g₁,g₂,rfl,h₂⟩
  have hda : d ∉ ({a,c} : Finset (Sym2 V)) := by rw [← hac]; simp [hd₁,hd₂]
  obtain ⟨k,hk,hsub,hfix,ha,hsc⟩ :=
    hv.turn_past hc hd (show d ≠ a from fun heq => hda (by simp [heq]))
  have hck : c ∉ support k := fun hm =>
    hda (by rw [(mem_insert.mp (hsub hm)).resolve_right hout]; simp)
  have hdis : Disjoint {g₁,g₂} (support k) := by
    rw [hac,disjoint_insert_left,disjoint_singleton_left]
    exact ⟨ha,hck⟩
  rw [disjoint_insert_left,disjoint_singleton_left] at hdis
  refine ⟨k,hk,hsub,hfix,hdis.1,hdis.2,?_⟩
  rw [hac]
  by_cases hab : a ∈ support b
  · rw [ite_eq_left hab] at hsc
    have hx : {d,a,c} \ support b ⊆ ({d,c} : Finset (Sym2 V)) := by
      intro t ht
      simp only [mem_sdiff,mem_insert,mem_singleton] at ht ⊢
      grind only
    exact lt_of_le_of_lt ((card_le_card hx).trans card_le_two) (by omega)
  · rw [ite_eq_right hab] at hsc
    have hle : ({d,a,c} : Finset (Sym2 V)).card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
    exact lt_of_le_of_lt ((card_le_card sdiff_subset).trans hle) (by omega)

variable (h : IsOptimal (triangles G) F) (hs : {S} ∈ F) (hp : {P} ∈ F) (hne : S ≠ P)
    (hb : b ∈ books F) (hf : f ∈ fixedEdges b) (hd : d ∈ closings G b)
    (ht : T ∈ triangles G) (hu : U ∈ triangles G) (hR : R ∈ triangles G)
    (htu : Disjoint T U) (htr : Disjoint T R) (hur : Disjoint U R)
    (hT : T = {e,f,r}) (hU : U = {e',w,z}) (hR' : R = {e'',g₁,g₂})
    (he : e ∈ S) (he' : e' ∈ S) (he'' : e'' ∈ S) (hw : w ∈ P)
    (hr : r ∉ occupied F) (hz : z ∉ occupied F)
    (hdT : d ∉ T) (hdU : d ∉ U) (hdR : d ∉ R)
    (hi : i ∈ books F) (hj : j ∈ books F) (hij : i ≠ j)
    (hg₁ : g₁ ∈ support i) (hg₂ : g₂ ∈ support j)

include h hs hp hne hb hf hd ht hu hR htu htr hur hT hU hR' he he' he'' hw hr hz hdT hdU hdR
  hi hj hij hg₁ hg₂

/-- With the closing off the partner single, a group outside the
replacement must block simultaneous avoidance of the three requests. -/
theorem IsOptimal.rigid_blocked_rest (hdP : d ∉ P) :
    ¬ Avoidable (F \ {{S},{P},b}) {d,g₁,g₂} := by
  intro hav
  have h3 := triangles_triple G
  obtain ⟨hbF,hbc⟩ := mem_filter.mp hb
  have hsb : {S} ≠ b := by rintro rfl; simp at hbc
  have hpb : {P} ≠ b := by rintro rfl; simp at hbc
  have hsp : {S} ≠ ({P} : PageGroup (Sym2 V)) := by simpa using hne
  have ds : Disjoint S (support b) := by
    simpa using (show Disjoint (support {S}) (support b) from h.feasible.disjoint hs hbF hsb)
  have dsp : Disjoint S P := by
    simpa using (show Disjoint (support {S}) (support {P}) from h.feasible.disjoint hs hp hsp)
  have dp {a : PageGroup (Sym2 V)} (ha : a ∈ books F) : Disjoint P (support a) := by
    obtain ⟨ha,hc⟩ := mem_filter.mp ha
    rw [← support_singleton P]
    exact h.feasible.disjoint hp ha (by rintro rfl; simp at hc)
  have dpO := IsFeasible.single_sub hp
  have dtp : Disjoint T P := by
    rw [hT,disjoint_insert_left,disjoint_insert_left,disjoint_singleton_left]
    exact ⟨disjoint_left.mp dsp he,disjoint_right.mp (dp hb) (fixed_subset _ hf),
      fun hm => hr (dpO hm)⟩
  have drp : Disjoint R P := by
    rw [hR',disjoint_insert_left,disjoint_insert_left,disjoint_singleton_left]
    exact ⟨disjoint_left.mp dsp he'',disjoint_right.mp (dp hi) hg₁,disjoint_right.mp (dp hj) hg₂⟩
  have hup : U ∩ P = {w} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨by simp [hU],hw⟩,?_⟩
    intro a ha
    obtain ⟨ha,hap⟩ := mem_inter.mp ha
    rw [hU,mem_insert,mem_insert,mem_singleton] at ha
    exact (ha.resolve_left fun hh => disjoint_left.mp dsp he' (hh ▸ hap)).resolve_right
      fun hh => hz (dpO (hh ▸ hap))
  have hn : ¬ (g₁ ∈ support b ∧ g₂ ∈ support b) := fun hm => hij
    ((h.feasible.owner (mem_filter.mp hi).1 hbF hg₁ hm.1).trans
      (h.feasible.owner hbF (mem_filter.mp hj).1 hm.2 hg₂))
  have hd₁ : d ≠ g₁ := fun heq => hdR (by simp [hR',heq])
  have hd₂ : d ≠ g₂ := fun heq => hdR (by simp [hR',heq])
  obtain ⟨k,hk,hsub,hfix,hg₁k,hg₂k,hsc⟩ :=
    (h.feasible.valid _ hbF).turn_two hbc hd hd₁ hd₂ hn
  have outside {a} (ha : a ∈ support k) (had : a ≠ d) : a ∈ support b :=
    (mem_insert.mp (hsub ha)).resolve_left had
  have dpk : Disjoint P (support k) := disjoint_left.mpr fun _ ha hak =>
    disjoint_left.mp (dp hb) ha (outside hak (ne_of_mem_of_not_mem ha hdP))
  have dtk : Disjoint T (support k) := by
    refine disjoint_left.mpr fun a ha hak => ?_
    have hab := outside hak (ne_of_mem_of_not_mem ha hdT)
    rw [hT,mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact disjoint_left.mp ds he hab
    · exact disjoint_left.mp hfix hak hf
    · exact hr (support_subset_occupied hbF hab)
  have duk : Disjoint U (support k) := by
    refine disjoint_left.mpr fun a ha hak => ?_
    have hab := outside hak (ne_of_mem_of_not_mem ha hdU)
    rw [hU,mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact disjoint_left.mp ds he' hab
    · exact disjoint_left.mp dpk hw hak
    · exact hz (support_subset_occupied hbF hab)
  have drk : Disjoint R (support k) := by
    refine disjoint_left.mpr fun a ha hak => ?_
    have hab := outside hak (ne_of_mem_of_not_mem ha hdR)
    rw [hR',mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact disjoint_left.mp ds he'' hab
    · contradiction
    · contradiction
  have hvT : ValidGroup (triangles G) {T} := .inl ⟨T,ht,rfl⟩
  have hvR : ValidGroup (triangles G) {R} := .inl ⟨R,hR,rfl⟩
  obtain ⟨hnu,hvU⟩ := single_book hu ((h.feasible.valid _ hp).subset (mem_singleton_self _))
    h3 (by rw [hup,card_singleton])
  obtain ⟨h₁,hsc₁⟩ := hvT.feasible.paste_score h3 hvR.feasible (by simpa using htr)
  obtain ⟨h₂,hsc₂⟩ := h₁.paste_score h3 hvU.feasible (by
    rw [occupied_union]
    simpa using disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨htu,dtp⟩,disjoint_union_right.mpr ⟨hur.symm,drp⟩⟩)
  obtain ⟨h₃,hsc₃⟩ := h₂.paste_score h3 hk.feasible (by
    rw [occupied_union,occupied_union]
    simpa using disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨dtk,drk⟩,disjoint_union_left.mpr ⟨duk,dpk⟩⟩)
  let D : GroupFamily (Sym2 V) := {{S},{P},b}
  have hD : D ⊆ F := insert_subset hs (insert_subset hp (singleton_subset_iff.mpr hbF))
  have hscore : score D = 10 := by
    have eq : D = {{S}} ∪ ({{P}} ∪ {b}) := by rw [singleton_union,singleton_union]
    rw [eq,score_union (disjoint_singleton_left.mpr (by simp [hsp,hsb])),
      score_union (disjoint_singleton_left.mpr (by simpa using hpb)),score_single,
      score_single,score_unit,ite_eq_left hbc]
  have hrest := h.feasible.disjoint_parts hD
  have hbs : support b ⊆ occupied D := support_subset_occupied (by simp [D])
  have hss : S ⊆ occupied D := IsFeasible.single_sub (by simp [D])
  have hps : P ⊆ occupied D := IsFeasible.single_sub (by simp [D])
  let X := {d,g₁,g₂} \ support b
  have hav' : Avoidable (F \ D) X := by
    intro l hl
    obtain ⟨v,hv,hv'⟩ := hav l hl
    exact ⟨v,hv,hv'.mono_left sdiff_subset⟩
  have hcost := h.exchange_avoidable h3 hD h₃ hav' (by
    intro a ha hao
    have hn : a ∉ occupied D := disjoint_right.mp hrest hao
    have hao' := in_old_support hao
    refine mem_sdiff.mpr ⟨?_,fun hm => hn (hbs hm)⟩
    simp only [occupied_union,occupied_singleton,support_singleton,support_pair,
      mem_union] at ha
    rcases ha with ((ha|ha)|(ha|ha))|ha
    · rw [hT,mem_insert,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl
      · exact False.elim (hn (hss he))
      · exact False.elim (hn (hbs (fixed_subset _ hf)))
      · contradiction
    · rw [hR',mem_insert] at ha
      exact mem_insert_of_mem (ha.resolve_left fun hh => hn (hss (hh.symm ▸ he'')))
    · rw [hU,mem_insert,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl
      · exact False.elim (hn (hss he'))
      · exact False.elim (hn (hps hw))
      · contradiction
    · exact False.elim (hn (hps ha))
    · exact mem_insert.mpr (.inl ((mem_insert.mp (hsub ha)).resolve_right fun hm => hn (hbs hm))))
  rw [hsc₃,hsc₂,hsc₁,score_single,score_single,score_book hnu,hscore] at hcost
  change X.card < score {k} at hsc
  omega

/-- The closing and the two spokes cannot all be avoided. The spokes
need only be owned by distinct books. -/
theorem IsOptimal.rigid_blocked : ¬ Avoidable F {d,g₁,g₂} := by
  intro hav
  have hdP : d ∉ P := by
    obtain ⟨v,hv,hdis⟩ := hav _ hp
    obtain rfl := mem_singleton.mp hv
    exact disjoint_left.mp hdis (mem_insert_self _ _)
  exact h.rigid_blocked_rest hs hp hne hb hf hd ht hu hR htu htr hur hT hU hR' he he' he'' hw
    hr hz hdT hdU hdR hi hj hij hg₁ hg₂ hdP (fun l hl => hav l (mem_sdiff.mp hl).1)

end Tuza
