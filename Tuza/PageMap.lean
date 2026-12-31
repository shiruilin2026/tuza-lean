import Tuza.DoublePages

/-!
# A directed map on the active pages

A page points to two opposed spokes. Each residual triangle is required to
follow this rule cyclically. We count incidences with the two active spokes
of each hard page. This proves that each spoke has a unique predecessor,
without introducing a separate type for the two ends of a book's base.
-/

namespace Tuza
open Finset

variable {E : Type*} [DecidableEq E] {H : Finset (Finset E)} {F R : GroupFamily E}
  {t u w x y z : Finset E} {g : PageGroup E} {e f : E}

def pagesInUse (T : Finset (Finset E)) (F : GroupFamily E) : Finset (Finset E) :=
  (touched F (T.biUnion id)).biUnion id

/-- The page of the spoke entering the tip prescribes the following spoke. -/
def Follows (P : Finset (Finset E)) (d : Finset E → Finset E) (e f : E) : Prop :=
  ∃ w ∈ P, e ∈ w ∧ f ∈ d w

structure PageMap (H : Finset (Finset E)) (F R : GroupFamily E) where
  opt : IsOptimal H F
  triples : TripleSystem H
  sub : R ⊆ F
  hard : ∀ w ∈ pagesInUse (residual H F R) F, HardPage (residual H F R) w
  dest : Finset E → Finset E
  pair : ∀ w ∈ pagesInUse (residual H F R) F,
    ∃ e f, e ≠ f ∧ dest w = {e,f} ∧ Opposed F e f
  turn : ∀ u ∈ residual H F R, ∀ e ∈ u, ∃ f g, u = {e,f,g} ∧
    Follows (pagesInUse (residual H F R) F) dest e f ∧
    Follows (pagesInUse (residual H F R) F) dest f g ∧
    Follows (pagesInUse (residual H F R) F) dest g e

namespace PageMap

variable (D : PageMap H F R)
local notation "T" => residual H F R
local notation "P" => pagesInUse (residual H F R) F
local notation "U" => Finset.biUnion (residual H F R) id

include D in
theorem used_book (hg : g ∈ touched F U) : g ∈ books F := by
  obtain ⟨hgF,hd⟩ := mem_filter.mp hg
  obtain ⟨a,ha,hag⟩ := not_disjoint_iff.mp hd
  obtain ⟨u,hu,hau⟩ := mem_biUnion.mp ha
  obtain ⟨hm,hm',_⟩ := mem_residual.mp hu
  exact (D.opt.avoidable_structure D.triples hm hm').2.1
    (mem_filter.mpr ⟨hgF,not_disjoint_iff.mpr ⟨a,hau,hag⟩⟩)

include D in
theorem unique_page (hx : x ∈ P) (hy : y ∈ P) (he : e ∈ U) (hxe : e ∈ x)
    (hye : e ∈ y) : x = y := by
  obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,hyj⟩ := mem_biUnion.mp hy
  have hiF := (mem_filter.mp hi).1
  obtain rfl := D.opt.feasible.owner hiF (mem_filter.mp hj).1
    (subset_support hxi hxe) (subset_support hyj hye)
  by_contra hne
  have hpair : i = {x,y} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset hxi (singleton_subset_iff.mpr hyj)) ?_
    rw [(mem_filter.mp (D.used_book hi)).2, card_pair hne]
  obtain ⟨u,hu,heu⟩ := mem_biUnion.mp he
  obtain ⟨v,hv,hd⟩ := (mem_residual.mp hu).2.1 _ hiF
  rw [hpair,mem_insert,mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact disjoint_left.mp hd heu hxe
  · exact disjoint_left.mp hd heu hye

include D in
theorem active_card (hx : x ∈ P) : (activeSpokes T F x).card = 2 := by
  obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
  have hle := (D.opt.feasible.active_size D.triples (mem_filter.mp hi).1 hxi T).1
  have hn : ¬(activeSpokes T F x).card ≤ 1 :=
    fun h => D.hard x hx ⟨_,h,activeSpokes_covers H F R x⟩
  omega

include D in
theorem active_count : (U).card = (P).card * 2 := by
  have hd : (P : Set (Finset E)).PairwiseDisjoint (activeSpokes T F) := by
    intro x hx y hy hne
    apply disjoint_left.mpr
    intro a hax hay
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hax
    exact hne (D.unique_page hx hy h₂ (mem_sdiff.mp h₁).1
      (mem_sdiff.mp (mem_inter.mp hay).1).1)
  have hu : U = (P).biUnion (activeSpokes T F) := by
    ext a
    constructor
    · intro ha
      obtain ⟨u,hu,hau⟩ := mem_biUnion.mp ha
      obtain ⟨i,hi,hai⟩ := mem_biUnion.mp ((mem_residual.mp hu).2.2 hau)
      obtain ⟨x,hx,hax⟩ := mem_biUnion.mp hai
      have hp : i ∈ touched F U :=
        mem_filter.mpr ⟨D.sub hi,not_disjoint_iff.mpr ⟨a,ha,hai⟩⟩
      have hnc := disjoint_left.mp (mem_residual.mp hu).2.1.disjoint_core hau
      exact mem_biUnion.mpr ⟨x,mem_biUnion.mpr ⟨i,hp,hx⟩,
        mem_inter.mpr ⟨mem_sdiff.mpr ⟨hax,hnc⟩,ha⟩⟩
    · intro ha
      obtain ⟨_,_,ha⟩ := mem_biUnion.mp ha
      exact (mem_inter.mp ha).2
  conv_lhs => rw [hu,card_biUnion hd]
  exact sum_const_nat (fun x hx => D.active_card hx)

/-- Projection onto the spoke gives a bijection from outgoing incidences to active spokes. -/
theorem projection :
    ((P).sigma D.dest).image Sigma.snd = U ∧
    Set.InjOn (Sigma.snd : (_ : Finset E) × E → E) ↑((P).sigma D.dest) := by
  have hs : U ⊆ ((P).sigma D.dest).image Sigma.snd := by
    intro a ha
    obtain ⟨u,hu,hau⟩ := mem_biUnion.mp ha
    obtain ⟨_,_,_,_,_,w,hw,_,ha'⟩ := D.turn u hu a hau
    exact mem_image.mpr ⟨⟨w,a⟩,mem_sigma.mpr ⟨hw,ha'⟩,rfl⟩
  have hc : ((P).sigma D.dest).card = (U).card := by
    rw [card_sigma,D.active_count]
    refine sum_const_nat fun w hw => ?_
    obtain ⟨a,b,hne,heq,_⟩ := D.pair w hw
    rw [heq,card_pair hne]
  have heq := eq_of_subset_of_card_le hs (card_image_le.trans hc.le)
  exact ⟨heq.symm,card_image_iff.mp (heq.symm ▸ hc.symm)⟩

theorem pred_unique (hw : w ∈ P) (hz : z ∈ P) (hew : e ∈ D.dest w) (hez : e ∈ D.dest z) :
    w = z := by
  have heq : (⟨w,e⟩ : (_ : Finset E) × E) = ⟨z,e⟩ :=
    D.projection.2 (mem_sigma.mpr ⟨hw,hew⟩) (mem_sigma.mpr ⟨hz,hez⟩) rfl
  exact congrArg Sigma.fst heq

theorem dest_active (hw : w ∈ P) (he : e ∈ D.dest w) : e ∈ U := by
  rw [← D.projection.1]
  exact mem_image.mpr ⟨⟨w,e⟩,mem_sigma.mpr ⟨hw,he⟩,rfl⟩

/-- A directed arc is labeled by the spoke at its target. -/
def Step (w x : Finset E) : Prop := w ∈ P ∧ x ∈ P ∧ (D.dest w ∩ x).Nonempty

theorem incidence (h : D.Step w x) (hg : g ∈ touched F U) (hx : x ∈ g) :
    D.dest w ⊆ support g ∧ ∀ y ∈ g, D.Step w y := by
  obtain ⟨hw,_,a,ha⟩ := h
  obtain ⟨e,f,_,heq,i,hi,hei,hfi,hall⟩ := D.pair _ hw
  obtain ⟨had,hax⟩ := mem_inter.mp ha
  have hai : a ∈ support i := by
    rw [heq,mem_insert,mem_singleton] at had
    rcases had with rfl | rfl
    · exact hei
    · exact hfi
  obtain rfl := D.opt.feasible.owner (mem_filter.mp hg).1 hi (subset_support hx hax) hai
  refine ⟨by rw [heq]; exact insert_subset hei (singleton_subset_iff.mpr hfi), ?_⟩
  intro y hy
  refine ⟨hw,mem_biUnion.mpr ⟨g,hg,hy⟩,?_⟩
  rcases hall y hy with hey | hfy
  · exact ⟨e,mem_inter.mpr ⟨by simp [heq],hey⟩⟩
  · exact ⟨f,mem_inter.mpr ⟨by simp [heq],hfy⟩⟩

theorem target_book (h : D.Step w x) (hg : g ∈ touched F U) (hx : x ∈ g)
    (h' : D.Step w y) : y ∈ g := by
  obtain ⟨i,hi,hyi⟩ := mem_biUnion.mp h'.2.1
  obtain ⟨a,ha⟩ := h'.2.2
  obtain ⟨had,hay⟩ := mem_inter.mp ha
  obtain rfl := D.opt.feasible.owner (mem_filter.mp hg).1 (mem_filter.mp hi).1
    ((D.incidence h hg hx).1 had) (subset_support hyi hay)
  exact hyi

/-- There can only be one label on any directed arc. The other spoke
pointed to by its tail lies on the opposite page. -/
theorem unique_label (h : D.Step w x) (he : e ∈ D.dest w ∩ x) (hf : f ∈ D.dest w ∩ x) :
    e = f := by
  obtain ⟨g,hg,hx⟩ := mem_biUnion.mp h.2.1
  obtain ⟨hed,hex⟩ := mem_inter.mp he
  obtain ⟨hfd,hfx⟩ := mem_inter.mp hf
  obtain ⟨u,hu,heu⟩ := mem_biUnion.mp (D.dest_active h.1 hed)
  obtain ⟨y,hy,hdy⟩ := (mem_residual.mp hu).2.1 g (mem_filter.mp hg).1
  have hne : x ≠ y := fun heq => disjoint_left.mp hdy heu (heq ▸ hex)
  have hwy := (D.incidence h hg hx).2 y hy
  obtain ⟨a,ha⟩ := hwy.2.2
  obtain ⟨had,hay⟩ := mem_inter.mp ha
  have ha' : a ∉ x := fun hax =>
    hne (D.unique_page h.2.1 hwy.2.1 (D.dest_active h.1 had) hax hay)
  have hc : ((D.dest w).erase a).card ≤ 1 := by
    obtain ⟨b,c,hbc,heq,_⟩ := D.pair w h.1
    rw [card_erase_of_mem had,heq,card_pair hbc]
  exact card_le_one.mp hc e (mem_erase.mpr ⟨fun hh => ha' (hh ▸ hex),hed⟩)
    f (mem_erase.mpr ⟨fun hh => ha' (hh ▸ hfx),hfd⟩)

noncomputable def label (d : E) (w x : Finset E) : E := by
  classical
  exact if h : D.Step w x then h.2.2.choose else d

theorem label_mem (d : E) (h : D.Step w x) : D.label d w x ∈ D.dest w ∩ x := by
  classical
  rw [label,dite_eq_left h]
  exact h.2.2.choose_spec

theorem label_eq (d : E) (h : D.Step w x) (hew : e ∈ D.dest w) (hex : e ∈ x) :
    D.label d w x = e :=
  D.unique_label h (D.label_mem d h) (mem_inter.mpr ⟨hew,hex⟩)

theorem label_active (d : E) (h : D.Step w x) : D.label d w x ∈ activeSpokes T F x := by
  obtain ⟨had,hax⟩ := mem_inter.mp (D.label_mem d h)
  have ha := D.dest_active h.1 had
  obtain ⟨u,hu,hau⟩ := mem_biUnion.mp ha
  have hnc := disjoint_left.mp (mem_residual.mp hu).2.1.disjoint_core hau
  exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hax,hnc⟩,ha⟩

/-- Given one predecessor of a page, all other predecessors coincide. -/
theorem second_pred (d : E) (h : D.Step w x) :
    ∃ b, ∀ z, D.Step z x → z = w ∨ z = b := by
  have ha := D.label_active d h
  have hc : ((activeSpokes T F x).erase (D.label d w x)).card = 1 := by
    rw [card_erase_of_mem ha,D.active_card h.2.1]
  obtain ⟨a,heq⟩ := card_eq_one.mp hc
  have hau := (mem_inter.mp (mem_erase.mp
    (show a ∈ (activeSpokes T F x).erase (D.label d w x) by simp [heq])).2).2
  rw [← D.projection.1] at hau
  obtain ⟨⟨b,c⟩,hb,rfl⟩ := mem_image.mp hau
  obtain ⟨hbp,hcb⟩ := mem_sigma.mp hb
  refine ⟨b,fun z hz => ?_⟩
  have hdz := (mem_inter.mp (D.label_mem d hz)).1
  by_cases hh : D.label d z x = D.label d w x
  · rw [hh] at hdz
    exact .inl (D.pred_unique hz.1 h.1 hdz (mem_inter.mp (D.label_mem d h)).1)
  · have ha' := mem_erase.mpr ⟨hh,D.label_active d hz⟩
    rw [heq,mem_singleton] at ha'
    rw [ha'] at hdz
    exact .inr (D.pred_unique hz.1 hbp hdz hcb)

/-- Lift a cyclically oriented triangle to three directed page incidences. -/
theorem cycle_at (d : E) (hu : u ∈ T) (he : e ∈ u) :
    ∃ w x y, D.Step w x ∧ D.Step x y ∧ D.Step y w ∧
      D.label d w x = e ∧ u = {D.label d w x,D.label d x y,D.label d y w} := by
  obtain ⟨f,g,heq,⟨x,hx,hex,hfx⟩,⟨y,hy,hfy,hgy⟩,⟨w,hw,hgw,hew⟩⟩ := D.turn _ hu _ he
  have hwx : D.Step w x := ⟨hw,hx,e,mem_inter.mpr ⟨hew,hex⟩⟩
  have hxy : D.Step x y := ⟨hx,hy,f,mem_inter.mpr ⟨hfx,hfy⟩⟩
  have hyw : D.Step y w := ⟨hy,hw,g,mem_inter.mpr ⟨hgy,hgw⟩⟩
  have hl := D.label_eq d hwx hew hex
  exact ⟨w,x,y,hwx,hxy,hyw,hl,by rw [hl,D.label_eq d hxy hfx hfy,D.label_eq d hyw hgy hgw,heq]⟩

theorem cycle (d : E) (hu : u ∈ T) (h : D.Step w x) (he : D.label d w x ∈ u) :
    ∃ y, D.Step x y ∧ D.Step y w ∧ u = {D.label d w x,D.label d x y,D.label d y w} := by
  obtain ⟨z,v,y,hzv,hvy,hyz,hl,heq⟩ := D.cycle_at d hu he
  have ha := D.label_mem d hzv
  rw [hl] at ha
  obtain ⟨hew,hex⟩ := mem_inter.mp (D.label_mem d h)
  obtain ⟨hez,hev⟩ := mem_inter.mp ha
  obtain rfl := D.pred_unique h.1 hzv.1 hew hez
  obtain rfl := D.unique_page h.2.1 hzv.2.1 (D.dest_active h.1 hew) hex hev
  exact ⟨y,hvy,hyz,heq⟩

include D in
theorem mate (hx : x ∈ P) : ∃ y, y ≠ x ∧ {x,y} ∈ touched F U := by
  obtain ⟨g,hg,hxg⟩ := mem_biUnion.mp hx
  obtain ⟨a,b,hne,hg'⟩ := card_eq_two.mp (mem_filter.mp (D.used_book hg)).2
  change x ∈ g at hxg
  rw [hg',mem_insert,mem_singleton] at hxg
  rcases hxg with rfl | rfl
  · exact ⟨b,hne.symm,hg' ▸ hg⟩
  · exact ⟨a,hne,by rw [pair_comm,← hg']; exact hg⟩

theorem visit (d : E) (a s : Fin 3 → Finset E)
    (hs : ∀ i, {a i,s i} ∈ touched F U)
    (hm : ∀ i, D.Step (a i) (a (nextPage i)) ∧
      t = {D.label d (a i) (a (nextPage i)),D.label d (a (nextPage i)) (a (prevPage i)),
        D.label d (a (prevPage i)) (a i)})
    (hu : u ∈ T) (hshare : ¬Disjoint (touched R u) (touched R t)) :
    ∃ i w x, (x = a i ∨ x = s i) ∧ D.Step w x ∧ D.label d w x ∈ u := by
  obtain ⟨g,hgu,hgt⟩ := not_disjoint_iff.mp hshare
  have hg := D.sub (mem_filter.mp hgu).1
  obtain ⟨e,he,heg⟩ := not_disjoint_iff.mp (mem_filter.mp hgt).2
  obtain ⟨f,hf,hfg⟩ := not_disjoint_iff.mp (mem_filter.mp hgu).2
  obtain ⟨w,x,_,hwx,_,_,hl,_⟩ := D.cycle_at d hu hf
  obtain ⟨i,hi⟩ : ∃ i, e = D.label d (a i) (a (nextPage i)) := by
    rw [(hm 0).2,mem_insert,mem_insert,mem_singleton] at he
    rcases he with he | he | he
    · exact ⟨0,he⟩
    · exact ⟨1,he⟩
    · exact ⟨2,he⟩
  have ha : e ∈ a (nextPage i) := hi ▸ (mem_inter.mp (D.label_mem d (hm i).1)).2
  have hpair := D.opt.feasible.owner hg (mem_filter.mp (hs (nextPage i))).1 heg
    (subset_support (mem_insert_self _ _) ha)
  obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hwx.2.1
  have hfx : f ∈ x := hl ▸ (mem_inter.mp (D.label_mem d hwx)).2
  obtain rfl := D.opt.feasible.owner hg (mem_filter.mp hj).1 hfg (subset_support hxj hfx)
  refine ⟨nextPage i,w,x,?_,hwx,hl ▸ hf⟩
  change x ∈ g at hxj
  rwa [hpair,mem_insert,mem_singleton] at hxj

include D in
/-- The cardinality argument and cyclic orientation provide every field
of the local directed frame, for any residual triangle. -/
theorem frame (ht : t ∈ T) : Nonempty (PageFrame T R t) := by
  obtain ⟨d,hd⟩ := card_pos.mp (by rw [D.triples _ (mem_residual.mp ht).1]; decide : 0 < t.card)
  obtain ⟨x,y,z,hxy,hyz,hzx,_,heq⟩ := D.cycle_at d ht hd
  let a : Fin 3 → Finset E := fun i => if i = 0 then x else if i = 1 then y else z
  have hm (i : Fin 3) : D.Step (a i) (a (nextPage i)) ∧
      t = {D.label d (a i) (a (nextPage i)),D.label d (a (nextPage i)) (a (prevPage i)),
        D.label d (a (prevPage i)) (a i)} := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · exact ⟨hxy,heq⟩
    · refine ⟨hyz,?_⟩
      change t = {D.label d y z,D.label d z x,D.label d x y}
      rw [heq]
      ext
      simp only [mem_insert,mem_singleton]
      tauto
    · refine ⟨hzx,?_⟩
      change t = {D.label d z x,D.label d x y,D.label d y z}
      rw [heq]
      ext
      simp only [mem_insert,mem_singleton]
      tauto
  have hprev (i : Fin 3) : D.Step (a (prevPage i)) (a i) := by
    simpa using (hm (prevPage i)).1
  choose s hne hs using fun i => D.mate (hm i).1.1
  choose b hb using fun i => D.second_pred d (hprev i)
  refine ⟨⟨a,s,b,D.label d,D.Step,hne,?_,?_,hm,fun _ hu => D.visit d a s hs hm hu,
    fun _ hu _ _ => D.cycle d hu⟩⟩
  · intro i w hw
    apply hb i w
    rcases hw with hw | hw
    · exact hw
    · exact (D.incidence hw (hs i) (by simp)).2 _ (by simp)
  · intro i w hw
    have ha := D.target_book (hm i).1 (hs (nextPage i)) (mem_insert_self _ _) hw
    rwa [mem_insert,mem_singleton] at ha

end PageMap
end Tuza
