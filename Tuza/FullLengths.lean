import Tuza.FanGap
import Tuza.ListBounds

/-! # Counting contacts by their tips (§4.3 and §5)

Full lists count triangles. In particular, two marked witnesses can have
distinct tips even when the marks come from the same block.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} (C : ColorPlan G F) {S T : Finset (Sym2 V)}
    {a b x u : V} {e f g r : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (hs : {S} ∈ F) (he : e ∈ S) (hf : f ∈ S) (hef : e ≠ f)

noncomputable def fullTriangles (e : Sym2 V) : Finset (Finset (Sym2 V)) := by
  classical
  exact (triangles G).filter fun T => ∃ f ∈ C.blue, ∃ r, C.Red r ∧ T = {e,f,r}

noncomputable def basicTips (a x : V) : Finset V := by
  classical
  exact univ.filter (C.HasBasicTip a x)

noncomputable def fullTips (a x : V) : Finset V := by
  classical
  exact univ.filter (C.FullTip a x)

@[simp] theorem mem_basicTips : u ∈ C.basicTips a x ↔ C.HasBasicTip a x u := by
  simp [basicTips]

@[simp] theorem mem_fullTips : u ∈ C.fullTips a x ↔ C.FullTip a x u := by
  simp [fullTips]

theorem mem_fullTriangles : T ∈ C.fullTriangles e ↔ T ∈ triangles G ∧
    ∃ f ∈ C.blue, ∃ r, C.Red r ∧ T = {e,f,r} := by
  classical
  exact mem_filter

theorem basic_tip_triangle :
    u ∈ C.basicTips a x ↔ tri a x u ∈ C.basicTriangles s(a, x) := by
  rw [mem_basicTips,mem_basicTriangles]
  constructor
  · rintro ⟨k,ht,hk,g,hg,heq⟩
    exact ⟨ht,g,hg,k,hk,heq⟩
  · rintro ⟨ht,g,hg,k,hk,heq⟩
    exact ⟨k,ht,hk,g,hg,heq⟩

theorem full_tip_triangle (h : IsFeasible (triangles G) F) :
    u ∈ C.fullTips a x ↔ tri a x u ∈ C.fullTriangles s(a, x) := by
  rw [mem_fullTips,mem_fullTriangles]
  constructor
  · rintro (⟨k,ht,hk,g,hg,heq⟩|⟨r,hr,ht,_,g,hg,heq⟩|⟨ht,g,d,r,⟨i,hi,hgi,_⟩,hr,heq⟩)
    · exact ⟨ht,g,C.nonbase_blue hg,k,.inl hk,heq⟩
    · exact ⟨ht,g,C.nonbase_blue hg,r,.inr hr,heq⟩
    · exact ⟨ht,g,C.released_blue h hi (fixed_subset _ hgi),r,hr,heq⟩
  · rintro ⟨ht,g,hg,r,hr,heq⟩
    by_cases hb : g ∈ bases (F \ C.B)
    · obtain ⟨i,hi,hgi⟩ := mem_biUnion.mp hb
      have hrel := C.released_base hi hg hgi
      obtain ⟨d,hd,_⟩ := C.input _ hrel
      exact .inr (.inr ⟨ht,g,d,r,⟨i,hrel,hgi,hd⟩,hr,heq⟩)
    have hn := mem_sdiff.mpr ⟨(mem_sdiff.mp hg).1,hb⟩
    rcases hr with hr|hr
    · exact .inl ⟨r,ht,hr,g,hn,heq⟩
    · exact .inr (.inl ⟨r,hr,ht,C.tag_of_red (.inr hr),g,hn,heq⟩)

private theorem count_tips {p : Finset V} {A : Finset (Finset (Sym2 V))}
    (hT : ∀ T ∈ A, T ∈ triangles G ∧ s(a, x) ∈ T)
    (hu : ∀ u, u ∈ p ↔ tri a x u ∈ A) :
    p.card = A.card := by
  refine card_bij (fun u _ => tri a x u) (fun u h => (hu u).mp h) ?_ ?_
  · intro u h v _ heq
    exact tri_tip_inj (hT _ ((hu u).mp h)).1 heq
  · intro T ht
    obtain ⟨htri,he⟩ := hT T ht
    obtain ⟨l,m,n,_,_,_,heq⟩ := (mem_triangles G).mp htri
    obtain ⟨u,hu'⟩ := page_form (heq ▸ he : s(a, x) ∈ tri l m n)
    have htu := heq.trans hu'
    exact ⟨u,(hu u).mpr (htu ▸ ht),htu.symm⟩

theorem card_basicTips (a x : V) :
    (C.basicTips a x).card = (C.basicTriangles s(a, x)).card := by
  refine count_tips (G := G) ?_ (fun _ => C.basic_tip_triangle)
  intro T ht
  obtain ⟨ht,g,_,k,_,rfl⟩ := C.mem_basicTriangles.mp ht
  exact ⟨ht,by simp⟩

theorem card_fullTips (h : IsFeasible (triangles G) F) (a x : V) :
    (C.fullTips a x).card = (C.fullTriangles s(a, x)).card := by
  refine count_tips (G := G) ?_ (fun _ => C.full_tip_triangle h)
  intro T ht
  obtain ⟨ht,g,_,k,_,rfl⟩ := C.mem_fullTriangles.mp ht
  exact ⟨ht,by simp⟩

theorem basic_tips_two (hc : 2 ≤ (C.basicTriangles s(a, x)).card) :
    Two (C.HasBasicTip a x) := by
  rw [← C.card_basicTips] at hc
  simpa only [Two,one_lt_card_iff,mem_basicTips] using
    (show 1 < (C.basicTips a x).card from hc)

theorem basic_tips_three (hc : 3 ≤ (C.basicTriangles s(a, x)).card) :
    Three (C.HasBasicTip a x) := by
  rw [← C.card_basicTips] at hc
  simpa only [Three,two_lt_card_iff,mem_basicTips] using
    (show 2 < (C.basicTips a x).card from hc)

theorem basic_tips_fixed (hc : (C.basicTriangles s(a, x)).card = 1) :
    ∃ u, FixedTip (C.HasBasicTip a x) u := by
  rw [← C.card_basicTips] at hc
  obtain ⟨u,hu⟩ := card_eq_one.mp hc
  exact ⟨u,fun v => by rw [← C.mem_basicTips,hu,mem_singleton]⟩

include h hs he in
theorem three_base_iff : Three (C.BaseKey e) ↔ 3 ≤ (C.baseTriangles e).card := by
  rw [← C.card_baseKeys h hs he]
  change Three (C.BaseKey e) ↔ 2 < (C.baseKeys e).card
  simp only [Three,two_lt_card_iff,mem_baseKeys]

include h hinj hs he hf hef in
/-- With three base contacts on one demand there is no base contact
on the other. A fourth class can coincide with at most one of the three,
and can be paired with at most one. -/
theorem three_base_exclusion (ht : Three (C.BaseKey e)) : ¬ ∃ k, C.BaseKey f k := by
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := ht
  rintro ⟨l,hl⟩
  have h₁ := C.base_pair_limit h hinj hs hf he hef.symm hl hi hj hij
  have h₂ := C.base_pair_limit h hinj hs hf he hef.symm hl hi hk hik
  have h₃ := C.base_pair_limit h hinj hs hf he hef.symm hl hj hk hjk
  grind only

include h hs he hf hef in
/-- Even two base classes suffice to exclude an ordinary spoke partner
on the other demand. -/
theorem two_base_no_spoke (ht : Two (C.BaseKey e)) (hu : {f,g,r} ∈ triangles G)
    (hg : g ∈ occupied (F \ C.B) \ core (F \ C.B)) (hr : C.Red r) : False := by
  obtain ⟨i,j,⟨p,d,s,hp,hsi,hs',ht⟩,⟨q,a,t,hq,htj,ht',hv⟩,hne⟩ := ht
  obtain ⟨k,hk⟩ := C.tag_of_red hr
  obtain ⟨hgo,hgn⟩ := mem_sdiff.mp hg
  exact hne ((C.base_spoke_class h hs he hf hef ht hu rfl rfl hp hs' hsi hk hgo hgn).trans
    (C.base_spoke_class h hs he hf hef hv hu rfl rfl hq ht' htj hk hgo hgn).symm)

include h hinj hs he in
/-- The shared-tip medium case has two marked reserve tips. -/
theorem medium_marked_tips (hf : s(b, x) ∈ S) (hne : e ≠ s(b, x))
    (ht : Three (C.BaseKey e)) (hb : (C.basicTriangles s(b, x)).card = 2)
    (hl : 4 ≤ (C.fullTriangles s(b, x)).card) : Two (C.HasMarkedTip b x) := by
  have hn := C.three_base_exclusion h hinj hs he hf hne ht
  rw [← C.card_fullTips h.feasible] at hl
  rw [← C.card_basicTips] at hb
  have hc := le_card_sdiff (C.basicTips b x) (C.fullTips b x)
  have hgt : 1 < (C.fullTips b x \ C.basicTips b x).card := by omega
  have aux (u) (hu : u ∈ C.fullTips b x \ C.basicTips b x) : C.HasMarkedTip b x u := by
    obtain ⟨hu,hu'⟩ := mem_sdiff.mp hu
    rcases C.mem_fullTips.mp hu with h₀|h₀|⟨ht,g,d,r,hg,hr,heq⟩
    · exact False.elim (hu' (C.mem_basicTips.mpr h₀))
    · exact h₀
    · obtain ⟨k,hk⟩ := C.tag_of_red hr
      exact False.elim (hn ⟨k,g,d,r,hg,hk,hr,heq ▸ ht⟩)
  obtain ⟨u,v,hu,hv,hne⟩ := one_lt_card_iff.mp hgt
  exact ⟨u,v,aux u hu,aux v hv,hne⟩

end Tuza.ColorPlan
