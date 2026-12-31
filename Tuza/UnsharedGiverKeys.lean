import Tuza.SupplyDouble

/-! # Marked classes at a site with a dispensable basic contact -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {α x y z w u v : V}


open scoped Classical

namespace Giver

def Clean (C : ColorPlan G F) (e : Sym2 V) : Prop :=
  ∀ k, C.PlainKey e k → k ∉ extended G F

def tail (C : ColorPlan G F) (e : Sym2 V) : ℚ :=
  if Clean C e then if C.basicTriangles e = ∅ then 0 else 11 else 22

def head (C : ColorPlan G F) (e : Sym2 V) : ℚ :=
  if C.basicTriangles e = ∅ then 0 else 18

theorem tail_le (C : ColorPlan G F) (e : Sym2 V) : tail C e ≤ 22 := by
  unfold tail
  split_ifs <;> norm_num

theorem head_le (C : ColorPlan G F) (e : Sym2 V) : head C e ≤ 18 := by
  unfold head
  split <;> norm_num

theorem clean_le (hc : Clean C e) : tail C e ≤ 11 := by
  rw [tail,ite_eq_left hc]
  split <;> norm_num

theorem of_nonempty (he : C.basicTriangles e ≠ ∅) : ∃ k, C.BasicKey e k := by
  obtain ⟨T,ht⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨ht,a,ha,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht
  exact ⟨r,hr,a,ha,ht⟩

include h hi in
theorem off_classes (hs : {S} ∈ F) (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (ht : {e,p,r} ∈ triangles G) (hr : r ∉ extended G F)
    (hd : C.Dispensable S {e,p,r}) :
    ∃ a b, C.BaseKey f a ∧ C.BaseKey g b ∧ r ≠ a ∧ r ≠ b ∧ a ≠ b := by
  obtain ⟨H,P,κ,hP,i,hT⟩ := hd
  rw [←hT] at H
  obtain ⟨_,_,_,B⟩ := C.branch_at h hs hP hi i H
  have I := hP.2 i
  rw [hT] at I
  have hm := I.demand_mem
  rw [mem_insert,mem_insert,mem_singleton] at hm
  have hif : i.val = e := hm.resolve_right (by
    rintro (hp|hp)
    · exact C.tagged_partner_out h.feasible hs he ht (.inl ⟨hr,rfl⟩) (hp ▸ i.property)
    exact hr (mem_union_left _ (IsFeasible.single_sub hs (hp ▸ i.property))))
  let j : S := ⟨f,hf⟩
  let k : S := ⟨g,hg⟩
  have hij : i ≠ j := fun he => hef (hif.symm.trans (congrArg Subtype.val he))
  have hik : i ≠ k := fun he => heg (hif.symm.trans (congrArg Subtype.val he))
  have hri : r = κ i := C.tag_exterior hr (I.key_of_red h.feasible (by simp) (.inl hr))
  exact ⟨κ j,κ k,⟨_,_,_,B.calls j hij.symm,B.tag j,B.red j,B.eq j ▸ (hP.2 j).1⟩,
    ⟨_,_,_,B.calls k hik.symm,B.tag k,B.red k,B.eq k ▸ (hP.2 k).1⟩,
    fun h => hij (hP.1 (hri.symm.trans h)),fun h => hik (hP.1 (hri.symm.trans h)),
    fun h => hfg (congrArg Subtype.val (hP.1 h))⟩

variable (hs : {S} ∈ F) (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (B : C.BasicKey e r) (H : C.BaseKey f a) (J : C.BaseKey g b)
    (hra : r ≠ a) (hrb : r ≠ b) (hab : a ≠ b)
include h hs he hf hg hef heg hfg B H J hra hrb hab

omit H hra hab in
theorem short_distinct (F' : C.BasicKey f s) (hsr : s ≠ r) :
    tail C e + (tail C f + head C f) + (tail C g + head C g) ≤ 69 := by
  have fk (k) (P : C.PlainKey f k) (hk : k ≠ r) : k = b :=
    by_contra fun hn => C.no_list_triple h hs he hf hg hef heg hfg
      B.plain P (.inr J) hk.symm hrb hn
  have J' : C.BaseKey g s := (fk _ F'.plain hsr).symm ▸ J
  have hF : Clean C f := by
    intro l P hl
    have heq : l = s := (fk _ P (ne_of_mem_of_not_mem hl B.1)).trans (fk _ F'.plain hsr).symm
    exact F'.1 (heq ▸ hl)
  have hG : Clean C g := by
    intro l P hl
    exact C.no_list_triple h hs he hf hg hef heg hfg B.plain F'.plain P.any hsr.symm
      (ne_of_mem_of_not_mem hl B.1).symm (ne_of_mem_of_not_mem hl F'.1).symm
  by_cases h₀ : C.basicTriangles g = ∅
  · rw [show head C g = 0 by simp [head,h₀]]
    linarith only [tail_le C e,clean_le hF,clean_le hG,head_le C f]
  obtain ⟨l,Q⟩ := of_nonempty h₀
  have hne : s ≠ l := by
    rintro rfl
    exact C.basic_not_base h hs hg Q J'
  have hE : Clean C e := by
    intro k P hk
    exact C.no_list_triple h hs hf hg he hfg hef.symm heg.symm F'.plain Q.plain P.any hne
      (ne_of_mem_of_not_mem hk F'.1).symm (ne_of_mem_of_not_mem hk Q.1).symm
  linarith only [clean_le hE,clean_le hF,clean_le hG,head_le C f,head_le C g]

theorem short_nonempty (F' : C.BasicKey f s) :
    tail C e + (tail C f + head C f) + (tail C g + head C g) ≤ 69 := by
  have fk (k) (P : C.PlainKey f k) (hk : k ≠ r) : k = b :=
    by_contra fun hn => C.no_list_triple h hs he hf hg hef heg hfg
      B.plain P (.inr J) hk.symm hrb hn
  have gk (k) (P : C.PlainKey g k) (hk : k ≠ r) : k = a :=
    by_contra fun hn => C.no_list_triple h hs he hg hf heg hef hfg.symm
      B.plain P (.inr H) hk.symm hra hn
  by_cases hsr : s = r
  · subst s
    by_cases hem : C.basicTriangles g = ∅
    case neg =>
      obtain ⟨k,Q⟩ := of_nonempty hem
      by_cases hk : k = r
      · subst k
        exact False.elim (C.exterior_pair h hs he hf hg hef heg hfg B.any F'.any Q.any B.1)
      linarith only [short_distinct h hs he hg hf heg hef hfg.symm B H hra Q hk]
    rw [show head C g = 0 by simp [head,hem]]
    by_cases hG : Clean C g
    · rw [show tail C g = 0 by simp [tail,hG,hem]]
      linarith only [tail_le C e,tail_le C f,head_le C f]
    unfold Clean at hG
    push Not at hG
    obtain ⟨k,Q,hk⟩ := hG
    have hkr : k ≠ r := ne_of_mem_of_not_mem hk B.1
    have hka := gk _ Q hkr
    have hkb : k ≠ b := fun h => hab (hka.symm.trans h)
    have hF : Clean C f := by
      intro l P hl
      have hlr := ne_of_mem_of_not_mem hl B.1
      have hlk : l ≠ k := fun h => hkb (h.symm.trans (fk _ P hlr))
      exact C.no_list_triple h hs he hf hg hef heg hfg B.plain P Q.any hlr.symm
        hkr.symm hlk
    have hE : Clean C e := by
      intro l P hl
      have hlr := ne_of_mem_of_not_mem hl B.1
      have hlb : l = b := by_contra fun hn => C.no_list_triple h hs hf he hg hef.symm hfg heg
        F'.plain P (.inr J) hlr.symm hrb hn
      exact C.no_list_triple h hs hf he hg hef.symm hfg heg F'.plain P Q.any hlr.symm hkr.symm
        (fun h => hkb (h.symm.trans hlb))
    linarith only [clean_le hE,clean_le hF,tail_le C g,head_le C f]
  exact short_distinct h hs he hf hg hef heg hfg B J hrb F' hsr

theorem short_price :
    tail C e + (tail C f + head C f) + (tail C g + head C g) ≤ 69 := by
  by_cases hF : C.basicTriangles f = ∅
  case neg =>
    obtain ⟨_,F'⟩ := of_nonempty hF
    exact short_nonempty h hs he hf hg hef heg hfg B H J hra hrb hab F'
  by_cases hG : C.basicTriangles g = ∅
  case neg =>
    obtain ⟨_,G'⟩ := of_nonempty hG
    linarith only [short_nonempty h hs he hg hf heg hef hfg.symm B J H hrb hra hab.symm G']
  rw [show head C f = 0 by simp [head,hF],show head C g = 0 by simp [head,hG]]
  linarith only [tail_le C e,tail_le C f,tail_le C g]

end Giver
end
end Tuza.ColorPlan
