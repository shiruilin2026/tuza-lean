import Tuza.ScarceRegular

/-! # Counting regular neighbors by the two prescribed spokes -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {R : Finset (Sym2 V)}

include h hi in
theorem SideBase.same_red_apart (U : C.SideBase S f g a d k) (H : C.SideBase S f m b e k)
    (hs : {S} ∈ F) (hgm : g ≠ m) (hk : k ∉ extended G F) : Apart d e := by
  have ht : C.Tag k k := .inl ⟨hk,rfl⟩
  have hde : d ≠ e := by
    rintro rfl
    obtain rfl := U.call.same_input H.call h.feasible hi
    exact hgm (common_partner_unique h hs U.edge H.edge U.triangle H.triangle ht ht).1
  by_contra hn
  have hb := U.call.bases_apart H.call h.feasible hde hn
  obtain ⟨x,y,z,rfl,rfl,rfl,_⟩ := named_contact U.triangle rfl
  obtain ⟨α,β,γ,rfl,rfl,hk',_⟩ := named_contact H.triangle rfl
  have ho := C.tip_outside h.feasible hs U.edge U.triangle ht (v := z) (by simp) (by simp)
  rcases Sym2.eq_iff.mp hk' with hq | hq
  · exact hb z (by simp) (by simp [hq.2])
  exact ho ⟨_,by simpa using H.edge,by rw [hq.2]; simp⟩

def pairedChoices (C : ColorPlan G F) (T : Finset (Sym2 V)) (d e : Sym2 V) :=
  ∃ x ∈ C.oppArea d, ∃ y ∈ C.oppArea e, ∃ a ∈ T, {a,x,y} ∈ triangles G

include h in
theorem CommonContact.paired_choices (W : C.CommonContact S T f p r)
    (hr : r ∉ extended G F) (L : C.Regular T q R) (hs : Disjoint R (supplement G F))
    (U : C.SideBase S f g a d k) (H : C.SideBase S f m b e l)
    (hk : k ∉ extended G F) (hl : l ∉ extended G F) (hn : Apart d e) (h₁ : r ≠ k) (h₂ : r ≠ l) :
    ∃ x ∈ C.oppArea d, ∃ y ∈ C.oppArea e, R = {q,x,y} := by
  obtain ⟨x,hx,hx'⟩ := W.in_area h hr L hs U hk h₁
  obtain ⟨y,hy,hy'⟩ := W.in_area h hr L hs H hl h₂
  have hxy : x ≠ y := by
    rintro rfl
    exact (L.spoke hx).opposed_meet h.feasible (mem_oppArea.mp hx').2.2
      (mem_oppArea.mp hy').2.2 hn
  have heq := eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
    (by rw [L.count,card_pair hxy])
  exact ⟨_,hx',_,hy',by rw [heq,insert_erase L.chosen]⟩

namespace RegularIndex
variable (I : C.RegularIndex) (P : I.Plans)
include h

theorem pair_count {N : Finset I.sites} (H : ∀ n ∈ N, C.pairedChoices (I.single n) d e) :
    N.card ≤ (C.oppArea d).card * (C.oppArea e).card := by
  let : Nonempty (Sym2 V) := ⟨d⟩
  unfold pairedChoices at H
  choose! x hx y hy a ha ht using H
  rw [← card_product]
  refine card_le_card_of_injOn (fun n => (x n,y n))
    (fun n hn => mem_product.mpr ⟨hx n hn,hy n hn⟩) ?_
  intro n hn m hm he
  obtain ⟨he,hf⟩ := Prod.mk.inj he
  have hu := ht n hn
  have hv := ht m hm
  rw [he,hf,insert_comm] at hu
  rw [insert_comm] at hv
  have hq := partner_of_same_red hu hv
  apply I.single_inj
  exact singleton_injective (h.feasible.owner (I.site n).single (I.site m).single
    (by simpa [single] using ha n hn : a n ∈ support {I.single n})
    (by simpa [single,hq] using ha m hm))

include hi

theorem P_neighbors (A : C.PriorityP S f) (hs : {S} ∈ F) :
    (I.enabledBasic P S f).card ≤ 4 := by
  obtain ⟨g,hg,m,hm,hgf,hmf,hgm,k,hk,hk'⟩ := A.options
  obtain ⟨a,d,U⟩ := hk.side hg hgf
  obtain ⟨b,e,H⟩ := hk'.side hm hmf
  have hn := U.same_red_apart h hi H hs hgm hk.1
  have hu := Nat.mul_le_mul (U.call.opp_count h.feasible) (H.call.opp_count h.feasible)
  refine le_trans (I.pair_count h ?_) hu
  intro n hn'
  obtain ⟨p,r,q,R,W,hr,L,hq⟩ := I.enabledBasic_choice P hn'
  have hne : r ≠ k := by
    rintro rfl
    have hb : C.BasicKey f r := ⟨hr,p,C.single_nonbase h.feasible W.second W.right,W.triad⟩
    exact C.exterior_pair h hs W.left hg hm hgf.symm hmf.symm hgm hb.any
      (.inr hk.2) (.inr hk'.2) hr
  obtain ⟨x,hx,y,hy,he⟩ := W.paired_choices h hr L hq U H hk.1 hk'.1 hn hne hne
  exact ⟨x,hx,y,hy,q,L.unused,he ▸ L.triangle⟩

def unshared (S : Finset (Sym2 V)) (f g : Sym2 V) :=
  (I.enabledBasic P S f).filter fun n => ∀ k ∈ C.exteriorOptions g, ¬I.usesKey S f n k

theorem B_pairs (U : C.SideBase S f g a d k) (H : C.SideBase S f g b e l)
    (hk : k ∉ extended G F) (hl : l ∉ extended G F) (hn : k ≠ l)
    (n : I.sites) (hn' : n ∈ I.unshared P S f g) :
    ∃ x ∈ C.oppArea d, ∃ y ∈ C.oppArea e, ∃ q ∈ I.single n, {q,x,y} ∈ triangles G ∧
      ∃ p r, C.CommonContact S (I.single n) f p r ∧ r ∉ extended G F ∧ q ≠ p := by
  obtain ⟨hn',hh⟩ := mem_filter.mp hn'
  obtain ⟨p,r,q,R,W,hr,L,hq⟩ := I.enabledBasic_choice P hn'
  have he (t) (ht : C.ExteriorOption g t) : r ≠ t := by
    rintro rfl
    exact hh r (mem_exteriorOptions.mpr ht) ⟨p,W,hr⟩
  obtain ⟨x,hx,y,hy,he⟩ := W.paired_choices h hr L hq U H hk hl (U.apart h hi H hk hl hn)
    (he _ (U.exterior hk)) (he _ (H.exterior hl))
  refine ⟨x,hx,y,hy,q,L.unused,he ▸ L.triangle,p,r,W,hr,?_⟩
  exact (W.swap.demand h.feasible L).symm

end RegularIndex

end
end Tuza.ColorPlan

