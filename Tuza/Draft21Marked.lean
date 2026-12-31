import Tuza.Draft21Duty

/-! Section 21, different old tips and one addition on the third list.
The two Q cases differ. A marked Q takes no light ticket. Its old
opposite contact gets the standard price nine and is paid on tails,
even though it is dispensable. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
    {U : Finset (Edges V)} {P : C.TicketSite S}

open Credits (bit)
open scoped Classical

theorem BlockKit.old_tail (K : C.BlockKit) (A : C.Primary e p r) :
    K.TailBudget S (fun d t _ => d = e ∧ t = r) 11 := by
  refine ⟨fun c _ => if act e p c then {e} else ∅,?_,?_⟩
  · rintro c σ T _ _ I ⟨rfl,rfl⟩ hn
    exact not_disjoint_iff.mpr ⟨_,I.demand_mem,by simp [(I.old_hit A.triangle A.outer hn).2]⟩
  have hh (c) : ((if act e p c then ({e} : Edges V) else ∅).card : ℚ) = bit (act e p c) :=
    by by_cases hc : act e p c <;> simp [hc]
  simp only [hh,Fintype.expect_const]
  rw [show (𝔼 c, bit (act e p c)) = 1/4 from Requests.activation A.triangle]
  norm_num

namespace ShortDuo
variable (D : C.ShortDuo S e f g r s) (K : C.BlockKit)
  (H : C.BaseKey g r) (Q : C.BaseKey e k)
include h hi D H Q

theorem draft_old (I : C.Incidence S T f a) (ha : a ∉ extended G F) : a = s := by
  rcases C.incidence_key I with P|B
  · exact D.second.iff.mp (C.exterior_basic h.feasible P.loose ha)
  have hh := C.mem_baseKeys.mpr B
  have hz := D.no_other_base h hi ⟨D.first.basic.1,H⟩ Q
  have h0 : (C.baseKeys f).card = 0 := by
    rw [C.card_baseKeys h D.single D.right,hz,card_empty]
  exact False.elim (notMem_empty a (card_eq_zero.mp h0 ▸ hh))

theorem draft_exterior_tail (hk : k ∉ extended G F) : K.DraftHome S (77/2) := by
  obtain ⟨p,A⟩ := D.second.basic.primary
  have he := K.by_length h.feasible D.single D.left
    (D.different_growth h hi (D.no_same h H) H).2.2
  have hg := K.by_length h.feasible D.single D.third (D.unique_third h hi H Q).2
  obtain ⟨Y,hy,hq⟩ := (he.union hg).union (K.old_tail A)
  refine ⟨Y,?_,hq.trans (by norm_num [Credits.halfPow])⟩
  intro c σ T d a I hd
  apply hy c σ T d a I
  have ht := I.2.2.1
  rw [D.different_face h,mem_insert,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact .inl (.inl rfl)
  · exact .inr ⟨rfl,D.draft_old h hi H Q I (hd.elim
      (fun hn => (D.right_required h hi H Q I hn).symm ▸ hk) id)⟩
  exact .inl (.inr rfl)

theorem draft_mark_tail : K.DraftHome S (99/2) := by
  obtain ⟨p,A⟩ := D.second.basic.primary
  obtain ⟨Y,hy,hq⟩ := ((D.red_pair h K H).union
    (K.whole_class h.feasible D.single k)).union (K.old_tail A)
  refine ⟨Y,?_,hq.trans (by norm_num)⟩
  intro c σ T d a I hd
  apply hy c σ T d a I
  have ht := I.2.2.1
  rw [D.different_face h,mem_insert,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact .inl ((D.left_rk h hi H Q I).imp_left fun hr => ⟨.inl rfl,hr⟩)
  · exact hd.elim (fun hn => .inl (.inr (D.right_required h hi H Q I hn)))
      (fun hh => .inr ⟨rfl,D.draft_old h hi H Q I hh⟩)
  exact .inl (.inl ⟨.inr rfl,D.third_r h hi H Q I⟩)

theorem draft_marked (hk : k ∈ extended G F) : K.DraftOutcome S := by
  obtain ⟨p,A⟩ := D.first.basic.primary
  obtain ⟨b,B⟩ := D.second.basic.primary
  obtain ⟨q,_,_,ht⟩ := (show C.ExteriorOption g r from ⟨A.outer,H⟩).triangle
  have hp := D.partner_second h ⟨A.outer,H⟩ (D.no_same h H) B.basic
  let Z (c : V → Bool) : Edges V := if act e p c ∨ act g q c then {r} else ∅
  have hl : Cut.Reads 21 Z := ((act_local e p).by_two (act_local g q) Z
    (fun _ _ ha hb => by simp [Z,ha,hb])).mono (by decide)
  have hd : C.DraftSide S f s .standard :=
    DraftSide.option D.third D.fg.symm ⟨A.outer,H⟩ (D.no_same h H)
  refine .one (o := .standard) (T := {f,b,s})
    ⟨⟨⟨f,D.right,B.basic,.inl (by decide +kernel)⟩,hp⟩,f,D.right,b,s,B,rfl,hd⟩
    (BlockKit.DraftPlan.make (D.draft_mark_tail h hi K H Q) (TicketSite.nil C D.single)
      (fun j => False.elim (notMem_empty _ j.property)) Z hl ?_ ?_)
  · intro σ c T d t I _ hn hh
    have hext : t ∉ extended G F := (I.at_outer h.feasible hn).1.elim And.left And.left
    have he := I.2.2.1
    rw [D.different_face h,mem_insert,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · obtain rfl := (D.left_rk h hi H Q I).resolve_right fun he => hext (he.symm ▸ hk)
      have hm := I.old_hit A.triangle A.outer hn
      exact False.elim (disjoint_left.mp hh hm.1 (by simp [Z,hm.2]))
    · obtain rfl := D.draft_old h hi H Q I hext
      exact .inr ⟨rfl,I.at_given B.outer B.triangle⟩
    obtain rfl := D.third_r h hi H Q I
    have hm := I.old_hit ht A.outer hn
    exact False.elim (disjoint_left.mp hh hm.1 (by simp [Z,hm.2]))
  have hc (c) : ((Z c).card : ℚ) = bit (act e p c ∨ act g q c) := by
    by_cases h' : act e p c ∨ act g q c <;> simp [Z,h']
  simp only [hc,TicketSite.nil_fee,Offer.menu.1]
  have hm := common_red_cost h D.single D.left D.third D.eg A.triangle ht (C := C) (.inl A.outer)
  unfold mass at hm
  linarith only [hm]

end ShortDuo
end
end Tuza.ColorPlan
