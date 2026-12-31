import Tuza.MultipleReserveGeometry

/-! # Paying the distinct-color pair when a transversal occurs -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}



include h hinj

theorem reserve_duo (A : C.ShortDuo (X.entry i) e f g r s)
    (H : C.BaseKey g r) (hd : C.Dispensable (X.entry i) T) :
    X.MarkClaim K P D L i 86 := by
  obtain ⟨k,Q⟩ := A.reserve_key h hinj H hd
  have he := (A.different_growth h hinj (A.no_same h H) H).2.2
  have hg := (A.unique_third h hinj H Q).2
  have hf : (C.exteriorBases f).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    exact fun T hT => notMem_empty _
      (A.no_other_base h hinj ⟨A.first.basic.1,H⟩ Q ▸ (mem_exteriorBases.mp hT).1)
  obtain ⟨q,B⟩ := A.second.basic.primary
  obtain ⟨Z,hl,hz,hc⟩ := duo_purchase h.feasible A.single A.left (Subset.refl (C.fullTriangles e))
  have hz' := hz.trans (mul_le_mul_of_nonneg_left (duo_rate he) (by norm_num : (0:ℚ) ≤ 72))
  by_cases hk : k = s
  · subst k
    have hh : K.DuoPlan (X.entry i) (halfRequest {f,q,s}) 18 := by
      refine BlockKit.DuoPlan.lights h.feasible A.single (A.reserve_home h hinj K H Q)
        (A.gap_lights h hg) Z hl hz' ?_ (by decide +kernel)
      intro σ c U t b I _ hn hh
      have ht := I.2.2.1
      rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · exact False.elim (hc K σ c U I.full hn hh)
      · exact .inr ⟨rfl,A.duo_right h.feasible I hn B hf⟩
      exact .inl (A.duo_gap h.feasible I hn)
    exact X.duo_finish_at K P D L hh (X.duo_any_full h K P D L B.basic A.right) (by norm_num)
  have hh : K.DuoPlan (X.entry i) (fun _ _ => False) 0 := by
    refine BlockKit.DuoPlan.lights h.feasible A.single (A.block_tail h hinj K H Q)
      (A.gap_lights h hg) Z hl hz' ?_ (by decide +kernel)
    intro σ c U t b I hs hn hh
    have ht := I.2.2.1
    rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact False.elim (hc K σ c U I.full hn hh)
    · have heq := A.duo_right h.feasible I hn B hf
      have hb := C.tag_exterior B.outer
        (I.key_of_red h.feasible (by rw [heq];simp) (.inl B.outer))
      exact False.elim (hk ((A.right_required h hinj H Q I hs).symm.trans hb.symm))
    exact .inl (A.duo_gap h.feasible I hn)
  exact X.duo_finish_at K P D L hh (X.empty_bill K P D L i) (by norm_num)

end RegularIndex
end
end Tuza.ColorPlan
