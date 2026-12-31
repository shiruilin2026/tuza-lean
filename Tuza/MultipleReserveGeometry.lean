import Tuza.DispPrice

/-! # Transversals at M and at two singleton lists -/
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


include h

theorem AtM.no_dispenser (A : C.AtM S e) : ¬C.Dispensable S T := by
  obtain ⟨f,g,p,r,B⟩ := A
  rintro ⟨_,P,κ,H,_⟩
  have hf := (B.lists.short_fixed h (H.2 ⟨_,B.lists.first⟩)).1
  have hg := (B.lists.flip.short_fixed h (H.2 ⟨_,B.lists.second⟩)).1
  exact B.lists.fg (congrArg Subtype.val (H.1 (hf.trans hg.symm)))

namespace ShortDuo
variable (K : C.BlockKit) (A : C.ShortDuo S e f g r s) (H : C.BaseKey g r)
include A H hinj

theorem reserve_key (hd : C.Dispensable S T) : ∃ k, C.BaseKey e k := by
  obtain ⟨_,P,κ,hP,_⟩ := hd
  by_contra hb
  let a : S := ⟨e,A.left⟩
  let b : S := ⟨f,A.right⟩
  let d : S := ⟨g,A.third⟩
  have hr : κ a = r := (A.changed_left_color h H (hP.2 a)).resolve_right fun Q => hb ⟨_,Q⟩
  have hs : κ d = s := (A.third_key h (A.no_same h H) (hP.2 d).any).resolve_left fun hg =>
    A.eg (congrArg Subtype.val (hP.1 (hr.trans hg.symm)))
  have J : C.BaseKey g s := hs ▸ A.gap_color h H (hP.2 d)
  have I : C.Incidence S (P b) f (κ b) := hP.2 b
  have ht := I.full
  rw [(A.swap.both_third h hinj (A.no_same h H).symm J H).1] at ht
  have hk : κ b = s := by
    obtain ⟨_,_,hT⟩ := A.second.only ht
    exact (C.tag_exterior A.second.basic.1 (I.key_of_red h.feasible
      (by rw [hT];simp) (.inl A.second.basic.1))).symm
  exact A.fg (congrArg Subtype.val (hP.1 (hk.trans hs.symm)))

theorem reserve_home (Q : C.BaseKey e s) : K.HomeCost S 33 := by
  obtain ⟨_,_,_,ht⟩ := A.second.basic
  obtain ⟨_,_,_,hu⟩ := (show C.ExteriorOption e s from ⟨A.second.basic.1,Q⟩).triangle
  have H₂ := two_demands h K A.single A.right A.left A.ef.symm A.second.basic.1 ht hu
  obtain ⟨Z,hZ,hq⟩ := (A.red_pair h K H).union H₂
  refine ⟨Z,?_,by linarith only [hq]⟩
  intro c σ T p k I hd
  apply hZ _ _ _ _ _ I
  have hp := I.2.2.1
  rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact (A.left_rk h hinj H Q I).imp (fun he => ⟨.inl rfl,he⟩) (fun hs => ⟨.inr rfl,hs⟩)
  · exact .inr ⟨.inl rfl,A.right_required h hinj H Q I hd⟩
  exact .inl ⟨.inr rfl,A.third_r h hinj H Q I⟩

end ShortDuo
end
end Tuza.ColorPlan
