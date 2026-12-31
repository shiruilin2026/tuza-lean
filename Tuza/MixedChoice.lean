import Tuza.OptionInput
import Tuza.OptionSides
import Tuza.FullLengths

/-! # An exterior option retained against the short spoke (§9.2) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c : V}

include h in
theorem OptionSide.no_basic_spoke (A : C.OptionSide S f e) (hs : {S} ∈ F)
    (hf : f ∈ S) : C.NoBasicSpoke S := by
  rintro g hg _ ⟨ht,a,r,ha,hr,rfl⟩
  have hgf : g = f := by_contra fun hn => A.empty g hg hn r ⟨hr,a,ha.nonbase,ht⟩
  subst g
  obtain ⟨p,q,hp,hq,hpq⟩ := A.two
  exact C.two_base_no_spoke h hs A.edge hf A.other ⟨p,q,hp.2,hq.2,hpq⟩ ht
    (mem_sdiff.mpr ⟨(mem_sdiff.mp ha.nonbase).1,ha.off_ordinary_core⟩) (.inl hr)

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t) (A : C.OptionSide S f e)
    (B : C.Giant T g k n b s j) (hst : s ≠ t)
include J h hinj B

/-- Every opposite base contact must use the joining or the retained red.
The retained input is on an ordinary book, hence needs no extra mark. -/
theorem mixed_red (U : C.SideBase S f e a d r) (hr : r ∉ extended G F)
    (hrt : r ≠ t) (hd : d ∈ support j) {r' : Sym2 V}
    (Z : C.SideBase T g p q l r') : r' = t ∨ r' = r := by
  by_contra! hm
  have hl := B.target_ne h Z.edge Z.other Z.call Z.red Z.triangle
  have hqa : q ≠ a := fun he => hl (U.off_book h.feasible B.book hd Z.call he.symm)
  have M := J.flip.requests h Z.contact U.contact hr hm.1 hrt hm.2 hqa
  have H : C.OrdinarySpoke d := ⟨j,B.book,hd,C.calls_free h.feasible U.call⟩
  have hc := M.two_options h hinj Z.call U.call (Z.separate h J.right)
    (fun _ hi hd' => (H.no_zone h.feasible hi hd').elim) hqa
  exact hl (hc.at_book h.feasible B.book hd)

include A hst

theorem mixed_two : ¬ Three (C.ExteriorOption e) := by
  rintro ⟨r,q,p,hr,hq,hp,h₁,h₂,h₃⟩
  have H := A.no_basic_spoke h J.left J.first
  have P := J.fixed_room h (B.side h.feasible) A.empty B.outer hst A.edge A.other
  obtain ⟨_,_,_,_,_,_,U,Z,h₄,h₅,hd,_⟩ := P.pair h hinj A.edge A.other
    ⟨r,q,p,hr.2,hq.2,hp.2,h₁,h₂,h₃⟩
  exact J.no_two_at_spoke h U Z B hst h₄ h₅ hd (J.option_input_ne h U B A.empty H hst)
    (J.option_input_ne h Z B A.empty H hst)

theorem mixed_collision :
    ∃ a d r, C.SideBase S f e a d r ∧ r ∉ extended G F ∧ (r = t ∨ r = s) := by
  obtain ⟨r,p,hr,hp,hne⟩ := A.two
  obtain ⟨a,d,U⟩ := hr.side A.edge A.other
  obtain ⟨a',d',Z⟩ := hp.side A.edge A.other
  by_cases h₁ : r = t ∨ r = s
  · exact ⟨_,_,_,U,hr.1,h₁⟩
  by_cases h₂ : p = t ∨ p = s
  · exact ⟨_,_,_,Z,hp.1,h₂⟩
  push Not at h₁ h₂
  have H := A.no_basic_spoke h J.left J.first
  exact (J.no_two_at_spoke h U Z B hst ⟨h₁.1,h₁.2,U.no_spoke B.ordinary⟩
    ⟨h₂.1,h₂.2,Z.no_spoke B.ordinary⟩ (U.apart h hinj Z hr.1 hp.1 hne)
    (J.option_input_ne h U B A.empty H hst) (J.option_input_ne h Z B A.empty H hst)).elim

end PriorityJoin
end Tuza.ColorPlan
