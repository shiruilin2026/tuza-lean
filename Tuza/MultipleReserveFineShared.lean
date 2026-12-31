import Tuza.MultipleReserveFineBase

/-! # A common basic red on the long and short demands -/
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



namespace MultipleLengths

theorem basic_taken (B : C.BasicKey e r) {c : V → Bool}
    (hc : Cut.same c e = false) (hr : Cut.same c r = true) :
    longTake e (C.outerTests e) c := by
  obtain ⟨hr',a,ha,ht⟩ := B
  refine ⟨a,mem_filter.mpr ⟨C.nonbase_blue ha,r,hr',ht⟩,hc,?_⟩
  obtain ⟨x,y,z,rfl,rfl,rfl,_⟩ := named_contact ht rfl
  simp at hr
  simpa [hr] using hc

variable (A : C.MultipleLengths u v x)
include h A
theorem fine_shared_tip (H : C.BasicKey s(v,x) t) (J : C.BasicKey s(u,x) t) :
    ∃ y, t = s(x,y) ∧ y ∈ C.soloTips u x ∧ y ∈ C.soloTips v x := by
  obtain ⟨hr,p,hp,ht⟩ := J
  obtain ⟨_,q,hq,hu⟩ := H
  have ht' := ht
  have hu' := hu
  rw [eq_swap (a := u) (b := x)] at ht'
  rw [eq_swap (a := v) (b := x)] at hu'
  have hs : {tri x u v} ∈ F := by rw [tri_rotate]; exact A.single
  have huv := (tri_distinct ((h.feasible.valid _ A.single).subset (mem_singleton_self _))).1
  obtain ⟨y,rfl,rfl,rfl⟩ := two_red_sides hs hr ht' hu' huv
  exact ⟨y,rfl,mem_filter.mpr ⟨mem_univ _,_,C.nonbase_blue hp,_,hr,ht,by simp,by simp⟩,
    mem_filter.mpr ⟨mem_univ _,_,C.nonbase_blue hq,_,hr,hu,by simp,by simp⟩⟩


theorem fine_shared_buy (hx : (C.exteriorBases s(v,x)).card = 0)
    (hy : (C.exteriorBases s(u,x)).card ≤ 1)
    (hb : 3 ≤ (C.baseTriangles s(u,x)).card) :
    ∃ buy : (V → Bool) → Edges V,
      (∀ c, C.outerCovered s(u,x) c (buy c) ∧ C.outerCovered s(v,x) c (buy c)) ∧
      72 * (𝔼 c, ((buy c).card : ℚ)) ≤ 207/4 := by
  obtain ⟨z,J,H⟩ := A.shared h hb
  obtain ⟨y,hxy,h₁,h₂⟩ := A.fine_shared_tip h H J
  rw [hxy] at J H
  have ha := C.soloTips_card u x
  have hb' := C.soloTips_card v x
  rw [A.short] at ha
  rw [A.two,hx] at hb'
  have hm := card_union_add_card_inter (C.soloTips u x) (C.soloTips v x)
  have hi := card_pos.mpr (show (C.soloTips u x ∩ C.soloTips v x).Nonempty from
    ⟨y,mem_inter.mpr ⟨h₁,h₂⟩⟩)
  let E := C.soloEvent u v x y
  have hs := A.solo_chance h (n := 2) h₁ (by
    rw [card_erase_of_mem (mem_union_left _ h₁)]
    omega)
  norm_num [halfPow] at hs
  change (1:ℚ)/32 ≤ mass E at hs
  let buy := fun c => if E c then ({s(x,y)} : Edges V) else
    C.takeOuter s(u,x) c ∪ C.takeOuter s(v,x) c
  refine ⟨buy,?_,?_⟩
  · intro c
    by_cases hE : E c
    · simp only [buy,hE,↓reduceIte]
      have hm := hE
      exact ⟨soloCovered hm.2.2.1 (fun z hz => hm.2.2.2 z (mem_union_left _ hz)),
        soloCovered hm.2.2.1 (fun z hz => hm.2.2.2 z (mem_union_right _ hz))⟩
    simp only [buy,hE,↓reduceIte]
    exact ⟨C.outer_hit _ _ subset_union_left,C.outer_hit _ _ subset_union_right⟩
  have hcost : (𝔼 c, ((buy c).card : ℚ)) ≤
      mass (longTake s(u,x) (C.outerTests s(u,x))) +
      mass (longTake s(v,x) (C.outerTests s(v,x))) - mass E := by
    unfold mass
    rw [← expect_add_distrib,← expect_sub_distrib]
    apply expect_le_expect
    intro c _
    by_cases hE : E c
    · have ht : Cut.same c s(x,y) = true := by simp [hE.2.2.1]
      have hu := basic_taken J (by simp [hE.1]) ht
      have hv := basic_taken H (by simp [hE.2.1]) ht
      simp [buy,hE,hu,hv]
    simp only [buy,hE,↓reduceIte,Credits.bit_no (not_false),sub_zero,← outer_card]
    exact_mod_cast card_union_le _ _
  obtain ⟨hf,he,_⟩ := A.arms h
  have hS := (h.feasible.valid _ A.single).subset (mem_singleton_self _)
  have hu := outerTests_rate (C := C) h.feasible (triangle_subset_edges G hS he)
    (n := 2) (by rw [A.short]; omega)
  have hv := outerTests_rate (C := C) h.feasible (triangle_subset_edges G hS hf)
    (n := 2) (by rw [A.two,hx])
  norm_num [halfPow] at hu hv
  linarith only [hcost,hu,hv,hs]


end MultipleLengths

namespace RegularIndex

variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}

open MultipleLengths
variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅)

include he A h hinj hg

theorem fine_shared_bill (hx : (C.exteriorBases s(v,x)).card = 0)
    (hy : (C.exteriorBases s(u,x)).card ≤ 1)
    (hb : 3 ≤ (C.baseTriangles s(u,x)).card) :
    X.MarkPageBill K P D L i (733/8) := by
  obtain ⟨Z,hZ,hq⟩ := A.fine_shared_buy h hx hy hb
  obtain ⟨Y,hY,hp⟩ := A.one_home h hinj hg K hy
  refine X.finish_bill K P D L (TicketSite.nil C (X.entry_single i))
    (fun j => (notMem_empty _ j.property).elim) (fun b σ c => if b then Z c else Y c σ)
    (X.empty_bill K P D L i) ?_ ?_
  · rintro (_|_) σ c T e k I hd hu ha
    · rw [he] at I hd
      exact False.elim (hY c σ T e k I hd hu ha)
    rw [he] at I
    exact False.elim (reserve_hit h K hZ I hu (where_paid hg I) ha)
  simp only [markBill,Bool.false_eq_true,↓reduceIte,Fintype.expect_const,TicketSite.nil_fee,
    Rat.cast_zero,add_zero]
  have hh : 72 * (𝔼 c, ((Z c).card : ℚ)) + 44 * (𝔼 c, 𝔼 σ, ((Y c σ).card : ℚ)) ≤
      733/8 := by linarith only [hp,hq]
  simpa using (Rat.cast_le (K := ℝ)).mpr hh


end RegularIndex
end
end Tuza.ColorPlan
