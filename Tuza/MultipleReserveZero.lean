import Tuza.MultipleForcedBill

/-! # Improved prices when the long demand has no exterior bases -/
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

open MultipleLengths
variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅)

include he A h hinj hg

theorem reserve_small (hx : (C.exteriorBases s(v,x)).card = 0)
    (hy : (C.exteriorBases s(u,x)).card ≤ 1) :
    X.MarkPageBill K P D L i (751/8) := by
  have hv : C.basicTriangles s(u,x) ∪ C.exteriorBases s(u,x) ⊆ C.fullTriangles s(u,x) :=
    union_subset (C.basic_sub_full _) (fun _ ht => base_sub_full h.feasible C _ (mem_exteriorBases.mp ht).1)
  obtain ⟨Z,_,hc,hZ⟩ := duo_purchase h.feasible A.single (A.arms h).2.1 hv
  have hcost : 72 * (𝔼 c, ((Z c).card : ℚ)) ≤ 27 := by
    have hh := card_union_le (C.basicTriangles s(u,x)) (C.exteriorBases s(u,x))
    rw [A.short] at hh
    refine hc.trans ((mul_le_mul_of_nonneg_left (duo_rate (b := 2) (by omega)) (by norm_num)).trans ?_)
    decide +kernel
  obtain ⟨Y,hY,hp⟩ := A.one_home h hinj hg K hy
  obtain ⟨T,R,B,B',hl,H⟩ := list_payment h A.single (A.arms h).1 A.two
  have hb := X.neither_allowed K P D L (i := i) H
  rw [←hl] at hb
  refine X.finish_bill K P D L (TicketSite.nil C (X.entry_single i))
    (fun j => (notMem_empty _ j.property).elim) (fun b σ c => if b then Z c else Y c σ) hb ?_ ?_
  · rintro (_|_) σ c T e k I hn hu hdis
    · rw [he] at I hn
      exact (hY c σ T e k I hn hu hdis).elim
    have hj := (I.at_outer h.feasible hu).1
    rw [he] at I
    rcases where_paid hg I with rfl|rfl
    · exact (hZ K σ c T (mem_union.mpr (hj.imp I.basic I.option)) hu hdis).elim
    exact .inr ⟨rfl,I.basic (hj.resolve_right fun H => notMem_empty _
      ((card_eq_zero.mp hx) ▸ I.option H))⟩
  simp only [markBill,Bool.false_eq_true,↓reduceIte,Fintype.expect_const,TicketSite.nil_fee]
  have hh : 72 * (𝔼 c, ((Z c).card : ℚ)) + 44 * (𝔼 c, 𝔼 σ, ((Y c σ).card : ℚ)) +
      0 + 27 ≤ 751/8 := by linarith only [hp,hcost]
  simpa using (Rat.cast_le (K := ℝ)).mpr hh

theorem reserve_few (hx : (C.exteriorBases s(v,x)).card = 0)
    (hy : 2 ≤ (C.exteriorBases s(u,x)).card)
    (hc : (C.fullTriangles s(v,x)).card ≤ 3) :
    X.MarkPageBill K P D L i (183/2) := by
  have hx := card_eq_zero.mp hx
  have hn : (C.fullTriangles s(v,x) \ C.basicTriangles s(v,x)).card ≤ 1 := by
    rw [card_sdiff_of_subset (C.basic_sub_full _),A.two]
    omega
  obtain ⟨hf,he',_⟩ := A.arms h
  obtain ⟨Y,hY,hq⟩ := K.single_mark_tail h A.single hf hx hn
  obtain ⟨Z,hz,_,hZ⟩ := BlockKit.OfferedPart.blue (K := K)
    (C.single_edge_blue h.feasible A.single he')
    (h.feasible.occupied_edges (IsFeasible.single_sub A.single he'))
  let M : C.MarkBuy := fun b σ c => if b then ∅ else Y c σ
  have hm : markBill (C := C) M ≤ 11/2 := by simpa [markBill,M] using hq
  refine X.finish_bill K P D L (TicketSite.nil C (X.entry_single i))
    (fun j => (notMem_empty _ j.property).elim) (fun b σ c => Z b σ c ∪ M b σ c)
    (X.pooled_long h hinj K P D L he A (by omega)) ?_ ?_
  · intro b σ c T e k I hd hu ha
    have hh := I
    rw [he] at hh
    rcases where_paid hg hh with rfl|rfl
    · exact (hZ b σ c T hu (ha.mono_right subset_union_left) I.demand_mem).elim
    right
    cases b
    · exact by_contra fun ht => hY c σ T _ k hh ⟨rfl,ht⟩ hu (ha.mono_right subset_union_right)
    exact I.basic ((I.at_outer h.feasible hu).1.resolve_right
      (fun H => notMem_empty _ (hx ▸ I.option H)))
  rw [TicketSite.nil_fee]
  have hp := (Rat.cast_le (K := ℝ)).mpr ((MarkBuy.union_bound (C := C) Z M).trans
    (add_le_add hz hm))
  push_cast at hp ⊢
  linarith only [hp]

theorem reserve_open (hx : (C.exteriorBases s(v,x)).card = 0)
    (hy : 2 ≤ (C.exteriorBases s(u,x)).card) (hy' : (C.exteriorBases s(u,x)).card ≤ 2)
    (Z : C.KLabels X.shortMembers)
    (ho : ∃ T ∈ C.basicTriangles s(v,x), ¬X.DuoBlocks i T) :
    X.MarkPageBill K P X.paidSitesAll (X.selectedRule Z) i (381/4) := by
  have H₁ : X.PartialBill K P X.paidSitesAll (X.selectedRule Z) i
      (headSet (C.basicTriangles s(v,x))) (45/2) := by
    obtain ⟨T,R,Y,W,hl,H⟩ := list_payment h A.single (A.arms h).1 A.two
    have ht : T ∈ C.basicTriangles s(v,x) := by rw [hl]; simp
    have hr : R ∈ C.basicTriangles s(v,x) := by rw [hl]; simp
    have hc := X.multiple_long h hinj he A hy
    obtain ⟨U,hU,hh⟩ := ho
    rw [hl,mem_insert,mem_singleton] at hU
    rw [hl]
    rcases hU with rfl|rfl
    · exact X.cheap_permission h hinj K P Z H (by rw [he]; exact A.partners h ht) (hc _ ht) hh
    rw [pair_comm]
    exact X.cheap_permission h hinj K P Z H.flip (by rw [he]; exact A.partners h hr) (hc _ hr) hh
  have hv : C.basicTriangles s(u,x) ∪ C.exteriorBases s(u,x) ⊆ C.fullTriangles s(u,x) :=
    union_subset (C.basic_sub_full _) (fun _ ht => base_sub_full h.feasible C _ (mem_exteriorBases.mp ht).1)
  obtain ⟨Z,_,hc,hZ⟩ := duo_purchase h.feasible A.single (A.arms h).2.1 hv
  have hcost : 72 * (𝔼 c, ((Z c).card : ℚ)) ≤ 63/2 := by
    have hh := card_union_le (C.basicTriangles s(u,x)) (C.exteriorBases s(u,x))
    rw [A.short] at hh
    refine hc.trans ((mul_le_mul_of_nonneg_left (duo_rate (b := 3) (by omega)) (by norm_num)).trans ?_)
    decide +kernel
  obtain ⟨Y,hY,hp⟩ := A.home h hinj hg K
  refine X.finish_bill K P _ _ (TicketSite.nil C (X.entry_single i))
    (fun j => (notMem_empty _ j.property).elim) (fun b σ c => if b then Z c else Y c σ) H₁ ?_ ?_
  · rintro (_|_) σ c T e k I hn hu hdis
    · rw [he] at I hn
      exact (hY c σ T e k I hn hu hdis).elim
    have hj := (I.at_outer h.feasible hu).1
    rw [he] at I
    rcases where_paid hg I with rfl|rfl
    · exact (hZ K σ c T (mem_union.mpr (hj.imp I.basic I.option)) hu hdis).elim
    exact .inr ⟨rfl,I.basic (hj.resolve_right fun H => notMem_empty _
      ((card_eq_zero.mp hx) ▸ I.option H))⟩
  simp only [markBill,Bool.false_eq_true,↓reduceIte,Fintype.expect_const,TicketSite.nil_fee]
  have hh : 72 * (𝔼 c, ((Z c).card : ℚ)) + 44 * (𝔼 c, 𝔼 σ, ((Y c σ).card : ℚ)) +
      0 + 45/2 ≤ 381/4 := by linarith only [hp,hcost,tail_cap C s(v,x) s(u,x)]
  simpa using (Rat.cast_le (K := ℝ)).mpr hh

end RegularIndex
end
end Tuza.ColorPlan
