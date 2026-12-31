import Tuza.Direct22Quoted

/-! ## §17. The tight 86 units when A has a spoke and J is exterior -/
namespace Tuza.ColorPlan.RegularIndex.Direct17
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p b d t r k e l : Sym2 V}
    {u v' x z : V} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {X : C.RegularIndex} {i : Fin (singleCount F)} (K : C.BlockKit)


open Direct22 (Pay Omission fixed price)
variable (A : C.ThirdGrowth S f g m r) (H : C.SideBase S f m a d r)
    (J : C.SideBase S f g b l t) (I : Finset (Edges V))
    (gates : Head16 V) (debit : Edges V → ℚ)

def unserved (C : ColorPlan G F) (f t : Sym2 V) (I : Finset (Edges V))
    (gates : Head16 V) : Omission V :=
  fun w s b T => b = true ∧ T ∈ C.basicTriangles f ∧ T ∉ I ∧
      (T ∈ special C f t → ¬ gates T w s)

def limit (C : ColorPlan G F) (f t : Sym2 V) (I : Finset (Edges V))
    (debit : Edges V → ℚ) :=
  86 + 39/4 * (I.card : ℝ) - ((∑ T ∈ special C f t, debit T : ℚ) : ℝ)

include h hi A H J
set_option maxHeartbeats 950000 in
theorem spoke (ht : t ∉ extended G F) (he : ThirdGrowth.spokeCase C g r)
    (hh : I ⊆ C.basicTriangles f) (hw : ∀ T ∈ special C f t, works gates debit 0 T) :
    Nonempty (Pay.{v,j} K S (unserved C f t I gates) (limit C f t I debit)) := by
  obtain ⟨B,Y,y,hY⟩ := shortSpoke.{v,j} h hi A H J ht he
  obtain ⟨W,hW,hq,_,hc⟩ := long17 h hi A H J I gates debit true hh hw
  have hf := C.single_edge_blue h.feasible A.single A.first
  obtain ⟨Z,hZ,hl,hz⟩ := BlockKit.OfferedPart.blue_tail (K := K) hf
    (h.feasible.occupied_edges (IsFeasible.single_sub A.single A.first))
  refine ⟨⟨B,fun i => by rw [hY.both]; decide,fun _ _ => Y,
    fun w s b σ c => W w s b σ c ∪ Z b σ c,fun _ _ => y,
    fun w s b σ c => total16 C (W w s) b σ c + (Z b σ c).card,
    fun _ _ => hY.count.relax (by decide) (by norm_num),?_,?_,
    fun _ _ U hh j _ => hY.rule U hh j,?_,?_⟩⟩
  · intro w s
    have hw' := MarkBound.exact_size (C := C) (A := Z) fun σ => (hl σ).map Finset.card
    exact ((hW w s).union hw').relax (by decide) (by norm_num)
  · simp only [C.tally_add,C.tally_exact,expect_add_distrib,Fintype.expect_const]
    have hz' : (markBill (C := C) Z : ℝ) ≤ 22 := by exact_mod_cast hZ
    simp only [ite_true,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_natCast] at hq
    unfold limit
    linarith only [hY.price,hq,hz']
  · intro i hh
    rw [hY.both] at hh
    contradiction
  intro J' _ D L hd hB w s b σ c U hu T e k P _ hn hm
  by_cases hf : e = f
  case neg => exact .inl (hY.duty D L hd hB.here U K b σ c hu T e k P hn hf)
  subst e
  right
  obtain ⟨hw',hz'⟩ := disjoint_union_right.mp hm
  cases b
  · have hm : f ∈ T := by obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := P; simp
    exact (hz false σ c T hn hz' ⟨rfl,hm⟩).elim
  exact ⟨rfl,longBasic h hi K A H J P hn,fun ht => hc w s K σ c T (.inl ht) hn hw',
    fun ht hg => hc w s K σ c T (.inr ⟨ht,hg⟩) hn hw'⟩

end
end Tuza.ColorPlan.RegularIndex.Direct17
