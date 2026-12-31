import Tuza.Direct17Spoke

/-! ## §17. A single partner at A and the marked case -/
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

include h hi A H J
set_option maxHeartbeats 1100000 in
theorem single (ht : t ∉ extended G F) (hs : C.OnlySingles S g)
    (hh : I ⊆ C.basicTriangles f) (hw : ∀ T ∈ special C f t, works gates debit 5 T)
    (hq : ∀ T ∈ C.basicTriangles g, Direct22.price gates debit T ≤ 12) :
    Nonempty (Pay.{v,j} K S
      (fun w s b T => unserved C f t I gates w s b T ∨
        Direct22.opening (C.basicTriangles g) gates w s b T)
      (limit C f t I debit - ((∑ T ∈ C.basicTriangles g, debit T : ℚ) : ℝ))) := by
  obtain ⟨R,hR,_,B,Y,hB,hl,hY,hc⟩ := shortSingle h hi K A H J ht hs
  have hr : C.basicTriangles g = {R} := by
    obtain ⟨a,L⟩ := A.basic.primary
    exact eq_singleton_iff_unique_mem.mpr
      ⟨hR,fun _ hT => (A.short_basic L hT).trans (A.short_basic L hR).symm⟩
  obtain ⟨W,hW,hp,hf,hc'⟩ := long17 h hi A H J I gates debit false hh hw
  obtain ⟨Z,z,hz,hu,hp',hz'⟩ := Direct22.many gates debit (C.basicTriangles g) h A.single
    (fun T hT => ⟨g,A.second,hT⟩)
  apply Pay.plain hB Y hl (fun w s b σ c => W w s b σ c ∪ Z w s b σ c)
    (fun w s b σ c => total16 C (W w s) b σ c + z w s b σ c)
  · exact fun w s => ((hW w s).union (hz w s)).relax (by decide) (by simp [hr]; norm_num)
  · intro w s σ c e he
    exact (mem_union.mp he).elim
      (fun he => .inl ((mem_singleton.mp (hf w s σ c he)).symm ▸ A.first)) (hu w s σ c e)
  · simp only [C.tally_add,expect_add_distrib]
    have hprice : (∑ T ∈ C.basicTriangles g, Direct22.price gates debit T) ≤ 12 := by
      rw [hr,sum_singleton]
      exact hq _ hR
    have hu' := hp'.trans (Rat.cast_le (K := ℝ) |>.mpr hprice)
    have hy := Rat.cast_le (K := ℝ) |>.mpr hY
    simp only [Bool.false_eq_true,ite_false,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,
      Rat.cast_ofNat,Rat.cast_natCast] at hp hu' hy
    unfold limit
    rw [Rat.cast_add]
    linarith only [hp,hu',hy]
  intro w s b σ c T e k L hd hn hy hg
  refine (hc b σ c T e k L hd hn hy).imp_right ?_
  obtain ⟨hw',hz''⟩ := disjoint_union_right.mp hg
  rintro ⟨rfl,rfl|hT⟩
  · exact .inr ⟨rfl,hR,hz' w s K σ c T hR hn hz''⟩
  exact .inl ⟨rfl,hT,fun ht => hc' w s K σ c T (.inl ht) hn hw',
    fun ht hg => hc' w s K σ c T (.inr ⟨ht,hg⟩) hn hw'⟩

theorem marked (ht : t ∈ extended G F) (hh : I ⊆ C.basicTriangles f) :
    Nonempty (Pay.{v,j} K S (unserved C f t I gates) (limit C f t I debit)) := by
  obtain ⟨U,D,hu,hU⟩ := testers I hh
  obtain ⟨B,Y,hB,hl,hY,hc⟩ := Draft14.shared_mark22 h hi K A H J ht D
  apply Pay.plain hB Y hl (fun _ _ _ _ _ => ∅) (fun _ _ _ _ _ => 0)
  · exact fun _ _ => ⟨by simp,fun _ => (Cut.IntegerBill.zero _ _).relax le_rfl (by norm_num)⟩
  · simp
  · have hy := Rat.cast_le (K := ℝ) |>.mpr hY
    simp only [Rat.cast_neg,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_natCast] at hy
    simp [tallyWeight,limit,special,ht]
    linarith only [hy,show (U.card : ℝ) ≤ I.card by exact_mod_cast hu]
  intro w s b σ c T e k L hd hn hy _
  refine (hc b σ c T e k L hd hn hy).imp_right ?_
  rintro ⟨rfl,_,⟨_,I'⟩,ha⟩
  exact ⟨rfl,longBasic h hi K A H J I' hn,fun hT => ha (hU _ hT),
    fun hT => ((mem_filter.mp hT).2.2 ht).elim⟩

end
end Tuza.ColorPlan.RegularIndex.Direct17
