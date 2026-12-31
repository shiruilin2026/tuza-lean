import Tuza.Direct16Low
import Tuza.MultipleRegular

/-! ## §16. High sites

The long arm pays on activation of its list of incoming requests. The
short arm pays on crossing, except at three exterior additions and a
single partner, where the individual designation and light tickets apply. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open Tuza.Requests
open Draft14 (Coin)
variable {X : C.RegularIndex} {i : Fin (singleCount F)}
    (A : X.MultipleRow i) (K : C.BlockKit) (P : X.Plans)

namespace MultipleRow


variable {I : Finset (Edges V)}

theorem bought_union16 (Y Z : (V → Bool) → Edges V) :
    billed16 (fun c => Y c ∪ Z c) ≤ billed16 Y + billed16 Z := by
  unfold billed16
  rw [← mul_add,← expect_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact expect_le_expect fun c _ => by exact_mod_cast card_union_le _ _

omit [DecidableEq V] [Fintype V] in
theorem request16 (hn : I.card ≤ 2) : ((72 * rate I.card : ℚ) : ℝ) ≤ 33/4 + 39/4 * I.card := by
  have hh (n : ℕ) (hn : n ≤ 2) : 72 * rate n ≤ 33/4 + 39/4 * (n : ℚ) := by
    interval_cases n <;> decide +kernel
  have ht := (Rat.cast_le (K := ℝ)).mpr (hh _ hn)
  push_cast at ht ⊢
  exact ht

include h in
theorem spoke16 (hs : ¬A.single16) : ∃ p r, C.Primary A.short p r ∧ C.OrdinarySpoke p := by
  refine (A.sizes.short_kind h).resolve_left ?_
  unfold single16 at hs
  rw [A.atSite] at hs
  exact hs

include h hi

theorem high_zero16 (hh : A.High) (hn : ¬(A.y16 = 3 ∧ A.single16)) :
    X.regularPrice P (X.entry i) A.long ≤ 0 := by
  rw [A.atSite]
  have h₀ : X.enabledBasic P (tri A.a A.b A.d) A.long = ∅ := by
    by_cases hy : A.y16 = 3
    · obtain ⟨p,r,B,hb⟩ := A.spoke16 h (fun hs => hn ⟨hy,hs⟩)
      obtain ⟨_,_,_,D,_⟩ := ShortSpoke.of_lengths A.sizes.single (A.sizes.arms h).1
        (A.sizes.arms h).2.1 A.sizes.long A.sizes.short
        (T := {A.short,p,r}) ⟨B.triangle,p,r,hb,B.outer,rfl⟩
      apply eq_empty_of_forall_notMem
      intro i hi'
      obtain ⟨_,_,_,_,W,ht,L,hs⟩ := X.enabledBasic_choice P hi'
      exact D.no_high_regular h hi W ht L hs hh
    apply (A.sizes.regular_count h hi X P hh).2
    change 4 ≤ A.y16
    change 3 ≤ A.y16 at hh
    omega
  exact (X.regular_price_le P _ _).trans (by rw [h₀]; norm_num)

theorem high16 (hh : A.High) (hI : I ⊆ A.receive16) : Nonempty (A.Core16 K P I) := by
  have hn : 3 ≤ (C.baseTriangles A.short).card := hh.trans (A.counts16 h hi).2
  have hx := A.noLong16 h hi hn
  have hl : ¬A.Linked := by change ¬2 ≤ A.x16; omega
  have hj : ¬A.joint16 := fun h => by have := h.1; omega
  have htail : A.tails16 = 319/8 := by rw [tails16,ite_eq_right (by omega)]
  have hr : A.receive16 = C.basicTriangles A.long := by simp [receive16,hl,hh]
  rw [hr] at hI
  obtain ⟨hf,hg,_⟩ := A.arms h
  obtain ⟨Y,hy,ho,hp,hc⟩ := arm16 h K hf (hI.trans (C.basic_sub_full _))
  obtain ⟨Q,hQ,hF⟩ := regular16 h hi P hf
  have hY := (Rat.cast_le (K := ℝ)).mpr hp |>.trans
    (request16 (I := I) ((card_le_card hI).trans A.sizes.two.le))
  have hlong (σ : C.B → Fin 3) (c : V → Bool) (T : Edges V) (k : Sym2 V)
      (J : C.Incidence (X.entry i) T A.long k) (hun : ¬K.secured true σ c T)
      (hd : Disjoint T (Y c)) :
      T ∉ I ∧ (T ∈ A.ask16 ∨ T ∈ A.receive16 ∧ (X.ToRegular i T → X.fulfills i T Q true)) := by
    have hb : T ∈ C.basicTriangles A.long := by
      rcases (J.at_outer h.feasible hun).1 with ht|ht
      · exact J.basic ht
      have he : C.exteriorBases A.long = ∅ := card_eq_zero.mp hx
      exact (notMem_empty _ (he ▸ J.option ht)).elim
    exact ⟨fun hT => hc σ c _ hT hun hd,.inr ⟨hr.symm ▸ hb,fun _ => hF T hb⟩⟩
  by_cases ha : A.y16 = 3 ∧ A.single16
  · have hA : A.ask16 = C.basicTriangles A.short := by simp [ask16,hl,ha]
    have hres : A.reserve16 = 12 := by
      rw [reserve16,ite_eq_right hj,hA]
      have hh (T) (ht : T ∈ C.basicTriangles A.short) : A.limit16 T = 12 := by
        simp [limit16,ha.1,ha.2,ht,hx]
      rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,
        (show (C.basicTriangles A.short).card = 1 from A.sizes.short)]
      norm_num
    have hs : C.OnlySingles (X.entry i) A.short := ha.2
    have ht := all_lights (X.entry_single i) hg (hs.free h.feasible (X.entry_single i) hg)
    rw [card_exteriorOptions (X.entry_single i) hg,(show (C.exteriorBases A.short).card = 3 from ha.1)] at ht
    obtain ⟨R,_,hR,hfee,hu⟩ := TicketSite.light_receipt h.feasible (X.entry_single i) ht.1
    refine A.make16 h hi K P I R hR Q Y (hy.mono (by decide))
      (fun c e he => .inl (ho c e he)) ?_ ?_
    · have hfee' : R.fee ≤ 81/4 := by rw [hfee]; norm_num at ht; linarith only [ht.2]
      have hm := (Rat.cast_le (K := ℝ)).mpr hfee'
      have hq := X.regular_unit P A.atSite (A.sizes.regular_count h hi X P hh).1
      rw [hQ,hres,htail]
      norm_num at hm ⊢
      linarith only [hY,hm,hq]
    intro σ c T e k J hun hd
    rcases A.side16 J with rfl|rfl
    · rcases (J.at_outer h.feasible hun).1 with ht|ht
      · have hu := J.basic ht
        exact .inr ⟨fun hT => disjoint_left.mp (A.sides_disjoint h) (hI hT) hu,.inl (hA.symm ▸ hu)⟩
      exact .inl (hu K σ c _ (J.option ht) hun)
    exact .inr (hlong σ c T k J hun hd)
  have hres : A.reserve16 = 0 := by simp [reserve16,hj,ask16,hl,hh,ha]
  let Z := trigger16 A.short (crossing A.short)
  have hz : Cut.Reads 2 Z := (Cut.Reads.same A.short).by_one Z (fun _ _ h => by
    simp [Z,trigger16,crossing,h])
  have hZ : billed16 Z = 36 := by
    have he := h.feasible.occupied_edges (IsFeasible.single_sub (X.entry_single i) hg)
    unfold Z
    rw [triggered16,Tuza.Requests.cross_price he]
    norm_num
  refine A.make16 h hi K P I (TicketSite.nil C (X.entry_single i))
    (fun j => (notMem_empty _ j.property).elim) Q (fun c => Y c ∪ Z c)
    ((hy.binary hz).mono (by decide)) ?_ ?_ ?_
  · intro c e he
    rcases mem_union.mp he with he|he
    · exact .inl (ho c e he)
    unfold Z trigger16 at he
    split at he
    · exact .inl ((mem_singleton.mp he).symm ▸ hg)
    exact False.elim (notMem_empty _ he)
  · have hm := (Rat.cast_le (K := ℝ)).mpr (bought_union16 Y Z)
    rw [hZ] at hm
    rw [hQ,hres,htail,TicketSite.nil_fee]
    norm_num at hm ⊢
    linarith only [hY,hm,A.high_zero16 h hi P hh ha]
  intro σ c T e k J hun hd
  rcases A.side16 J with rfl|rfl
  · exact False.elim (disjoint_left.mp hd J.demand_mem
      (mem_union_right _ (by simp [Z,trigger16,crossing,(J.unpaid hun).1])))
  exact .inr (hlong σ c T k J hun (hd.mono_right subset_union_left))


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
