import Tuza.Direct16Both

/-! ## §16. The linked case x = y = 2 -/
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


open Draft14 (merge merge_cost)
variable {I : Finset (Edges V)}

theorem linked_reserve16 (hl : A.Linked) : A.reserve16 = 0 := by
  have hj : ¬A.joint16 := fun h => by
    change 2 ≤ A.x16 at hl
    have := h.1
    omega
  simp [reserve16,hj,ask16,hl]

include h hi

theorem linked_both16 (hl : A.Linked) (hI : 2 ≤ I.card) : Nonempty (A.Core16 K P I) := by
  have hb := A.two16 h hi (Nat.le_trans (by decide : 1 ≤ 2) hl)
  obtain ⟨Z,hZ,ho,hc,hp⟩ := both16 A.sizes h hi hb hl
  refine A.make16 h hi K P I (TicketSite.nil C (X.entry_single i))
    (fun j => (notMem_empty _ j.property).elim) X.noRequests Z hZ ?_ ?_ ?_
  · rw [A.atSite]
    exact ho
  · rw [TicketSite.nil_fee,X.no_orders,A.linked_reserve16 hl]
    have hh := (Rat.cast_le (K := ℝ)).mpr hp
    have ht := (Rat.cast_le (K := ℝ)).mpr A.tails_cap16
    have hI' : (2:ℝ) ≤ I.card := by exact_mod_cast hI
    norm_num at hh ht ⊢
    linarith only [hh,ht,hI']
  intro σ c T e k J hn hd
  have ho' : C.outerCovered e c (Z c) := (A.side16 J).elim
    (fun he => he.symm ▸ (hc c).1) (fun he => he.symm ▸ (hc c).2)
  exact False.elim (outer_paid h K J ho' hn hd)

theorem linked_one16 (hl : A.Linked)
    (hf : f ∈ X.entry i) (hg : g ∈ X.entry i)
    (hd : ∀ T e k, C.Incidence (X.entry i) T e k → e = f ∨ e = g)
    (hs : C.OnlySingles (X.entry i) g) (hU : C.basicTriangles g ⊆ A.localContacts)
    (hen : (X.enabledBasic P (X.entry i) g).card ≤ 1)
    (hx : (C.basicTriangles f).card + (C.exteriorBases f).card ≤ 4)
    (hy : (C.exteriorBases g).card ≤ 2)
    (hI : I.Nonempty) (hn : ∀ T ∈ C.basicTriangles g, T ∉ I) : Nonempty (A.Core16 K P I) := by
  have hs' := X.entry_single i
  have ht := all_lights hs' hg (hs.free h.feasible hs' hg)
  rw [card_exteriorOptions hs' hg] at ht
  obtain ⟨R,_,hr,hq,hu⟩ := TicketSite.light_receipt h.feasible hs' ht.1
  have hv : C.basicTriangles f ∪ C.exteriorBases f ⊆ C.fullTriangles f :=
    union_subset (C.basic_sub_full _) (fun _ ht =>
      base_sub_full h.feasible C _ (mem_exteriorBases.mp ht).1)
  obtain ⟨Z,hZ,ho,hp,hc⟩ := arm16 h K hf hv
  obtain ⟨Q,hQ,hF⟩ := regular16 h hi P hg
  refine A.make16 h hi K P I R hr Q Z (hZ.mono (by decide))
    (fun c e he => .inl (ho c e he)) ?_ ?_
  · have hprice : billed16 Z ≤ 135/4 := hp.trans ((mul_le_mul_of_nonneg_left
        (duo_rate ((card_union_le _ _).trans hx)) (by norm_num)).trans (by decide +kernel))
    have hext : ((C.exteriorBases g).card : ℚ) ≤ 2 := by exact_mod_cast hy
    have hfee : R.fee ≤ 27/2 := by rw [hq]; linarith only [ht.2,hext]
    have ht := (Rat.cast_le (K := ℝ)).mpr A.tails_cap16
    have hp := (Rat.cast_le (K := ℝ)).mpr hprice
    have hfee := (Rat.cast_le (K := ℝ)).mpr hfee
    have hi' : (1:ℝ) ≤ I.card := by exact_mod_cast card_pos.mpr hI
    rw [A.linked_reserve16 hl,hQ]
    norm_num at ht hp hfee ⊢
    linarith only [ht,hp,hfee,hi',X.regular_unit P rfl hen]
  intro σ c T e k J hJ hm
  have ha := (J.at_outer h.feasible hJ).1
  rcases hd T e k J with rfl|rfl
  · exact False.elim (hc σ c _ (mem_union.mpr (ha.imp J.basic J.option)) hJ hm)
  rcases ha with hA|hA
  · have hb := J.basic hA
    exact .inr ⟨hn T hb,.inr ⟨by simpa [receive16,hl] using hU hb,fun _ => hF T hb⟩⟩
  exact .inl (hu K σ c T (J.option hA) hJ)

theorem linked16 (he : A.eligible16) (hl : A.Linked) : Nonempty (A.Core16 K P I) := by
  have hb := A.two16 h hi (Nat.le_trans (by decide : 1 ≤ 2) hl)
  have hs : A.single16 := he hb
  have hs' : C.OnlySingles (X.entry i) A.long := fun _ => A.haveLong h
  obtain ⟨hf,hg,_⟩ := A.arms h
  obtain ⟨hxy,hy⟩ := A.counts16 h hi
  have hy' : A.y16 ≤ 2 := hy.trans hb.le
  have hx' : A.x16 ≤ 2 := hxy.trans hy'
  have H : C.DoubleLinked (X.entry i) A.long A.short := by
    rw [A.atSite]
    exact A.sizes.double h hi hl
  have hn := H.enabled h hi X P
  have hm := H.flip.enabled h hi X P
  rcases I.eq_empty_or_nonempty with rfl|hI
  · obtain ⟨Q,hQ,hq⟩ := regular16 h hi P hf
    obtain ⟨R,hR,hr⟩ := regular16 h hi P hg
    refine A.lightCore16 h hi K P hs (merge X Q R) ?_ ?_
    · have hs : (A.x16:ℝ) + A.y16 ≤ 4 := by exact_mod_cast (show A.x16 + A.y16 ≤ 4 by omega)
      rw [A.linked_reserve16 hl]
      norm_num
      linarith only [merge_cost X P Q R,hQ,hR,hs,X.regular_unit P rfl hn,X.regular_unit P rfl hm]
    intro T ht
    refine .inr ⟨by simpa [receive16,hl] using ht,?_⟩
    rcases mem_union.mp ht with ht|ht
    · exact X.fulfill_lift (B := fun b : Bool => if b then Q else R) true (hq T ht)
    exact X.fulfill_lift (B := fun b : Bool => if b then Q else R) false (hr T ht)
  by_cases hf' : ∀ T ∈ C.basicTriangles A.long, T ∉ I
  · exact A.linked_one16 h hi K P hl hg hf (fun _ _ _ J => A.side16 J) hs'
      subset_union_left hn (Nat.add_le_add (le_trans A.sizes.short.le (by decide : 1 ≤ 2)) hy')
      hx' hI hf'
  by_cases hg' : ∀ T ∈ C.basicTriangles A.short, T ∉ I
  · exact A.linked_one16 h hi K P hl hf hg (fun _ _ _ J => (A.side16 J).symm) hs
      subset_union_right hm (Nat.add_le_add A.sizes.two.le hx') hy' hI hg'
  push Not at hf' hg'
  obtain ⟨T,ht,ht'⟩ := hf'
  obtain ⟨R,hr,hr'⟩ := hg'
  apply A.linked_both16 h hi K P hl
  exact one_lt_card_iff.mpr ⟨T,R,ht',hr',fun he =>
    disjoint_left.mp (A.sides_disjoint h) ht (he.symm ▸ hr)⟩


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
