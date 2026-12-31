import Tuza.FlexMatched

/-! # Keeping the net fee for both short exterior contacts -/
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


theorem extra_short_paid {W : Edges V} {q : ℚ} (b' : Bool)
    (hb : (C.baseTriangles s(u,x)).card = 2)
    (hx : (C.exteriorBases s(v,x)).card = 0)
    (hs : C.OnlySingles (tri u v x) s(u,x))
    (hW : W ∈ C.basicTriangles s(u,x)) (hn : b' = true ∨ ¬ X.promised i W)
    (hp : 131/2 + (C.exteriorBases s(u,x)).card*(13/2) +
       (if X.promised i W then 11 else 18) ≤ q) :
    X.HeadPaid K P D L b' i (↑q : ℝ) := by
  obtain ⟨hf,he',_⟩ := A.arms h
  have ht := all_lights A.single he' (hs.free h.feasible A.single he')
  rw [card_exteriorOptions A.single he',←he] at ht
  obtain ⟨R,hR,hr,_,hd⟩ := TicketSite.light_receipt h.feasible (X.entry_single i) ht.1
  obtain ⟨Y,hY,hq⟩ := (K.one_demand (h.feasible.occupied_edges (IsFeasible.single_sub A.single hf))).union
    (K.two_base_tail h A.single he' hb)
  have hv : C.basicTriangles s(v,x) ∪ C.exteriorBases s(v,x) ⊆ C.fullTriangles s(v,x) :=
    union_subset (C.basic_sub_full _) (fun _ ht => base_sub_full h.feasible C _ (mem_exteriorBases.mp ht).1)
  obtain ⟨Z,_,hc,hZ⟩ := duo_purchase h.feasible A.single hf hv
  have hcost := hc.trans (mul_le_mul_of_nonneg_left
    (duo_rate (card_union_le _ _)) (by norm_num))
  rw [A.two] at hcost
  rw [hx,add_zero,show 72 * rate 2 = 27 by decide +kernel] at hcost
  let M : C.MarkBuy := fun b σ c => if b then Z c else Y c σ
  have hm : markBill (C := C) M ≤ 131/2 := by
    simp only [M,markBill,Bool.false_eq_true,↓reduceIte,Fintype.expect_const]
    linarith only [hq,hcost]
  obtain ⟨ht,p,hp',r,_,rfl⟩ := C.mem_basicTriangles.mp (id hW)
  let W : Edges V := {s(u,x),p,r}
  obtain ⟨Q,hQ,hW'⟩ := X.designation_order h hinj P i W true
  let B : SplitPurchase V := Tuza.Requests.buy
    (fun b s c => denied (X.promiseGate D b' i W) b s ∧ act s(u,x) p c) s(u,x)
  refine ⟨R,fun _ => Q,fun _ s b σ c => M b σ c ∪ B b s c,?_,?_,hr.safe⟩
  · have hnet := hr.net_cap
    rw [hR] at hnet
    simp only [ClaimCost,Fintype.expect_const]
    have hh : Tuza.Requests.bill B + X.designationFee i W true ≤
        (if X.promised i W then 11 else 18) := by
      unfold B
      rw [bill_buy,gate_bill,units_denied,Tuza.Requests.activation ht]
      have hf' : 0 ≤ X.designationFee i W true := by unfold designationFee; split <;> norm_num
      have hg' := X.promise_gain D b' i W
      by_cases hP : X.promised i W
      · have hb' := hn.resolve_right (not_not.mpr hP)
        rw [ite_eq_left hP,hb',ite_eq_left rfl] at hg'
        rw [ite_eq_left hP,hb']
        linarith only [hg',hf']
      rw [ite_eq_right hP] at hg' ⊢
      linarith only [hg',hf']
    have h' := expect_le_expect (s := univ) fun s _ =>
      MarkBuy.union_bound (C := C) M (fun b _ c => B b s c)
    rw [expect_add_distrib,Fintype.expect_const,mark_splits (C := C)] at h'
    have hh' : (𝔼 s, markBill (C := C) (fun b σ c => M b σ c ∪ B b s c)) +
        X.designationFee i W true + R.netFee ≤ q := by
      change 131/2 + (C.exteriorBases s(u,x)).card*(13/2) +
        (if X.promised i W then 11 else 18) ≤ q at hp
      linarith only [hm,hh,h',hp,hnet]
    have hu := (Rat.cast_le (K := ℝ)).mpr hh'
    push_cast at hu
    linarith only [hu,hQ]
  intro w b σ c s T e k I _ hu ha
  have hh := I
  rw [he] at hh
  by_cases hshort : T ∈ C.basicTriangles s(u,x)
  · obtain rfl := card_le_one.mp A.short.le _ hshort _ hW
    have hq' : X.promiseGate D b' i W b s := by
      by_contra hn'
      have ht' := BlockKit.unpaid_act hu (C.single_edge_blue h.feasible A.single he')
        (C.nonbase_blue hp')
      exact disjoint_left.mp ha (by simp : s(u,x) ∈ _)
        (mem_union_right _ (mem_buy ⟨hn',ht'⟩))
    have hP : SinglePartner F (X.entry i) W := by rw [he]; exact hs _ hW
    exact (X.promise_use h D L b' (w := w) I hP (open_basic hW) (hW' b (.inl rfl)) hq').imp_right
      (fun h => h.imp_right Or.inr)
  have hdis := ha.mono_right subset_union_left
  cases b
  · exact (hY c σ T e k hh (by
      rcases where_paid hg hh with he|he
      · exact .inr ⟨he,(A.short_list (he ▸ I.full)).resolve_left hshort⟩
      exact .inl he) hu hdis).elim
  have hj := (I.at_outer h.feasible hu).1
  rcases where_paid hg hh with rfl|rfl
  · exact .inr (.inr (.inl (hd K σ c _ (I.option (hj.resolve_left fun hk => hshort (I.basic hk))) hu)))
  exact (hZ K σ c T (mem_union.mpr (hj.imp I.basic I.option)) hu hdis).elim

omit hinj in
private theorem extra_mark {a : ℝ}
    (H : ∀ K P L, X.MarkPageBill K P X.paidSitesAll L i a) :
    X.HeadPrices i a a 78 := by
  intro K P Z N
  have hh := X.claim_mark K P _ _ (H K P (X.reserveSelected Z N))
  exact ⟨X.direct_net K P _ _ _ hh (fun _ _ _ _ _ => id),X.paid_mark K P _ _ true hh le_rfl,
    X.assist_shared K P _ _ (X.shared_partial K P _ _
      (X.multiple_bases h K P _ _ he A hg) le_rfl)⟩

theorem extra_matched (hx : (C.exteriorBases s(v,x)).card = 0)
    (H : X.HeadPrices i (385/4) (385/4) 78) :
    X.HeadPrices i (751/8) (751/8) 78 ∨ X.HeadPrices i (183/2) (183/2) 78 ∨
    X.HeadPrices i (193/2) (193/2) 67 ∨ X.HeadPrices i (399/4) 90 67 ∨
    X.FlexPrices i (189/2) (385/4) (385/4) 78 := by
  by_cases hy : (C.exteriorBases s(u,x)).card ≤ 1
  · exact .inl (X.extra_mark h he A hg (fun K P L =>
      X.reserve_small h hinj K P _ _ he A hg hx hy))
  right
  by_cases hb : 3 ≤ (C.baseTriangles s(u,x)).card
  · exact .inl (X.extra_mark h he A hg (fun K P L =>
      X.reserve_few h hinj K P _ _ he A hg hx (by omega) (A.few hb).2))
  right
  rcases A.short_kind h with hsg|⟨p,r,B,hp⟩
  case inr =>
    right; right
    intro K P Z N
    refine ⟨.inr ?_,(X.prime_of_heads H K P Z N).2⟩
    have := (A.counts h hinj).2
    exact X.reserve_spoke_fine h hinj K P _ _ he A hg B hp (by omega)
  have hb' : (C.baseTriangles s(u,x)).card = 2 := by have := A.bases; omega
  have hy' : (C.exteriorBases s(u,x)).card = 2 := by have := (A.counts h hinj).2; omega
  obtain ⟨W,hW⟩ := card_eq_one.mp A.short
  have hw : W ∈ C.basicTriangles s(u,x) := by rw [hW]; simp
  by_cases hp : X.promised i W
  · right; left
    intro K P Z N
    have H := X.reserve_net_sub K P _ _ Z N (X.reserve_selected Z N)
      (X.direct_net K P _ _ (fun _ _ _ _ _ _ => False) (X.multiple_ordinary h hinj K P Z he A hg)
        (fun _ _ _ _ _ => id))
    have J := X.extra_short_paid h hinj K P X.paidSitesAll (X.reserveSelected Z N) he A hg
      (q := 90) true hb' hx hsg hw (.inl rfl) (by rw [ite_eq_left hp,hy']; norm_num)
    exact ⟨H,by simpa using J,X.reserve_assisted h hinj K P _ _ he A hg hsg⟩
  left
  intro K P Z N
  have J := X.extra_short_paid h hinj K P X.paidSitesAll (X.reserveSelected Z N) he A hg
    (q := 193/2) false hb' hx hsg hw (.inr hp) (by rw [ite_eq_right hp,hy']; norm_num)
  have H := X.paid_free K P _ _ J (fun _ _ _ _ _ _ => False) (fun _ _ _ _ _ => id)
  exact ⟨by simpa using H,by simpa using X.paid_net K P _ _ true H,
    X.reserve_assisted h hinj K P _ _ he A hg hsg⟩

end RegularIndex
end
end Tuza.ColorPlan
