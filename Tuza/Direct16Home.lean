import Tuza.Direct16Designate
import Tuza.MultipleOneOrder
import Tuza.MultipleSpokeReceipt

/-! ## §16. The tails purchase and the heads ledger

The two-addition tails rule buys the pair of demands at its joint price.
With more additions the short arm is bought on crossing and the long
arm uses the marked-contact discount. Both cover every incidence. -/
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


def tails16 : ℚ :=
  if (C.baseTriangles A.short).card = 2 then 165/4 else 319/8

theorem tails_cap16 : A.tails16 ≤ 165/4 := by
  unfold tails16
  split <;> norm_num

theorem side16 (J : C.Incidence (X.entry i) T e k) : e = A.short ∨ e = A.long := by
  rw [A.atSite] at J
  exact MultipleLengths.where_paid A.vacant J

include h hi in
theorem home16 :
    ∃ B : (V → Bool) → (C.B → Fin 3) → Edges V,
      (∀ c σ T e k, C.Incidence (X.entry i) T e k → ¬K.secured false σ c T → ¬Disjoint T (B c σ)) ∧
      44 * (𝔼 c, 𝔼 σ, ((B c σ).card : ℚ)) ≤ A.tails16 := by
  unfold tails16
  split
  · rename_i hb
    obtain ⟨Z,hz,hq⟩ := A.sizes.two_tail h hb
    refine ⟨fun c _ => Z c,?_,by simpa using hq⟩
    intro c σ T e k J hn
    exact (hz c e (A.side16 J) T J.full).resolve_left (by
      rintro ⟨p,hp,ha⟩
      exact hn ⟨p,hp,.inl ha⟩)
  rename_i hn
  have hb : 3 ≤ (C.baseTriangles A.short).card := by
    have hh : 2 ≤ (C.baseTriangles A.short).card := A.sizes.bases
    omega
  let Z := trigger16 A.short (crossing A.short)
  have he := h.feasible.occupied_edges (IsFeasible.single_sub (X.entry_single i) (A.arms h).2.1)
  have hm : (𝔼 c, ((Z c).card : ℚ)) = 1/2 := by
    have hh := triggered16 A.short (crossing A.short)
    rw [Tuza.Requests.cross_price he] at hh
    change 72 * (𝔼 c, ((Z c).card : ℚ)) = _ at hh
    linarith only [hh]
  refine ⟨fun c σ => Z c ∪ K.payFull A.long σ c,?_,?_⟩
  · intro c σ T e k J hn hd
    rcases A.side16 J with rfl|rfl
    · exact disjoint_left.mp hd J.demand_mem
        (mem_union_left _ (by simp [Z,trigger16,crossing,(J.unpaid hn).1]))
    exact K.payFull_hits J σ c hn (hd.mono_right subset_union_right)
  have hq : (𝔼 c, 𝔼 σ, (((Z c ∪ K.payFull A.long σ c).card) : ℚ)) ≤
      (𝔼 c, ((Z c).card : ℚ)) + 𝔼 c, 𝔼 σ, ((K.payFull A.long σ c).card : ℚ) := by
    rw [← expect_add_distrib]
    refine expect_le_expect fun c _ => ?_
    rw [← Fintype.expect_const (ι := C.B → Fin 3) ((Z c).card : ℚ),← expect_add_distrib]
    exact expect_le_expect fun σ _ => by exact_mod_cast card_union_le _ _
  linarith only [A.sizes.tail_bill h hi K hb,hm,hq]

include h hi in
theorem make16 (I : Finset (Edges V)) (R : C.TicketSite (X.entry i)) (hr : R.DuoRoles)
    (Q : X.Orders) (Z : (V → Bool) → Edges V) (hl : Cut.Reads 21 Z)
    (ho : ∀ c, ∀ e ∈ Z c, e ∈ X.entry i ∨ e ∉ extended G F)
    (hp : (billed16 Z : ℝ) + (A.tails16 : ℝ) + X.totalOrders P Q + (R.fee : ℝ) +
        (A.reserve16 : ℝ) ≤ 86 + 39/4 * I.card)
    (hc : ∀ σ c T e k, C.Incidence (X.entry i) T e k →
      ¬K.secured true σ c T → Disjoint T (Z c) → R.Due T true c ∨ T ∉ I ∧
        (T ∈ A.ask16 ∨ T ∈ A.receive16 ∧ (X.ToRegular i T → X.fulfills i T Q true))) :
    Nonempty (A.Core16 K P I) := by
  obtain ⟨B,hB,hq⟩ := A.home16 h hi K
  let Y : C.MarkBuy := fun b σ c => if b then Z c else B c σ
  refine ⟨⟨R,hr,Q,Y,total16 C Y,?_,?_,fun _ => ho,?_⟩⟩
  · exact (MarkBound.exact_size (A := Y) fun _ => hl.map Finset.card).relax le_rfl (by norm_num)
  · unfold total16
    rw [C.tally_exact]
    have hh : markBill (C := C) Y ≤ billed16 Z + A.tails16 := by
      simp only [Y,markBill,↓reduceIte,Bool.false_eq_true,Fintype.expect_const,billed16]
      exact add_le_add le_rfl hq
    have ht := (Rat.cast_le (K := ℝ)).mpr hh
    rw [Rat.cast_add] at ht
    linarith only [hp,ht]
  rintro (_|_) σ c T e k J hn hd
  · exact False.elim (hB c σ T e k J hn hd)
  exact (hc σ c T e k J hn hd).imp_right (fun H => ⟨rfl,H⟩)

include h hi in
theorem regular16 (hf : f ∈ X.entry i) :
    ∃ Q : X.Orders, X.totalOrders P Q = X.regularPrice P (X.entry i) f ∧
      ∀ T ∈ C.basicTriangles f, X.fulfills i T Q true := by
  let E := X.regularBasic (X.entry i) f
  let Q := X.headOrders (X.entry i) f E h.feasible
  have he (z) (hz : z ∈ E) : ∃ g r, C.CommonContact (X.entry i) (X.single z) f g r := by
    obtain ⟨g,r,B,_⟩ := (mem_filter.mp hz).2
    exact ⟨_,_,B⟩
  refine ⟨Q,X.headOrders_total h hi P (X.entry i) f E h.feasible he,?_⟩
  intro T ht z g a r B w
  obtain ⟨rfl,hz⟩ := X.regular_target_basic h hf ht B
  have hv : z ∈ E ∧ ∃ t, C.CommonContact (X.entry i) (X.single z) a g t :=
    ⟨hz,r,B.1.swap⟩
  unfold Q headOrders
  rw [dite_eq_left hv]
  exact mem_union_right _ (mem_singleton_self _)

/- Buy on activation. The only possible purchase is the demand itself. -/
include h in
theorem arm16 (he : e ∈ X.entry i) {U : Finset (Edges V)} (hu : U ⊆ C.fullTriangles e) :
    ∃ Z : (V → Bool) → Edges V, Cut.Reads 7 Z ∧
      (∀ c, ∀ f ∈ Z c, f ∈ X.entry i) ∧ billed16 Z ≤ 72 * rate U.card ∧
      ∀ σ c T, T ∈ U → ¬K.secured true σ c T → ¬Disjoint T (Z c) := by
  have hb (T : U) : ∃ p ∈ T.val, C.Trial e p := by
    obtain ⟨T, ht⟩ := T
    obtain ⟨ht, p, hp, r, hr, rfl⟩ := C.mem_fullTriangles.mp (hu ht)
    exact ⟨p, by simp, hp, r, hr, ht⟩
  choose p hm hp using hb
  let L := univ.image p
  have D : C.Tests e L := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    exact hp x
  have hL : L.card ≤ U.card := card_image_le.trans (by simp)
  refine ⟨onDemand e L,D.demand_local,?_,?_,?_⟩
  · intro c f hf
    unfold onDemand at hf
    split at hf
    · exact (mem_singleton.mp hf).symm ▸ he
    exact False.elim (notMem_empty _ hf)
  · exact mul_le_mul_of_nonneg_left
      ((onDemand_mean D h.feasible (h.feasible.occupied_edges
        (IsFeasible.single_sub (X.entry_single i) he))).trans (duo_rate hL)) (by norm_num)
  intro σ c T ht hn
  have ht' : e ∈ T := by
    obtain ⟨_, _, _, _, _, rfl⟩ := C.mem_fullTriangles.mp (hu ht)
    simp
  have he' : Cut.same c e = false := Bool.eq_false_iff.mpr
    (fun hh => hn ⟨e, ht', .inl ⟨C.single_edge_blue h.feasible (X.entry_single i) he, hh⟩⟩)
  have hx : ¬Pass e L c := fun H => hn ⟨_, hm ⟨T, ht⟩, .inl
    ⟨(hp ⟨T, ht⟩).blue, H.2 _ (mem_image_of_mem _ (mem_univ _))⟩⟩
  exact not_disjoint_iff.mpr ⟨e, ht', by simp [onDemand, he', hx]⟩


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
