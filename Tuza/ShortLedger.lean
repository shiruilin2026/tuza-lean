import Tuza.ShortIndividual

/-! # The entire K ledger with simultaneous page selection (§15)
Only the singleton groups which have not been prepaid can make
referrals. Their red and spoke labels are matched. -/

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
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


namespace KLabels
variable {D : Finset (Finset (Sym2 V))} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (pre : Finset (Finset (Sym2 V)))
    (K : C.BlockKit) (X : C.RegularIndex) (P : X.Plans)

def budget (S : Finset (Sym2 V)) : ℝ :=
  86 + if S ∈ pre then (C.priceK S (L.long S) (L.short S) : ℝ) else 0

theorem budget_min (S : Finset (Sym2 V)) : 86 ≤ L.budget pre S := by
  unfold budget priceK
  split_ifs <;> norm_num

def referral (π : PageDraw V) (coin : Bool) (S T : Finset (Sym2 V)) (g : Sym2 V) : Prop :=
  S ∈ M.eligible pre ∧ g = L.long S ∧ coin = true ∧
    (∃ m i, C.KMember S (L.long S) (L.short S) m (L.spoke S) (L.red S) i ∧ shortPage i (L.spoke S) π) ∧
    T ∉ C.longObligations g (L.red S) ∧ (∃ U b t, C.PriorityJoin S U g b t ∧ T = {g,b,t})

def settles (A : Finset (Finset (Sym2 V))) (Y : PageDraw V → C.MarkBuy) (Q : PageDraw V → X.Orders) : Prop :=
  (𝔼 π, ((markBill (C := C) (Y π) : ℝ) + X.totalOrders P (Q π))) ≤ ∑ S ∈ A, L.budget pre S ∧
  ∀ π coin σ c, ∀ S ∈ A, ∀ T g k, C.Incidence S T g k → ¬K.secured coin σ c T →
    Disjoint T (Y π coin σ c) → L.referral M pre π coin S T g ∧
      ∀ z b t, C.PriorityJoin S (X.single z) g b t → T = {g,b,t} → ∀ w, g ∈ (Q π w z b).active coin

include h hinj

theorem label_settles (x : D.image M.label) :
    ∃ Y Q, L.settles M pre K X P (M.group x.val) Y Q := by
  have hn : 0 < (M.group x.val).card := by
    obtain ⟨S,hS,hx⟩ := mem_image.mp x.property
    exact card_pos.mpr ⟨S,mem_filter.mpr ⟨hS,hx⟩⟩
  by_cases hc : 2 ≤ (M.group x.val).card
  · obtain ⟨Y,hY,hcov⟩ := L.group_payment h M K hc
    refine ⟨fun _ => Y,fun _ => X.noRequests,?_,?_⟩
    · have hh := sum_le_sum (s := M.group x.val) fun S _ => L.budget_min pre S
      simp only [RegularIndex.totalOrders,X.no_incoming,sum_const_zero,add_zero,Fintype.expect_const]
      apply le_trans _ hh
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact_mod_cast hY
    intro π coin σ c S hS T g k H hu hd
    exact False.elim (hcov coin σ c S hS T g k H hu hd)
  obtain ⟨S,hs⟩ := card_eq_one.mp (show (M.group x.val).card = 1 by omega)
  have hx : S ∈ M.group x.val := by rw [hs]; simp
  obtain ⟨hS,he⟩ := mem_filter.mp hx
  obtain ⟨m,i,A⟩ := L.valid S hS
  obtain ⟨Y,Q,hY,hcov⟩ := A.individual_payment h hinj K X P (S ∈ pre)
  refine ⟨Y,Q,?_,?_⟩
  · rw [hs,sum_singleton]
    by_cases hp : S ∈ pre <;> simpa [budget,hp] using hY
  intro π coin σ c S' hs' T g k H hu hd
  have hs'' := mem_singleton.mp (hs ▸ hs' : S' ∈ ({S} : Finset _))
  subst S'
  obtain ⟨rfl,rfl,hp,hp',ht,hh,hq⟩ := hcov π coin σ c T g k H hu hd
  have hm : (M.group (M.label S)).card = 1 := by rw [he,hs,card_singleton]
  have hen : S ∈ M.eligible pre := by
    simp only [ShortGrouping.eligible,mem_filter]
    exact ⟨hS,hp,hm⟩
  exact ⟨⟨hen,rfl,rfl,⟨_,_,A,hp'⟩,ht,hh⟩,
    fun z b t J hj w => mem_union_right _ (hq z b t J hj w)⟩

theorem pool_settles : ∃ Y Q, L.settles M pre K X P D Y Q := by
  choose Y Q hq using L.label_settles h hinj M pre K X P
  let B := fun π => MarkBuy.pack (C := C) (fun x => Y x π)
  let H := fun π => X.combineOrders (fun x => Q x π)
  refine ⟨B,H,?_,?_⟩
  · have hh (π) :
        (markBill (C := C) (B π) : ℝ) + X.totalOrders P (H π) ≤
        ∑ x, ((markBill (C := C) (Y x π) : ℝ) + X.totalOrders P (Q x π)) := by
      rw [sum_add_distrib]
      refine add_le_add ?_ (X.combineOrders_price P _)
      rw [← Rat.cast_sum]
      exact Rat.cast_le.mpr (MarkBuy.pack_bound _)
    refine (expect_le_expect (s := univ) fun π _ => hh π).trans ?_
    rw [expect_sum_comm]
    refine (sum_le_sum (s := univ) fun x _ => (hq x).1).trans ?_
    change (∑ x ∈ (D.image M.label).attach, ∑ S ∈ M.group x.val, L.budget pre S) ≤ _
    rw [sum_attach _ (fun x => ∑ S ∈ M.group x, L.budget pre S)]
    exact le_of_eq (sum_fiberwise_of_maps_to (fun _ hS => mem_image_of_mem M.label hS) _)
  intro π coin σ c S hS T g k Ht hu hd
  let x : D.image M.label := ⟨M.label S,mem_image_of_mem _ hS⟩
  have hS' : S ∈ M.group x.val := mem_filter.mpr ⟨hS,rfl⟩
  have hr : Y x π coin σ c ⊆ B π coin σ c :=
    subset_biUnion_of_mem (fun i => Y i π coin σ c) (mem_univ x)
  obtain ⟨hr',hp⟩ := (hq x).2 π coin σ c S hS' T g k Ht hu (hd.mono_right hr)
  exact ⟨hr',fun z b t J hj w =>
    X.combineOrders_sub (fun i => Q i π) x w z b coin (hp z b t J hj w)⟩

omit hinj in
theorem no_conflict {π : PageDraw V} {coin : Bool}
    (A : L.referral M pre π coin S {f,g,t} f)
    (B : L.referral M pre π coin T {f,g,t} g)
    (J : C.PriorityJoin S T f g t) : False := by
  obtain ⟨hS,rfl,_,⟨_,_,H,hp⟩,h₁,_⟩ := A
  obtain ⟨hT,rfl,_,⟨_,_,L',hq⟩,h₂,_⟩ := B
  exact (H.toShortSpoke.matched_split h M pre hS hT (J.common h.feasible).ne rfl rfl
    L'.toShortSpoke J h₁ h₂ π).elim (fun hn => hn hp) (fun hn => hn hq)

end KLabels
end
end Tuza.ColorPlan
