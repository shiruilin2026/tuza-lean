import Tuza.ThirdPurchases

/-! # Local budgets for the third-demand cases (§17)

The named prices in the hypotheses are the transfers and tickets
quoted to this single. The direct purchases use the sampled vertex bits.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit)
open scoped Classical BigOperators
noncomputable section

include h in
theorem common_red_cost (hs : {S} ∈ F) (he : e ∈ S) (hf : f ∈ S) (hne : e ≠ f)
    (ht : {e,a,r} ∈ triangles G) (hu : {f,b,r} ∈ triangles G) (hr : C.Red r) :
    mass (fun c => act e a c ∨ act f b c) = 3/8 := by
  apply Tuza.Requests.either ht hu
  intro hh
  have hm : e ∈ ({f,b,r} : Finset _) := by rw [← hh]; simp
  rw [mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with hh|rfl|rfl
  · exact hne hh
  · obtain ⟨_,hk⟩ := C.tag_of_red hr
    exact C.tagged_partner_out h.feasible hs hf hu hk he
  exact C.red_out h.feasible hr (IsFeasible.single_sub (C.single_ordinary hs) he)

namespace ThirdGrowth
variable (A : C.ThirdGrowth S f g m r) (H : C.SideBase S f m a d s)
    (ho : s ∉ extended G F) (J : C.SideBase S f g b l t)
include A h

/-- Without J both uses of r are paid directly. The direct
price for s is on tails only. -/
theorem different_none (H : C.SideBase S f m a d s) (hA : {g,p,r} ∈ triangles G)
    (hB : {f,q,r} ∈ triangles G) (hC : {f,k,s} ∈ triangles G) {ticket : ℚ} (hh : ticket ≤ 27/4) :
    116 * mass (fun c => act g p c ∨ act f q c) +
    44 * mass (fun c => act f k c ∨ act m a c) + ticket + 72 * mass (act f k) ≤ 339/4 := by
  rw [common_red_cost h A.single A.second A.first A.fg.symm hA hB
        (.inl A.basic.1 : C.Red r),
      common_red_cost h A.single A.first A.last A.fm hC H.triangle H.red,
      Tuza.Requests.activation hC]
  linarith

/-- The long-demand substitution is valid both for a light ticket
and a conditional ticket costing at most five. -/
theorem different_long (H : C.SideBase S f m a d s) (ho : s ∉ extended G F)
    (hn : s ≠ r) (J : C.SideBase S g f b l t) (hC : {f,k,s} ∈ triangles G)
    {pair ticketH ticketJ : ℚ} (hp : pair ≤ 28) (hh : ticketH ≤ 27/4)
    (hj : ticketJ ≤ 27/4 ∨ ticketJ ≤ 5) :
    pair + ticketH + 72 * mass (act f k) + ticketJ +
    44 * (𝔼 c, ((shortTail f k m a b s c).card : ℚ)) ≤ 337/4 := by
  have hn' : ({f,k,s} : Finset _) ≠ {m,a,s} := by
    intro he
    have hm : f ∈ ({m,a,s} : Finset _) := by rw [← he]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with hh|rfl|rfl
    · exact A.fm hh
    · exact H.contact.miss h.feasible A.single A.first rfl
    exact ho (mem_union_left _ (IsFeasible.single_sub A.single A.first))
  have ht := shortTail_cost hC H.triangle J.triangle hn' (A.long_saving h H ho hn J hC)
  rw [Tuza.Requests.activation hC]
  rcases hj with hj|hj <;> linarith

include H ho J hinj
/-- For the exterior J case the designation at B cannot require
the fee for a dispensable opposite. The marked case allows twelve
at each of the three designations. -/
theorem different_short (hn : s ≠ r) (hA : {g,p,r} ∈ triangles G)
    (B : C.CommonContact S T f q r) (hC : {f,k,s} ∈ triangles G)
    {ticketH ticketJ feeA feeB feeC : ℚ} (hh : ticketH ≤ 27/4)
    (fees : (ticketJ ≤ 0 ∧ feeA ≤ 12 ∧ feeB ≤ 12 ∧ feeC ≤ 12) ∨
      (ticketJ ≤ 27/4 ∧ feeA ≤ 43/4 ∧ (¬ C.Dispensable T {f,q,r} → feeB ≤ 9) ∧ feeC ≤ 43/4)) :
    44 * (𝔼 c, ((shortTail g p f q b r c).card : ℚ)) +
    44 * mass (fun c => act f k c ∨ act m a c) +
    ticketH + ticketJ + feeA + feeB + feeC ≤ 341/4 := by
  have hb := (A.short_cost h H ho J hA A.first A.fg.symm B.triad).1
  rw [common_red_cost h A.single A.first A.last A.fm hC H.triangle H.red]
  rcases fees with ⟨_,_,_,_⟩|⟨_,_,hf,_⟩
  · linarith
  have hB := hf (A.different_required h hinj H ho hn J B)
  linarith

omit H ho hinj
variable (U : C.SideBase S f m a d r) (hA : {g,p,r} ∈ triangles G)
include U hA

theorem shared_mark (D : C.Tests f R) :
    22 + 116 * mass (fun c => act g p c ∨ act m a c) + 44 * mass (act g b) +
    (72 * mass (longTake f R) - 39/4 * R.card) ≤ 339/4 := by
  have he := triangle_subset_edges G ((h.feasible.valid _ A.single).subset
    (mem_singleton_self _)) A.first
  rw [common_red_cost h A.single A.second A.last A.gm hA U.triangle U.red,
    Tuza.Requests.activation J.triangle]
  linarith only [longTake_net h.feasible he D]

theorem shared_price {ticketH ticketJ feeA net : ℚ} (hh : ticketH ≤ 27/4)
    (hj : ticketJ ≤ 27/4) (ha : feeA ≤ 12) (hf : net ≤ 55/4) :
    22 + 44 * (𝔼 c, ((shortTail g p m a b r c).card : ℚ)) +
      ticketH + ticketJ + feeA + net ≤ 86 := by
  linarith only [hh,hj,ha,hf,(A.short_cost h U A.basic.1 J hA A.last A.gm U.triangle).1]

theorem shared_spoke_price {ticketH ticketJ net : ℚ} (hh : ticketH ≤ 15/2)
    (hj : ticketJ ≤ 15/2) (hf : net ≤ 51/4) :
    22 + 116 * (𝔼 c, ((shortSpoke g p m a b r c).card : ℚ)) +
      ticketH + ticketJ + net ≤ 86 := by
  linarith only [hh,hj,hf,(A.short_cost h U A.basic.1 J hA A.last A.gm U.triangle).2]

theorem shared_paid (D : C.Tests f R) {ticketH ticketJ feeA price : ℚ} (hh : ticketH ≤ 27/4)
    (hj : ticketJ ≤ 27/4) (ha : feeA ≤ 12) (hp : price ≤ 5) :
    22 + 44 * (𝔼 c, ((shortTail g p m a b r c).card : ℚ)) +
      ticketH + ticketJ + feeA + (72 * mass (longTake f R) - 39/4 * R.card + price) ≤ 86 := by
  have he := triangle_subset_edges G ((h.feasible.valid _ A.single).subset
    (mem_singleton_self _)) A.first
  exact A.shared_price h J U hA hh hj ha (by linarith only [hp,longTake_net h.feasible he D])

/-- This includes the tight case where the two conditional tickets
cost 7.5 each and the permission grants exactly half of heads. -/
theorem shared_fair {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (W : C.CommonContact S T f q t) (D : C.Tests f R) (permit : Ω → Prop)
    (hp : 1/2 ≤ 𝔼 ω, bit (permit ω)) {ticketH ticketJ : ℚ} (hh : ticketH ≤ 15/2)
    (hj : ticketJ ≤ 15/2) :
    22 + 116 * (𝔼 c, ((shortSpoke g p m a b r c).card : ℚ)) +
      ticketH + ticketJ +
      (72 * (𝔼 ω, mass (permittedTake f q R permit ω)) - 39/4 * R.card) ≤ 86 := by
  have he := triangle_subset_edges G W.triad (by simp : f ∈ _)
  have L : C.Trial f q := ⟨C.single_edge_blue h.feasible W.second W.right,t,W.red,W.triad⟩
  exact A.shared_spoke_price h J U hA hh hj (permittedTake_net h.feasible he D L permit hp)

end ThirdGrowth
end
end Tuza.ColorPlan
