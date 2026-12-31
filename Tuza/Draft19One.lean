import Tuza.Draft19Alone
import Tuza.Draft22Shared

/-! ## §19. One unpaired contact on a prescribed subset of the draw

Conditional on the draw, buy the single edge on joint activation of
the two blue edges. Its scaled mean is one quarter of the permission's
weight. The purchase uses no block bits and at most four vertex bits. -/
namespace Tuza.ColorPlan.RegularIndex.Draft14
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    (X : C.RegularIndex) (h : IsOptimal (triangles G) F)
    (i : Fin (singleCount F)) (T : Edges V) (e : Sym2 V)
    (he : e ∈ X.entry i) (ht : T ∈ C.basicTriangles e)

include h he ht

theorem one_price (G' : Gate (ContactIndex V)) :
    ∃ (Y : Coin V → C.MarkBuy) (u : Coin V → C.MarkTally),
      (∀ s, C.MarkBound (Y s) (u s) 4 1) ∧
      (𝔼 s, C.tallyWeight (u s)) = (units G' : ℝ) / 4 ∧
      ∀ s (K : C.BlockKit) b σ c, G' b s → ¬ K.secured b σ c T →
        ¬Disjoint T (Y s b σ c) := by
  obtain ⟨H,f,hf,r,_,rfl⟩ := C.mem_basicTriangles.mp ht
  let A : Tuza.Requests.Purchase (ContactIndex V) V := Tuza.Requests.buy (fun b s c => G' b s ∧ act e f c) e
  refine ⟨fun s b _ c => A b s c,fun s b _ c => (A b s c).card,?_,?_,?_⟩
  · intro s
    apply MarkBound.exact_size
    intro σ
    have ha : Cut.Reads 4 (A true s) := by
      apply buy_local
      exact (act_local e f).map (fun p => G' true s ∧ p)
    exact ha.map Finset.card
  · rw [Draft19.expected_short C A]
    unfold A
    rw [bill_buy,gate_bill,Tuza.Requests.activation H]
    push_cast
    ring
  intro s K b σ c hg hn
  have hi := (X.mem _).mpr ⟨i,rfl⟩
  have ha := BlockKit.unpaid_act hn (C.single_edge_blue h.feasible hi he) (C.nonbase_blue hf)
  exact not_disjoint_iff.mpr ⟨e,by simp,mem_buy ⟨hg,ha⟩⟩

theorem one (G' : Gate (ContactIndex V)) (hg : units G' ≤ 48) :
    ∃ (Y : Coin V → C.MarkBuy) (u : Coin V → C.MarkTally),
      (∀ s, C.MarkBound (Y s) (u s) 4 1) ∧
      (𝔼 s, C.tallyWeight (u s)) ≤ 12 ∧
      ∀ s (K : C.BlockKit) b σ c, G' b s → ¬ K.secured b σ c T →
        ¬Disjoint T (Y s b σ c) := by
  obtain ⟨Y,u,hl,hp,hc⟩ := one_price X h i T e he ht G'
  refine ⟨Y,u,hl,?_,hc⟩
  have hh : (units G' : ℝ) ≤ 48 := by exact_mod_cast hg
  linarith only [hp,hh]

theorem one_tails :
    ∃ (Y : Coin V → C.MarkBuy) (u : Coin V → C.MarkTally),
      (∀ s, C.MarkBound (Y s) (u s) 4 1) ∧
      (𝔼 s, C.tallyWeight (u s)) = 11 ∧
      ∀ s (K : C.BlockKit) σ c, ¬ K.secured false σ c T →
        ¬Disjoint T (Y s false σ c) := by
  obtain ⟨Y,u,hl,hp,hc⟩ := one_price X h i T e he ht (fun b _ => b = false)
  refine ⟨Y,u,hl,?_,fun s K σ c => hc s K false σ c rfl⟩
  rw [hp,units,branches (fun b => 𝔼 _ : Coin V, Credits.bit (b = false))]
  norm_num

theorem one_split (d : ContactIndex V → Bool) :
    ∃ (Y : Coin V → C.MarkBuy) (u : Coin V → C.MarkTally),
      (∀ s, C.MarkBound (Y s) (u s) 4 1) ∧
      (𝔼 s, C.tallyWeight (u s)) = 9 ∧
      ∀ s (K : C.BlockKit) σ c, splitRule d T true s → ¬ K.secured true σ c T →
        ¬Disjoint T (Y s true σ c) := by
  obtain ⟨Y,u,hl,hp,hc⟩ := one_price X h i T e he ht (onHeads (splitRule d T))
  refine ⟨Y,u,hl,?_,fun s K σ c hg => hc s K true σ c ⟨rfl,hg⟩⟩
  rw [hp,split_heads]; norm_num

end
end Tuza.ColorPlan.RegularIndex.Draft14
