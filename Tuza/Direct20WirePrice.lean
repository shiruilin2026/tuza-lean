import Tuza.Direct20Wire

/-! ## The price of a single call and the duty it buys -/
namespace Tuza.ColorPlan.RegularIndex.Draft14.Direct20
open Finset Sym2 FullCut Tuza.Requests
open Credits (bit)
open Credits.Priority (key wins_pair)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {K : C.BlockKit} {P : X.Plans}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {S T W Z : Edges V} {e f g p r k t : Sym2 V} {i j : Fin (singleCount F)}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {w : JointDraw V} {s : Coin V}

namespace Wire
variable (W : Wire X) {a : C.scarceSites}


def recipient (z : Call X T) : Tuza.Requests.Neighbor :=
  if ha : X.entry z.j ∈ C.scarceSites then
    let a : C.scarceSites := ⟨_,ha⟩
    if W.active a T then (W.Y.rate a).shortNeighbor (W.reds a).card else .protectedEnd
  else if X.entry z.j ∈ X.fanMembers then
    if z.f = W.long (X.entry z.j) then .longY else .protectedEnd
  else if z.f = W.L.long (X.entry z.j) then .longK else .protectedEnd

def neighbor (_h : IsOptimal (triangles G) F) (T : Edges V) : Tuza.Requests.Neighbor :=
  if hp : Nonempty (Call X T) then W.recipient (Classical.choice hp) else .protectedEnd

def charge (h : IsOptimal (triangles G) F) (T : Edges V) : ℝ :=
  (routine (W.neighbor h T)).transfer

include h
theorem neighbor_eq (z : Call X T) : W.neighbor h T = W.recipient z := by
  rw [neighbor,dite_eq_left (show Nonempty (Call X T) from ⟨z⟩)]
  exact congrArg (fun q : Call X T => W.recipient q) (Call.unique h _ z)

theorem price_scarce (z : Call X T) (he : X.entry z.j = a.val) :
    W.neighbor h T = if W.active a T then (W.Y.rate a).shortNeighbor (W.reds a).card
      else .protectedEnd := by
  have ha : X.entry z.j ∈ C.scarceSites := he.symm ▸ a.property
  rw [W.neighbor_eq h z,recipient,dite_eq_left ha]
  dsimp only
  rw [show (⟨_,ha⟩ : C.scarceSites) = a from Subtype.ext he]

theorem price_fan (z : Call X T) (hy : X.entry z.j ∈ X.fanMembers) :
    W.neighbor h T = if z.f = W.long (X.entry z.j) then .longY else .protectedEnd := by
  rw [W.neighbor_eq h z,recipient,dite_eq_right (mem_sdiff.mp hy).2,ite_eq_left hy]

theorem price_K (z : Call X T) (hk : X.entry z.j ∈ X.shortMembers) :
    W.neighbor h T = if z.f = W.L.long (X.entry z.j) then .longK else .protectedEnd := by
  have hy : X.entry z.j ∉ X.fanMembers :=
    fun hm => disjoint_left.mp X.no_repeat (mem_sdiff.mp hm).1 (mem_sdiff.mp hk).1
  rw [W.neighbor_eq h z,recipient,dite_eq_right (mem_sdiff.mp hk).2,ite_eq_right hy]

theorem kind (T : Edges V) :
    W.neighbor h T = .protectedEnd ∨ W.neighbor h T = .longY ∨ W.neighbor h T = .longK ∨
    ∃ a : C.scarceSites, W.neighbor h T = (W.Y.rate a).shortNeighbor (W.reds a).card := by
  by_cases hT : Nonempty (Call X T)
  case neg => exact .inl (by simp [neighbor,hT])
  obtain ⟨z⟩ := hT
  rcases mem_union.mp z.main with hy|hs
  · rw [W.price_fan h z hy]; split <;> simp
  rcases mem_union.mp hs with ha|hk
  · let a : C.scarceSites := ⟨_,ha⟩
    rw [W.price_scarce h z (a := a) rfl]
    split
    · exact .inr (.inr (.inr ⟨a,rfl⟩))
    exact .inl rfl
  rw [W.price_K h z hk]; split <;> simp

theorem bounds (T : Edges V) : 0 ≤ W.charge h T ∧ W.charge h T ≤ 12 := by
  unfold charge
  rcases W.kind h T with he|he|he|⟨a,he⟩
  · norm_num [he,routine]
  · norm_num [he,routine]
  · norm_num [he,routine]
  rw [he]
  exact_mod_cast ScarceRate.short_bounds (W.reds a).card (W.Y.rate a)

theorem restricted_price (T : Edges V) :
    ((restricted (W.neighbor h T)).transfer : ℝ) = W.charge h T := by
  unfold charge
  rcases W.kind h T with he|he|he|⟨a,he⟩ <;> rw [he] <;> try rfl
  cases W.Y.rate a <;> rfl

theorem listed (z : Call X T) (ht : T ∈ W.U) :
    ∃ t : W.requests, W.dest t = X.entry z.j ∧ (W.get t).e = z.e ∧
      (W.get t).f = z.f ∧ (W.get t).r = z.r ∧ t.val = T := by
  let t : W.requests := ⟨T,mem_filter.mpr ⟨ht,⟨z⟩⟩⟩
  have he : W.get t = z := Call.unique h _ _
  refine ⟨t,?_⟩
  unfold dest
  rw [he]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem marked (z : Call X T) (ht : T ∈ W.U) (he : X.entry z.j = a.val)
    (ha : W.active a T) : z.r ∈ W.reds a := by
  obtain ⟨t,hd,_,_,hr,ht'⟩ := W.listed h z ht
  exact mem_image.mpr ⟨t,mem_filter.mpr ⟨(W.in_site t).mpr (hd.trans he),ht'.symm ▸ ha⟩,hr⟩

theorem paid (z : Call X T) (ht : T ∈ W.U) : ¬(W.policy h).refers P w z.i T := by
  intro hh
  have hm := ((W.policy h).same h z.joined.flip (w := w) (P := P)
    (by rw [insert_comm,←z.eq]; exact hh)).2
  obtain ⟨t,hd,he,hf,hr,ht'⟩ := W.listed h z ht
  rcases mem_union.mp z.main with hy|hs
  · obtain ⟨hl,htest⟩ := (W.policy h).fan_miss hy hm
    exact htest (mem_image.mpr ⟨t,mem_filter.mpr ⟨(W.in_site t).mpr hd,hf.trans hl⟩,he⟩)
  rcases mem_union.mp hs with hs|hk
  · let a : C.scarceSites := ⟨_,hs⟩
    obtain ⟨_,hq,hn⟩ := (W.policy h).scarce (a := a) hm
    apply hq
    refine W.marked h z ht (a := a) rfl ?_
    by_cases hs' : W.Y.rate a = .split
    case neg => exact .inl hs'
    refine .inr (by_contra fun hn' => hn ?_)
    rw [Policy.duty,ScarceTable.obligation,show (W.policy h).Y.rate a = .split from hs',
      ScarceRate.demand,insert_comm,←z.eq]
    exact .inl hn'
  obtain ⟨he',hl,_⟩ := (W.policy h).short hk hm
  simp only [ShortGrouping.eligible,mem_filter] at he'
  exact he'.2.1 (mem_union_left _ (mem_union_right _ (mem_filter.mpr
    ⟨hk,t,mem_filter.mpr ⟨(W.in_site t).mpr hd,hf.trans hl⟩⟩)))

end Wire
end
end Tuza.ColorPlan.RegularIndex.Draft14.Direct20
