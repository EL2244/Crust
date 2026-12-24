import Ledger.MadeNotes
import Ledger.CreditedCoverage
/-! For injective H: the ring lemmas without the premise V4. -/
namespace PrunedLedger
variable {P : Params} {H : Hash Nat}
/-- True holds the place of V4 -/
abbrev RingW (P : Params) (H : Hash Nat) (an : Nat) (Y : WForm) : Prop := N1 P Y.toForm ∧ ∀ j < Y.eff.c,
  V1 H (Y.inst P an j) (Y.v j) ∧ V2 H (Y.inst P an j) (Y.v j) ∧ V3 P H (Y.inst P an j) (Y.v j) ∧ True ∧
  V5 P H (Y.inst P an j) (Y.v j) ∧ V6 H (Y.inst P an j) (Y.v j) ∧ V7 P H (Y.v j) ∧
  V8 P H (Y.inst P an j) (Y.v j)
theorem RingW.desc {an Y j} (h : RingW P H an Y) (hj : j < Y.eff.c) : (Y.op P H j).desc H = Y.eff.a j := by
  have := (h.2 j hj).2.2.1.2
  simp only [Form.inst] at this
  rw [← this, WForm.op]; congr 2
  · split <;> simp
  · split <;> simp_all
theorem RingW.prev (hH : Inj H) {an Y j} (h : RingW P H an Y) (hj : j < Y.eff.c) :
    (Y.v j).prev = Y.op P H ((j + Y.eff.c - 1) % Y.eff.c) := by
  rw [← Opening.desc_inj hH, h.desc (Nat.mod_lt _ (by omega))]; exact (h.2 j hj).2.1.2.2
theorem RingW.prev_succ (hH : Inj H) {an Y j} (h : RingW P H an Y) (hj : j + 1 < Y.eff.c) :
    (Y.v (j + 1)).prev = Y.op P H j := by
  rw [h.prev hH hj, show j + 1 + Y.eff.c - 1 = j + Y.eff.c by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
theorem RingW.prev_zero (hP : P.Ok) (hH : Inj H) {an Y} (h : RingW P H an Y) :
    (Y.v 0).prev = Y.op P H (Y.eff.c - 1) := by
  have := h.1.c_pos hP
  rw [h.prev hH this, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
theorem RingW.cellPairs {an Y j} (h : RingW P H an Y) (hj : j < Y.eff.c) :
    chunk P Y.pairs j = (Y.v j).acts.map (·.pair H (Y.v j).ρ Y.e) := (h.2 j hj).2.2.2.2.2.1
/-- V6 for the whole form -/
theorem RingW.pairs (hP : P.Ok) {an Y} (h : RingW P H an Y) : Y.pairs =
    (List.range Y.eff.c).flatMap fun j => (Y.v j).acts.map (·.pair H (Y.v j).ρ Y.e) := by
  rw [← chunks_eq (h.1.le_cC hP)]
  exact List.flatMap_congr fun j hj => h.cellPairs (List.mem_range.1 hj)
theorem RingW.acts_len (hP : P.Ok) {an Y} (h : RingW P H an Y) : Y.acts.length = Y.eff.n := by
  rw [← h.1.2.2.1, h.pairs hP]; simp [WForm.acts, List.length_flatMap]
theorem RingW.last (hP : P.Ok) {an Y} (h : RingW P H an Y) : Y.fee ≤ Y.last.cap ∧ Y.last.cap ≤ Y.last.w ∧
    Y.last.w ≤ P.M ∧ Y.cms = Y.change.cm H := by
  have hc := h.1.c_pos hP
  have := (h.2 (Y.eff.c - 1) (by omega)).2.2.2.2.1.2.2 (Y.fee, Y.cms)
    (by simp [Form.inst]; omega)
  exact this

/-- all cells together have net vb -/
theorem RingW.net (hP : P.Ok) (hH : Inj H) {an Y} (h : RingW P H an Y) :
    ((List.range Y.eff.c).map Y.net).sum = Y.eff.vb := by
  have hc := h.1.c_pos hP
  have key : ∀ j < Y.eff.c, (((Y.op P H j).σ : Int) - ((Y.op P H (Y.eff.c - 1)).σ - Y.eff.vb +
      ((List.range (j + 1)).map Y.net).sum)) % 2 ^ 64 = 0 := by
    intro j hj
    induction j with
    | zero =>
      rw [← h.prev_zero hP hH]
      simp only [WForm.op, Cell.opening, WForm.net, List.range_succ, List.range_zero, List.nil_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, if_true]
      omega
    | succ j ih =>
      have := ih (by omega)
      rw [← h.prev_succ hH hj] at this
      rw [List.range_succ, List.map_append, List.sum_append]
      generalize (Y.op P H (Y.eff.c - 1)).σ = s at *
      simp only [WForm.op, Cell.opening, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        if_neg (Nat.succ_ne_zero j)]
      rw [show (Y.v (j+1)).net (decide (j + 1 + 1 = Y.eff.c)) = Y.net (j+1) from rfl]
      omega
  have k := key (Y.eff.c - 1) (by omega)
  have s := Y.net_sum (Y.eff.c - 1) (by omega)
  rw [show Y.eff.c - 1 + 1 = Y.eff.c by omega] at k s
  rw [if_pos rfl] at s
  have b := net_abs (M := P.M) Y.acts (by
    intro a ha; simp only [WForm.acts, List.mem_flatMap, List.mem_range] at ha
    obtain ⟨j, hj, ha⟩ := ha; exact (h.2 j hj).2.2.2.2.1.1 a ha)
  rw [h.acts_len hP] at b
  have b2 := Nat.mul_le_mul_right P.M h.1.2.1
  have b3 := hP.M; rw [Nat.add_mul] at b3
  have b4 := (h.last hP).2.2.1
  have b5 := h.1.2.2.2.2
  change _ = (Y.acts.map Act.net).sum - Y.last.w at s
  omega
theorem RingW.bal (hP : P.Ok) (hH : Inj H) {an Y} (h : RingW P H an Y) : Bal H Y := by
  have hc := h.1.c_pos hP
  have k := h.net hP hH
  have s := Y.net_sum (Y.eff.c - 1) (by omega)
  rw [show Y.eff.c - 1 + 1 = Y.eff.c by omega, if_pos rfl, flat_net (H := H)] at s
  unfold Bal WForm.ins WForm.outs WForm.last; omega

theorem val_map {α β} (v : β → Nat) (f : α → β) (l : List α) : val v (l.map f) = val (v ∘ f) l := by
  unfold val; rw [List.map_map]
theorem covers_weak (hP : P.Ok) (hH : Inj H) (ch : WChain) (Ns) : CoversWeak P H ch Ns := by
  intro h n4 c n
  have R : ∀ x ∈ forms ch, RingW P H (anchor P H (ch.pub.take x.2.ℓ)) x.2 := fun x hx =>
    ⟨(h x hx).1, fun j hj => have v := (h x hx).2.2 j hj; ⟨v.1, v.2.1, v.2.2.1, trivial, v.2.2.2⟩⟩
  have B : Base P H ch := ⟨fun x hx => (h x hx).2.1, n4, fun x hx => (R x hx).pairs hP,
    fun x hx => ((R x hx).last hP).2.2.2,
    fun x hx j hj => have v := (R x hx).2 j hj; ⟨v.1, v.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2⟩,
    fun x hx => (R x hx).bal hP hH⟩
  let mp := (forms ch).flatMap fun x => (x.2.makes H).map fun t => (x.1, t)
  have mm : ∀ x ∈ forms ch, ∀ t ∈ x.2.makes H, (x.1, t) ∈ mp := fun x hx t m =>
    List.mem_flatMap.2 ⟨x, hx, List.mem_map_of_mem m⟩
  have e : mp.map (·.2) = made H ch := by simp [mp, made, List.map_flatMap, Function.comp_def]
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice (r := fun (N : Full Nat) (i : Nat) => N ∈ Ns → (i, N.tri H) ∈ mp)
    fun N => by
      by_cases m : N ∈ Ns
      · obtain ⟨x, hx, k⟩ := mem_made.1 ((B.leaf_iff hH).1 (c N m).1); exact ⟨_, fun _ => mm x hx _ k⟩
      · exact ⟨0, fun k => absurd k m⟩
  have s : (((sp ch).map fun a => (index P a.2.2.π, a.2.1.tri H)) ++
      Ns.map fun N => (g N, N.tri H)).Subperm mp := by
    refine List.Nodup.subperm (List.nodup_append.2 ⟨List.pairwise_map.2 ((B.spend_window_base hP hH).imp_of_mem
      fun {a b} ha _ l e => ?_), n.of_map.map fun _ _ e => (Full.tri_inj hH).1 (congrArg Prod.snd e),
      fun u hu w hw e => ?_⟩) fun u hu => ?_
    · simp only [Prod.mk.injEq, Full.tri_inj hH] at e
      have l := l (by rw [e.2])
      have := (B.spend hP hH (mem_sp.1 ha).1 (mem_sp.1 ha).2).1.1
      have : b.2.2.birth P ≤ a.1.1 / P.E := Nat.div_le_div_right (by omega)
      omega
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
      obtain ⟨N, m, rfl⟩ := List.mem_map.1 hw
      refine B.not_spent (c N m) ?_
      rw [← B.sp_spent]
      exact List.mem_map.2 ⟨a, ha, (Full.tri_inj hH).1 (congrArg Prod.snd e)⟩
    · rcases List.mem_append.1 hu with k | k
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 k
        obtain ⟨Y, y, t⟩ := (B.spend hP hH (mem_sp.1 ha).1 (mem_sp.1 ha).2).1.2
        exact mm _ y _ t
      · obtain ⟨N, m, rfl⟩ := List.mem_map.1 k; exact hg N m
  have v := val_subperm (v := (·.2.v)) s
  rw [pool_eq fun x hx => ⟨B.bal x hx, ((R x hx).last hP).1.trans ((R x hx).last hP).2.1⟩,
    ← e, ← B.sp_spent, val_map, val_map]
  rw [val_append, val_map, val_map] at v
  exact Int.le_sub_left_of_add_le v
end PrunedLedger
