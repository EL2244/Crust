import Ledger.RingOnlyClaims
import Ledger.FormActions
import Ledger.ClaimLocality
/-! The ring, authority and locality proofs over the weaker premise -/
namespace PrunedLedger.RingOnly
variable {P : Params} {H H' : Hash Nat} {S : Scheme Nat}
theorem Ring.desc {an Y j} (h : Ring P H an Y) (hj : j < Y.eff.c) : (Y.op P H j).desc H = Y.eff.a j := by
  have := (h.2 j hj).2.2.1.2
  simp only [Form.inst] at this
  rw [← this, WForm.op]; congr 2
  · split <;> simp
  · split <;> simp_all
theorem Ring.prev (hH : Inj H) {an Y j} (h : Ring P H an Y) (hj : j < Y.eff.c) :
    (Y.v j).prev = Y.op P H ((j + Y.eff.c - 1) % Y.eff.c) := by
  rw [← Opening.desc_inj hH, h.desc (Nat.mod_lt _ (by omega))]; exact (h.2 j hj).2.1.2.2
theorem Ring.prev_succ (hH : Inj H) {an Y j} (h : Ring P H an Y) (hj : j + 1 < Y.eff.c) :
    (Y.v (j + 1)).prev = Y.op P H j := by
  rw [h.prev hH hj, show j + 1 + Y.eff.c - 1 = j + Y.eff.c by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
theorem Ring.prev_zero (hP : P.Ok) (hH : Inj H) {an Y} (h : Ring P H an Y) :
    (Y.v 0).prev = Y.op P H (Y.eff.c - 1) := by
  have := h.1.c_pos hP
  rw [h.prev hH this, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
theorem Ring.cellPairs {an Y j} (h : Ring P H an Y) (hj : j < Y.eff.c) :
    chunk P Y.pairs j = (Y.v j).acts.map (·.pair H (Y.v j).ρ Y.e) := (h.2 j hj).2.2.2.2.2
theorem Ring.pairs (hP : P.Ok) {an Y} (h : Ring P H an Y) : Y.pairs =
    (List.range Y.eff.c).flatMap fun j => (Y.v j).acts.map (·.pair H (Y.v j).ρ Y.e) := by
  rw [← chunks_eq (h.1.le_cC hP)]
  exact List.flatMap_congr fun j hj => h.cellPairs (List.mem_range.1 hj)
theorem Ring.acts_len (hP : P.Ok) {an Y} (h : Ring P H an Y) : Y.acts.length = Y.eff.n := by
  rw [← h.1.2.2.1, h.pairs hP]; simp [WForm.acts, List.length_flatMap]
theorem Ring.last (hP : P.Ok) {an Y} (h : Ring P H an Y) : Y.fee ≤ Y.last.cap ∧ Y.last.cap ≤ Y.last.w ∧
    Y.last.w ≤ P.M ∧ Y.cms = Y.change.cm H := by
  have hc := h.1.c_pos hP
  have := (h.2 (Y.eff.c - 1) (by omega)).2.2.2.2.1.2.2 (Y.fee, Y.cms)
    (by simp [Form.inst]; omega)
  exact this
theorem Ring.net (hP : P.Ok) (hH : Inj H) {an Y} (h : Ring P H an Y) :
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
theorem Ring.bal (hP : P.Ok) (hH : Inj H) {an Y} (h : Ring P H an Y) : Bal H Y := by
  have hc := h.1.c_pos hP
  have k := h.net hP hH
  have s := Y.net_sum (Y.eff.c - 1) (by omega)
  rw [show Y.eff.c - 1 + 1 = Y.eff.c by omega, if_pos rfl, flat_net (H := H)] at s
  unfold Bal WForm.ins WForm.outs WForm.last; omega
theorem _root_.PrunedLedger.On.alikeW (hH : Inj H) {an R Y} (r : Ring P H an Y) (h : On P H R Y) {x}
    (hx : x ∈ R.cells.zipIdx R.lo) :
    x.2 < Y.eff.c ∧ Alike H R x.1 (Y.v x.2).toCell (x.2 + 1 = Y.eff.c) := by
  have e := h.eff hH
  have lt : x.2 < Y.eff.c := by have := On.range h.1.1 hx; have := h.1.1.2.1; rw [e] at this; omega
  refine ⟨lt, PrunedLedger.alike (P := P) (vb := if x.2 = 0 then Y.eff.vb else 0) hH ?_⟩
  have := (h.1.1.2.2.2 x hx).2.2
  rw [e, ← r.desc lt, Opening.desc_inj hH] at this; exact this
theorem approval_needs_owner (hP : P.Ok) (hH : Inj H) (an Y runs avk β N f f' j) :
    ApprovalNeedsOwner P H S an Y runs avk β N f f' j := by
  intro r s ok nf hj h
  obtain ⟨⟨_, s1⟩, s2, s3⟩ := s j hj
  rw [← r.desc hj] at s1
  simp only [WForm.op, Cell.opening, Opening.desc, Cell.rk, hH.eq, rkArgs, List.cons.injEq, true_and] at s1
  have : ∃ b, H .ak [avk, b] ∈ (Y.v j).aks := by
    rcases h with ⟨o, N', hN', h⟩ | ⟨R, hR, rfl, c, hc, e⟩
    · have : N'.ak = N.ak := by
        rcases h with h | h | h
        · exact ((Full.pk_inj hH).1 h).1
        · rw [(Full.cm_inj hH).1 h]
        · exact ((Full.mk_inj hH).1 ((Full.nf_inj hH).1 h).1).2.1
      exact ⟨β, by rw [← show N.ak = _ from o, ← this]; exact Cell.ak_mem hN'⟩
    · rw [← r.desc hj, Opening.desc_inj hH] at e
      obtain ⟨i, hi⟩ := mem_zip R.lo hc
      have l := ((ok R hR).1.2.2.2 _ hi).2.1
      obtain ⟨b, hb⟩ := List.exists_mem_of_length_pos (l := c.β) (by have := hP.C; simp at l; omega)
      exact ⟨b, by rw [(alike hH e).ak]; exact List.mem_map.2 ⟨b, hb, rfl⟩⟩
  obtain ⟨b, hb⟩ := this
  rw [s1.1.2] at hb; simp [hH.eq] at hb
  have e : (Y.s j).avk = avk := by tauto
  obtain ⟨R, hR, a, m⟩ := nf j hj e (e ▸ s3)
  simp [Run.msg, msg, hH.eq, Eff.tx_inj hH] at m
  exact ⟨R, hR, a, m.1, by omega, by omega⟩
theorem approval_truth_obeys (hP : P.Ok) (hH : Inj H) (an Y R) : ApprovalTruthObeys P H an Y R := by
  intro r h
  have l := r.last hP
  refine ⟨⟨h.eff hH, fun x hx => ?_⟩, fun c hc => ?_, fun h0 h1 => ?_⟩
  · obtain ⟨_, a⟩ := h.alikeW hH r hx
    refine ⟨a.acts, (ins_eq hH _ a.acts).1, fun N hN => ?_, by simpa using a.some⟩
    have := Cell.ak_mem hN; rw [a.ak] at this
    obtain ⟨b, hb, e⟩ := List.mem_map.1 this; exact ⟨b, hb, e.symm⟩
  · obtain ⟨j, hx⟩ := mem_zip R.lo hc
    obtain ⟨lt, a⟩ := h.alikeW hH r hx
    have he : Y.e ≤ c.eb := by rw [show c.eb = _ from a.eb]; exact (r.2 j lt).2.2.2.2.1.2.1
    refine ⟨fun f hf => ?_, he, fun k n2 => ?_⟩
    · have : j = Y.eff.c - 1 := by
        have := a.some.1 (by rw [Option.mem_def] at hf; simp [hf]); simp at this; omega
      subst this
      obtain ⟨e1, e2, e3⟩ := a.fee f hf
      simp only [WForm.change, WForm.last] at l ⊢
      rw [← e1, ← e2, ← e3]; exact ⟨rfl, l.2.2.2, l.1, l.2.1⟩
    · have := n2.2.1
      exact (Nat.div_lt_iff_lt_mul (by have := hP.L; omega)).1 (by omega)
  · obtain ⟨c, hc, e⟩ := Run.last_mem h.1.1
    have hl : R.cells.length = Y.eff.c := by have := h.1.1.2.2.1; omega
    refine ⟨by rw [e, (h.alikeW hH r hc).2.some]; have := r.1.c_pos hP; simp; omega, ?_, ?_⟩
    · simp only [WForm.ins, Run.acts, List.filter_flatMap, List.map_flatMap, List.range_eq_range', ← hl, ← h0]
      exact (flat_zip fun x hx => (ins_eq hH _ (h.alikeW hH r hx).2.acts).1).symm
    · simp only [WForm.outs, Run.acts, List.filter_flatMap, List.map_flatMap, List.range_eq_range', ← hl, ← h0]
      exact (flat_zip fun x hx => (ins_eq hH _ (h.alikeW hH r hx).2.acts).2.1).symm
theorem approval_runs_disjoint (hP : P.Ok) (hH : Inj H) (an Y R R') : ApprovalRunsDisjoint P H an Y R R' := by
  intro r h h'
  have d := h.1.1; have d' := h'.1.1
  obtain ⟨c, hc, e⟩ := Run.last_mem d
  obtain ⟨lt, a⟩ := h.alikeW hH r hc
  have := d.1; have := d'.1; have := d.2.2.1; have := d'.2.2.1
  refine ⟨?_, ?_, by rw [e, a.some]; simp; omega⟩
  · by_cases h1 : R.hi ≤ R'.lo; · exact .inl h1
    by_cases h2 : R'.hi ≤ R.lo; · exact .inr (.inl h2)
    obtain ⟨x, hx⟩ := zip_mem (l := R.cells) (k := R.lo) (j := max R.lo R'.lo) (by omega) (by omega)
    obtain ⟨x', hx'⟩ := zip_mem (l := R'.cells) (k := R'.lo) (j := max R.lo R'.lo) (by omega) (by omega)
    have a := (h.alikeW hH r hx).2; have a' := (h'.alikeW hH r hx').2
    have g := a.γ.symm.trans a'.γ; have k := a.ak.symm.trans a'.ak
    simp [hH.eq] at g
    have l := (d.2.2.2 _ hx).2.1
    obtain ⟨b, hb⟩ := List.exists_mem_of_length_pos (l := x.β) (by have := hP.C; simp at l; omega)
    have : H .ak [R.avk, b] ∈ x'.β.map fun b => H .ak [R'.avk, b] := k ▸ List.mem_map.2 ⟨b, hb, rfl⟩
    obtain ⟨_, _, e⟩ := List.mem_map.1 this
    simp only [hH.eq, List.cons.injEq] at e
    exact .inr (.inr ⟨g.2.1, g.2.2, e.2.1.symm⟩)
  · obtain ⟨k, hk⟩ : ∃ k, R.cells.length = k + 1 := ⟨R.cells.length - 1, by omega⟩
    simp only at lt
    rw [show R.hi - R.lo = k + 1 by omega, net_range Y _ _ (by omega), Run.net, List.map_flatMap,
      flat_zip (g := fun j => (Y.v j).acts.map (·.net))
        fun x hx => (ins_eq hH _ (h.alikeW hH r hx).2.acts).2.2, hk, e,
      show R.lo + k = R.hi - 1 by omega]
    congr 1
    have s := a.some; have f := a.fee
    cases hf : c.fee <;> simp [hf] at s f ⊢ <;> simp [s, f]
theorem approval_uncovered_net (hP : P.Ok) (hH : Inj H) (an Y Rs) : ApprovalUncoveredNet P H an Y Rs := by
  intro r hne hR
  let out := fun (Rs : List (Run Nat)) =>
    (((List.range Y.eff.c).filter fun j => ∀ R ∈ Rs, ¬ (R.lo ≤ j ∧ j < R.hi)).map Y.net).sum
  have key : ∀ Rs : List (Run Nat), (∀ R ∈ Rs, On P H R Y) →
      ((∀ R ∈ Rs, R.hi ≠ Y.eff.c) → Y.eff.vb ≤ out Rs) ∧
      (Rs ≠ [] → (Y.eff.id ≠ 0 ∨ ∃ R ∈ Rs, R.hi = Y.eff.c) → 0 ≤ out Rs) := by
    intro Rs
    induction Rs with
    | nil => intro _; simp [out, r.net hP hH]
    | cons R Rs ih =>
      intro hR
      have h := hR R (by simp)
      obtain ⟨i1, i2⟩ := ih fun R' h' => hR R' (by simp [h'])
      by_cases dup : ∃ R' ∈ Rs, R.lo = R'.lo ∧ R.hi = R'.hi
      · obtain ⟨R', m, e1, e2⟩ := dup
        have : out (R :: Rs) = out Rs := by
          simp only [out]; congr 2; apply List.filter_congr; intro j _
          simp only [List.forall_mem_cons, decide_eq_decide]
          exact ⟨fun h => h.2, fun h => ⟨e1 ▸ e2 ▸ h R' m, h⟩⟩
        rw [this]
        refine ⟨fun h => i1 fun R' h' => h R' (by simp [h']), fun _ h => i2 (List.ne_nil_of_mem m) ?_⟩
        rcases h with h | ⟨X, hX, g⟩
        · exact .inl h
        · rcases List.mem_cons.1 hX with rfl | hX
          · exact .inr ⟨R', m, e2 ▸ g⟩
          · exact .inr ⟨X, hX, g⟩
      · have dj : ∀ R' ∈ Rs, R.hi ≤ R'.lo ∨ R'.hi ≤ R.lo := fun R' m => by
          rcases (approval_runs_disjoint hP hH an Y R R' r h (hR R' (by simp [m]))).1 with h | h | h
          exacts [.inl h, .inr h, absurd ⟨R', m, h.1, h.2.1⟩ dup]
        obtain ⟨-, n, lf⟩ := approval_runs_disjoint hP hH an Y R R r h h
        have e := h.eff hH
        have lt := h.1.1.1; have le := h.1.1.2.1; rw [e] at le
        have : out Rs = R.net + out (R :: Rs) := by
          simp only [out]
          rw [sum_split _ _ (fun j => R.lo ≤ j ∧ j < R.hi), n, ← filter_range lt.le le,
            List.filter_filter, List.filter_filter]
          congr 3 <;> apply List.filter_congr <;> intro j _
          · by_cases hj : R.lo ≤ j ∧ j < R.hi
            · simp only [hj, and_self, decide_true, Bool.true_and, decide_eq_true_eq]
              intro R' m; have := dj R' m; omega
            · simp [hj]
          · simp only [List.forall_mem_cons]; by_cases hj : R.lo ≤ j ∧ j < R.hi <;> simp [hj]
        obtain ⟨a, b, c⟩ := h.1.2
        rw [e] at a c
        have b' : R.hi ≠ Y.eff.c → R.net ≤ 0 := fun x => b (by
          cases hl : R.lastFee <;> simp [hl] at lf ⊢; exact x lf)
        refine ⟨fun h => ?_, fun _ h => ?_⟩
        · have := i1 fun R' h' => h R' (by simp [h']); have := b' (h R (by simp)); omega
        · by_cases o : ∃ R' ∈ Rs, R'.hi = Y.eff.c
          · obtain ⟨R', m, o⟩ := o
            have := i2 (List.ne_nil_of_mem m) (.inr ⟨R', m, o⟩)
            have := (hR R' (by simp [m])).1.1.1
            have := b' (by have := dj R' m; omega); omega
          · have := i1 fun R' m x => o ⟨R', m, x⟩
            rcases h with h | ⟨X, hX, g⟩
            · have := c h; omega
            · rcases List.mem_cons.1 hX with rfl | hX
              · have := a (lf.2 g); omega
              · exact absurd ⟨X, hX, g⟩ o
  obtain ⟨k1, k2⟩ := key Rs hR
  split
  · exact k2 hne ‹_›
  · rename_i n; exact k1 fun R m x => n (Or.inr ⟨R, m, x⟩)
theorem Ring.pairs' (hP : P.Ok) {an Y} (h : Ring P H an Y) :
    Y.pairs = Y.racts.map fun x => x.1.pair H x.2 Y.e := by
  rw [h.pairs hP]; simp [WForm.racts, List.map_flatMap, Function.comp_def]
theorem approval_tx_binding (hP : P.Ok) (hH : Inj H) (an an' X Y) : ApprovalTxBinding P H an an' X Y := by
  intro r r' e
  have e := (Eff.tx_inj hH).1 e
  have cell : ∀ j < X.eff.c, (X.v j).acts = (Y.v j).acts ∧ (X.v j).ρ = (Y.v j).ρ ∧
      (X.v j).eb = (Y.v j).eb ∧ (j + 1 = X.eff.c →
        (X.v j).κs = (Y.v j).κs ∧ (X.v j).w = (Y.v j).w ∧ (X.v j).cap = (Y.v j).cap) := by
    intro j hj
    have h : X.op P H j = Y.op P H j := by
      rw [← Opening.desc_inj hH, r.desc hj, r'.desc (e ▸ hj), e]
    simp only [WForm.op, Cell.opening, Opening.mk.injEq, Cell.rk, hH.eq, List.cons.injEq, true_and] at h
    obtain ⟨⟨-, h2⟩, h3, h4, -, -, h5⟩ := h
    obtain ⟨h6, h7⟩ := bArgs_inj (alpha_ne hH _ _ _ _) (alpha_ne hH _ _ _ _) h3
    have len : (X.v j).acts.length = (Y.v j).acts.length := by simpa using congrArg List.length h6
    have h8 := (List.append_inj h2 (by simpa using len)).1
    refine ⟨?_, h4, h5, fun l => by simpa [← e, l, hH.eq] using h7⟩
    apply List.ext_getElem len; intro i a b
    rw [h4] at h6
    exact Act.ext' hH (by simpa [a, b] using congrArg (·[i]?) h8) (by simpa [a, b] using congrArg (·[i]?) h6)
  have ra : X.racts = Y.racts := by
    simp only [WForm.racts, ← e]; apply List.flatMap_congr; intro j hj
    have := cell j (List.mem_range.1 hj); rw [this.1, this.2.1]
  have hc := r.1.c_pos hP
  refine ⟨e, by rw [X.acts_eq, Y.acts_eq, ra], ?_, ?_, ?_, ?_, fun j hj => (cell j hj).2.2.1⟩
  · simp only [WForm.ins, ← e]; apply List.flatMap_congr; intro j hj
    simp only [Cell.ins, (cell j (List.mem_range.1 hj)).1]
  · simp only [WForm.outs, ← e]; apply List.flatMap_congr; intro j hj
    have := cell j (List.mem_range.1 hj); simp only [Cell.outs, this.1, this.2.1]
  · intro i a ha hs
    rw [r.pairs' hP, r'.pairs' hP, ← ra]; rw [X.acts_eq] at ha
    simp only [List.getElem?_map, Option.map_eq_some_iff] at ha ⊢
    obtain ⟨x, hx, rfl⟩ := ha
    rw [hx]; obtain ⟨a, ρ⟩ := x
    cases a <;> simp_all [Act.isSpend, Act.pair]
  · simp only [WForm.last, ← e]; exact (cell _ (by omega)).2.2.2 (by omega)
theorem v_loc {x : Inst} {w : Wit} (h : Agree H H' (w.calls P H x)) : RingOnly.V P H' x w ↔ RingOnly.V P H x w := by
  simp only [Wit.calls, List.cons_append, ag_cons, ag_append, ag_flat, List.nil_append] at h
  obtain ⟨an, rk, ac, ⟨⟨⟨⟨pr, op⟩, rh⟩, la⟩, as⟩, sp⟩ := h
  have ins : ∀ N ∈ w.ins, FullL H H' N [x.e, x.e + 1] := fun N hN =>
    let ⟨θ, h⟩ := mem_ins' hN; Full.loc (ag_cons.1 (as _ h)).2
  have rho : w.clear → H' .rho [w.τ, w.g] = H .rho [w.τ, w.g] := fun c => by simpa [c] using rh
  have la' : ∀ l ∈ x.last, H' .fee [w.κs, w.w, w.cap] = H .fee [w.κs, w.w, w.cap] ∧
      Tri.cm H' ⟨w.κs, x.A, w.w - l.1⟩ = Tri.cm H ⟨w.κs, x.A, w.w - l.1⟩ := fun l hl => by
    rw [Option.mem_def.1 hl] at la; exact ⟨(ag_cons.1 la).1, Tri.loc (ag_cons.1 la).2⟩
  have sp' : ∀ s ∈ w.spends, climb (H' .nd) (s.1.cm H') s.2.π = climb (H .nd) (s.1.cm H) s.2.π ∧
      ∀ r ∈ s.2.reads, s.1.nf H' (index P r.π) = s.1.nf H (index P r.π) ∧
        climb (H' .hn) (H' .gap [r.lo, r.hi]) r.π = climb (H .hn) (H .gap [r.lo, r.hi]) r.π := fun s hs => by
    have i := ins s.1 (List.of_mem_zip hs).1
    have := sp s hs
    simp only [Evid.calls, ag_append, ag_flat, ag_cons] at this
    refine ⟨by rw [i.cm]; exact climb_loc this.1, fun r hr => ⟨?_, ?_⟩⟩
    · rw [Full.nf, i.mk']; exact (this.2 r hr).1
    · rw [(this.2 r hr).2.1]; exact climb_loc (this.2 r hr).2.2
  have ba : w.bArgs P H' x.last.isSome = w.bArgs P H x.last.isSome := by
    unfold Cell.bArgs; congr 1
    · exact List.map_congr_left fun a ha => by
        have := Act.loc (as a ha); rw [this.1, this.2.1, this.2.2.1]
    · cases hl : x.last with
      | none => rfl
      | some l => exact (la' l hl).1
  have op' : w.opening P H' (x.first.getD 0) x.last.isSome = w.opening P H (x.first.getD 0) x.last.isSome := by
    unfold Cell.opening Cell.rk; rw [ba, ac, rk]
  unfold RingOnly.V
  refine and_congr_right' (and_congr (by rw [V2, (Opening.loc pr).2]) (and_congr
    (by rw [V3, op', (Opening.loc op).2]) (and_congr_right' (and_congr ?_ ?_))))
  · exact and_congr_right' (and_congr_right' (forall₂_congr fun l hl => by rw [(la' l hl).2]))
  · rw [V6, List.map_congr_left fun a ha => (Act.loc (as a ha)).2.2.2]
theorem ring_loc {Y : WForm} (h : Agree H H' (Y.callsV P H)) (an) : Ring P H' an Y ↔ Ring P H an Y := by
  simp only [WForm.callsV, ag_append, ag_flat, List.mem_range] at h
  exact and_congr_right' (forall₂_congr fun j hj => v_loc (h.2 j hj))
theorem loc_approval_needs_owner {an Y} {runs : List (Run Nat)} {avk β N f f' j} (h : Agree H H' (Y.calls P H ++ runs.flatMap (·.calls P H) ++
    Own.calls H (N, avk, β) [f] ++ (Y.v j).ins.flatMap (·.calls H [f'])))
    (c : ApprovalNeedsOwner P H' S an Y runs avk β N f f' j) : ApprovalNeedsOwner P H S an Y runs avk β N f f' j := by
  simp only [WForm.calls, ag_append, ag_flat] at h
  obtain ⟨⟨⟨⟨v, s⟩, r⟩, o⟩, i⟩ := h
  have g := ring_loc v; have v := WForm.locV v; have s := WForm.locS (P := P) (S := S) v.tx s; have o := Own.loc o
  have r := fun R hR => Run.loc (r R hR)
  intro a b d e hj k
  refine c ((g _).2 a) (s.1.2 b) (fun R hR => (r R hR).ok.2 (d R hR)) ((s.2 _ _ r).2 e) hj (k.imp ?_ ?_)
  · rintro ⟨k, N', hN, k'⟩
    have := Full.loc (i N' hN)
    exact ⟨o.1.2 k, N', hN, by rwa [this.pk, this.cm, this.nf _ (by simp), o.2.pk, o.2.cm, o.2.nf _ (by simp)]⟩
  · rintro ⟨R, hR, k, x, hx, k'⟩
    exact ⟨R, hR, k, x, hx, by rw [((r R hR).op x hx).1, ((r R hR).op x hx).2.2, k']⟩
theorem loc_approval_truth_obeys {an Y R} (h : Agree H H' (Y.callsV P H ++ R.calls P H)) (c : ApprovalTruthObeys P H' an Y R) :
    ApprovalTruthObeys P H an Y R := by
  have f := WForm.locV (ag_append.1 h).1; have r := Run.loc (ag_append.1 h).2
  exact fun a b => disp_loc r f b.1 (c ((ring_loc (ag_append.1 h).1 _).2 a) ((on_loc r f).2 b))
theorem loc_approval_runs_disjoint {an Y R R'} (h : Agree H H' (Y.callsV P H ++ R.calls P H ++ R'.calls P H))
    (c : ApprovalRunsDisjoint P H' an Y R R') : ApprovalRunsDisjoint P H an Y R R' := by
  simp only [ag_append] at h
  have f := WForm.locV h.1.1
  rwa [ApprovalRunsDisjoint, ring_loc h.1.1, on_loc (Run.loc h.1.2) f, on_loc (Run.loc h.2) f] at c
theorem loc_approval_uncovered_net {an Y} {Rs : List (Run Nat)} (h : Agree H H' (Y.callsV P H ++ Rs.flatMap (·.calls P H)))
    (c : ApprovalUncoveredNet P H' an Y Rs) : ApprovalUncoveredNet P H an Y Rs := by
  simp only [ag_append, ag_flat] at h
  have f := WForm.locV h.1
  exact fun a b d => c ((ring_loc h.1 _).2 a) b fun R hR => (on_loc (Run.loc (h.2 R hR)) f).2 (d R hR)
theorem loc_approval_tx_binding {an an' X Y} (h : Agree H H' (X.callsV P H ++ Y.callsV P H)) (c : ApprovalTxBinding P H' an an' X Y) :
    ApprovalTxBinding P H an an' X Y := by
  have f := WForm.locV (ag_append.1 h).1; have g := WForm.locV (ag_append.1 h).2
  rwa [ApprovalTxBinding, ring_loc (ag_append.1 h).1, ring_loc (ag_append.1 h).2, f.tx, g.tx, f.outs, g.outs] at c
end PrunedLedger.RingOnly
