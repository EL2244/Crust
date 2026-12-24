import Ledger.BreakTable
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace PrunedLedger
instance : Ok 5 .own .own := ⟨by decide⟩
instance : Ok 5 .cm .cm := ⟨by decide⟩
instance : Ok 5 .pk .pk := ⟨by decide⟩
instance : Ok 5 .nk .nk := ⟨by decide⟩
instance : Ok 5 .mk .mk := ⟨by decide⟩
instance : Ok 5 .nf .nf := ⟨by decide⟩
instance : Ok 5 .cell .cell := ⟨by decide⟩
instance : Ok 5 .rk .rk := ⟨by decide⟩
instance : Ok 5 .link .link := ⟨by decide⟩
instance : Ok 5 .acts .acts := ⟨by decide⟩
instance : Ok 5 .sp .sp := ⟨by decide⟩
instance : Ok 5 .out .out := ⟨by decide⟩
instance : Ok 5 .fee .fee := ⟨by decide⟩
instance : Ok 5 .ak .ak := ⟨by decide⟩
instance : Ok 5 .rng .rng := ⟨by decide⟩
instance : Ok 5 .tx .tx := ⟨by decide⟩
instance : Ok 5 .msg .msg := ⟨by decide⟩
instance : Ok 5 .sp .out := ⟨by decide⟩
instance : Ok 5 .out .sp := ⟨by decide⟩
instance : Zo 5 .sp := ⟨by decide⟩
instance : Zo 5 .out := ⟨by decide⟩
instance : Zo 5 .fee := ⟨by decide⟩
section
variable {P : Params} {H : Hash Nat} {S : Scheme Nat}

theorem Tri.cm_inj (hH : InjR 5 H) {t t' : Tri Nat} : t.cm H = t'.cm H ↔ t = t' := by
  cases t; cases t'; simp [Tri.cm, hH.eq]
theorem Note.tri_inj (hH : InjR 5 H) {N N' : Note Nat} : N.tri H = N'.tri H ↔ N = N' := by
  cases N; cases N'; simp [Note.tri, hH.eq]; tauto
theorem Full.pk_inj (hH : InjR 5 H) {N N' : Full Nat} : N.pk H = N'.pk H ↔ N.ak = N'.ak ∧ N.nk = N'.nk := by
  simp [Full.pk, hH.eq]
theorem Full.note_inj (hH : InjR 5 H) {N N' : Full Nat} : N.note H = N'.note H ↔ N = N' := by
  cases N; cases N'; simp [Full.note, Full.pk_inj hH]; tauto
theorem Full.tri_inj (hH : InjR 5 H) {N N' : Full Nat} : N.tri H = N'.tri H ↔ N = N' := by
  simp [Full.tri, Note.tri_inj hH, Full.note_inj hH]
theorem Full.cm_inj (hH : InjR 5 H) {N N' : Full Nat} : N.cm H = N'.cm H ↔ N = N' := by
  simp [Full.cm, Tri.cm_inj hH, Full.tri_inj hH]
theorem Full.mk_inj (hH : InjR 5 H) {N N' : Full Nat} :
    N.mk' H = N'.mk' H ↔ N.nk = N'.nk ∧ N.ak = N'.ak ∧ N.rcm = N'.rcm ∧ N.ψ = N'.ψ := by
  simp [Full.mk', hH.eq]
theorem Full.nf_inj (hH : InjR 5 H) {N N' : Full Nat} {f f'} :
    N.nf H f = N'.nf H f' ↔ N.mk' H = N'.mk' H ∧ f = f' := by simp [Full.nf, hH.eq]
theorem Opening.desc_inj (hH : InjR 5 H) {x y : Opening Nat} : x.desc H = y.desc H ↔ x = y := by
  cases x; cases y; simp [Opening.desc, Opening.rest, hH.eq]
@[simp] theorem map_cast (l : List Nat) : l.map (Nat.cast : Nat → Nat) = l := by
  induction l <;> simp_all
theorem nats_inj {a b r s : List Nat} (h : (nats a : List Nat) ++ r = nats b ++ s) : a = b ∧ r = s := by
  simp [nats] at h; exact List.append_inj h.2 h.1
theorem Eff.args_inj {x y : Eff Nat} (h : x.args = y.args) : x = y := by
  cases x; cases y
  simp only [Eff.args, List.cons_append, List.nil_append, List.cons.injEq, Nat.cast_id, List.append_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h5, h6⟩ := nats_inj h5
  obtain ⟨h6, h7⟩ := nats_inj h6
  simp only [Eff.mk.injEq]; refine ⟨h1, by omega, h4, h5, h6, h7⟩
theorem Eff.tx_inj (hH : InjR 5 H) {x y : Eff Nat} : x.tx H = y.tx H ↔ x = y :=
  ⟨fun h => Eff.args_inj (hH.eq.1 h).2, fun h => h ▸ rfl⟩
theorem alpha_inj (hH : InjR 5 H) {s s' θ θ' c c'} :
    alpha H s θ c = alpha H s' θ' c' ↔ s = s' ∧ θ = θ' ∧ c = c' := by
  cases s <;> cases s' <;> simp [alpha, hH.eq]
theorem pad_inj : ∀ {a b : List Nat} {m n : Nat}, (∀ x ∈ a, x ≠ 0) → (∀ x ∈ b, x ≠ 0) →
    a ++ List.replicate m 0 = b ++ List.replicate n 0 → a = b
  | [], [], _, _, _, _, _ => rfl
  | [], y :: b, m, _, _, hb, h => by
    have : y ∈ List.replicate m 0 := by simp only [List.nil_append] at h; rw [h]; simp
    exact absurd (List.eq_of_mem_replicate this) (hb y (by simp))
  | x :: a, [], _, n, ha, _, h => by
    have : x ∈ List.replicate n 0 := by simp only [List.nil_append] at h; rw [← h]; simp
    exact absurd (List.eq_of_mem_replicate this) (ha x (by simp))
  | x :: a, y :: b, _, _, ha, hb, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rw [h.1, pad_inj (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz])) h.2]
theorem bArgs_inj {a b : List Nat} {s t : Nat} (ha : ∀ x ∈ a, x ≠ 0) (hb : ∀ x ∈ b, x ≠ 0)
    (h : bArgs P a s = bArgs P b t) : a = b ∧ s = t := by
  have := List.append_inj' h rfl
  exact ⟨pad_inj ha hb this.1, by simpa using this.2⟩

theorem N1.c_pos (hP : P.Ok) {Y : Form} (h : N1 P Y) : 0 < Y.eff.c := by
  rw [h.2.2.2.1]; apply Nat.div_pos _ hP.C; have := h.1; omega
theorem N1.le_cC (hP : P.Ok) {Y : Form} (h : N1 P Y) : Y.pairs.length ≤ Y.eff.c * P.C := by
  rw [h.2.2.2.1, h.2.2.1]
  have := Nat.div_add_mod (Y.eff.n + P.C - 1) P.C
  have := Nat.mod_lt (Y.eff.n + P.C - 1) hP.C
  rw [Nat.mul_comm]; omega
theorem chunks_take {α} (l : List α) (m : Nat) :
    (List.range m).flatMap (chunk P l) = l.take (m * P.C) := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.take_add]; simp [chunk]
theorem chunks_eq {α} {l : List α} {m : Nat} (h : l.length ≤ m * P.C) :
    (List.range m).flatMap (chunk P l) = l := by rw [chunks_take, List.take_of_length_le h]

def WForm.op (P : Params) (H : Hash Nat) (Y : WForm) (j : Nat) : Opening Nat :=
  (Y.v j).opening P H (if j = 0 then Y.eff.vb else 0) (j + 1 = Y.eff.c)
theorem Ring.desc {an Y j} (h : Ring P H an Y) (hj : j < Y.eff.c) : (Y.op P H j).desc H = Y.eff.a j := by
  have := (h.2 j hj).2.2.1.2
  simp only [Form.inst] at this
  rw [← this, WForm.op]; congr 2
  · split <;> simp
  · split <;> simp_all
theorem Ring.prev (hH : InjR 5 H) {an Y j} (h : Ring P H an Y) (hj : j < Y.eff.c) :
    (Y.v j).prev = Y.op P H ((j + Y.eff.c - 1) % Y.eff.c) := by
  rw [← Opening.desc_inj hH, h.desc (Nat.mod_lt _ (by omega))]; exact (h.2 j hj).2.1.2.2
theorem Ring.prev_succ (hH : InjR 5 H) {an Y j} (h : Ring P H an Y) (hj : j + 1 < Y.eff.c) :
    (Y.v (j + 1)).prev = Y.op P H j := by
  rw [h.prev hH hj, show j + 1 + Y.eff.c - 1 = j + Y.eff.c by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
theorem Ring.prev_zero (hP : P.Ok) (hH : InjR 5 H) {an Y} (h : Ring P H an Y) :
    (Y.v 0).prev = Y.op P H (Y.eff.c - 1) := by
  have := h.1.c_pos hP
  rw [h.prev hH this, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
theorem Ring.cellPairs {an Y j} (h : Ring P H an Y) (hj : j < Y.eff.c) :
    chunk P Y.pairs j = (Y.v j).acts.map (·.pair H (Y.v j).ρ Y.e) := (h.2 j hj).2.2.2.2.2.1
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

theorem net_abs {M : Nat} : ∀ l : List (Act Nat), (∀ a ∈ l, a.v ≤ M) →
    (l.map Act.net).sum.natAbs ≤ l.length * M
  | [], _ => by simp
  | a :: l, h => by
    have := net_abs l fun b hb => h b (by simp [hb])
    have h2 := h a (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have : a.net.natAbs = a.v := by unfold Act.net; split <;> simp
    omega
theorem WForm.net_sum (Y : WForm) (m : Nat) (hm : m < Y.eff.c) : ((List.range (m + 1)).map Y.net).sum =
    (((List.range (m + 1)).flatMap fun j => (Y.v j).acts).map (·.net)).sum
      - if m + 1 = Y.eff.c then (Y.v m).w else 0 := by
  induction m with
  | zero => simp [WForm.net, Cell.net]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih (by omega), if_neg (by omega)]
    simp [WForm.net, Cell.net, List.flatMap_append]; ring
theorem Ring.net (hP : P.Ok) (hH : InjR 5 H) {an Y} (h : Ring P H an Y) :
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

theorem Cell.mem_ins {c : Cell Nat} {N} : N ∈ c.ins ↔ ∃ θ, .spend N θ ∈ c.acts := by
  simp only [Cell.ins, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, e⟩; cases a <;> simp at e; exact ⟨_, e ▸ ha⟩
  · rintro ⟨θ, h⟩; exact ⟨_, h, rfl⟩

end
section
variable {P : Params} {H : Hash Nat} {S : Scheme Nat}

theorem map_eq_imp {α β γ δ} {f : α → γ} {g : β → γ} {f' : α → δ} {g' : β → δ}
    (h : ∀ x y, f x = g y → f' x = g' y) : ∀ {a : List α} {b : List β},
    a.map f = b.map g → a.map f' = b.map g'
  | [], [], _ => rfl
  | [], _ :: _, e => by simp at e
  | _ :: _, [], e => by simp at e
  | x :: a, y :: b, e => by
    simp only [List.map_cons, List.cons.injEq] at e ⊢; exact ⟨h _ _ e.1, map_eq_imp h e.2⟩
theorem alpha_ne (hH : InjR 5 H) {α} (l : List α) (s : α → Bool) (θ c : α → Nat) :
    ∀ x ∈ l.map fun a => alpha H (s a) (θ a) (c a), x ≠ 0 := by
  intro x hx; obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx; exact hH.ne

structure Alike (H : Hash Nat) (R : Run Nat) (c : DCell Nat) (w : Cell Nat) (last : Bool) : Prop where
  γ : w.γ = H .rng [c.ζ, R.lo, R.hi]
  ak : w.aks = c.β.map fun b => H .ak [R.avk, b]
  acts : c.acts.map (fun a => (a.spend, a.N.tri H)) = w.acts.map fun a => (a.isSpend, a.tri H w.ρ)
  some : c.fee.isSome ↔ last
  fee : ∀ f ∈ c.fee, w.κs = f.κ H ∧ w.w = f.w ∧ w.cap = f.cap
  eb : c.eb = w.eb
theorem alike (hH : InjR 5 H) {R : Run Nat} {c} {w : Cell Nat} {vb last}
    (h : R.opening P H c = w.opening P H vb last) : Alike H R c w last := by
  simp only [Run.opening, Cell.opening, Opening.mk.injEq, Cell.rk, hH.eq, rkArgs, List.cons.injEq,
    true_and, Nat.cast_id] at h
  obtain ⟨⟨h1, h2⟩, h3, -, -, -, h4⟩ := h
  obtain ⟨h5, h6⟩ := bArgs_inj (alpha_ne hH _ _ _ _) (alpha_ne hH _ _ _ _) h3
  refine ⟨h1.symm, h2.symm, map_eq_imp ?_ h5, ?_, ?_, h4⟩
  · intro x y e; rw [alpha_inj hH, Tri.cm_inj hH] at e; simp [e]
  · cases last <;> cases hf : c.fee <;> simp [hf, hH.ne, hH.ne.symm] at h6 ⊢
  · intro f hf; rw [Option.mem_def] at hf
    cases last <;> simp [hf, hH.ne, hH.eq] at h6; simp [h6]
theorem ins_eq (hH : InjR 5 H) (ρ) : ∀ {a : List (DAct Nat)} {b : List (Act Nat)},
    a.map (fun a => (a.spend, a.N.tri H)) = b.map (fun a => (a.isSpend, a.tri H ρ)) →
    (a.filter (·.spend)).map (·.N) =
      (Cell.ins { (default : Cell Nat) with acts := b }).map (·.note H) ∧
    (a.filter (!·.spend)).map (·.N.tri H) = (b.filter (!·.isSpend)).map (·.tri H ρ) ∧
    (a.map fun a => if a.spend then (a.N.v : Int) else -a.N.v) = b.map (·.net)
  | [], [], _ => by simp [Cell.ins]
  | [], _ :: _, e => by simp at e
  | _ :: _, [], e => by simp at e
  | x :: a, y :: b, e => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨e1, e2⟩, e⟩ := e
    obtain ⟨i1, i2, i3⟩ := ins_eq hH ρ e
    have e3 := congrArg Tri.v e2
    simp only [Cell.ins] at i1 ⊢
    cases y with
    | spend N θ =>
      have : x.N = N.note H := (Note.tri_inj hH).1 e2
      simp [Act.isSpend] at e1
      simp [e1, i1, this, Act.isSpend, Act.net, Act.v, Full.note] at i2 i3 ⊢
      exact ⟨i2, i3⟩
    | out ak v θ κ s =>
      simp [Act.isSpend] at e1
      simp [Note.tri, Act.tri] at e3
      simp [e1, i1, e2, e3, Act.isSpend, Act.net, Act.v] at i2 i3 ⊢
      exact ⟨i2, i3⟩
theorem Cell.ak_mem {c : Cell Nat} {N} (h : N ∈ c.ins) : N.ak ∈ c.aks := by
  obtain ⟨θ, h⟩ := Cell.mem_ins.1 h
  exact List.mem_append_left _ (List.mem_map.2 ⟨_, h, rfl⟩)

theorem On.eff (hH : InjR 5 H) {R Y} (h : On P H R Y) : R.eff = Y.eff := (Eff.tx_inj hH).1 h.2
theorem On.range {R : Run Nat} (h : R.D1 P H) {x} (hx : x ∈ R.cells.zipIdx R.lo) : R.lo ≤ x.2 ∧ x.2 < R.hi := by
  have := List.mem_zipIdx hx; have := h.2.2.1; omega
theorem On.alike (hH : InjR 5 H) {an R Y} (r : Ring P H an Y) (h : On P H R Y) {x}
    (hx : x ∈ R.cells.zipIdx R.lo) :
    x.2 < Y.eff.c ∧ Alike H R x.1 (Y.v x.2).toCell (x.2 + 1 = Y.eff.c) := by
  have e := h.eff hH
  have lt : x.2 < Y.eff.c := by have := On.range h.1.1 hx; have := h.1.1.2.1; rw [e] at this; omega
  refine ⟨lt, PrunedLedger.alike (P := P) (vb := if x.2 = 0 then Y.eff.vb else 0) hH ?_⟩
  have := (h.1.1.2.2.2 x hx).2.2
  rw [e, ← r.desc lt, Opening.desc_inj hH] at this; exact this
theorem mem_zip {α} {l : List α} {a} (k) (h : a ∈ l) : ∃ j, (a, j) ∈ l.zipIdx k := by
  have : a ∈ (l.zipIdx k).map Prod.fst := by simpa using h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 this; exact ⟨x.2, hx⟩
theorem zip_mem {α} {l : List α} {k j} (h1 : k ≤ j) (h2 : j < k + l.length) : ∃ a, (a, j) ∈ l.zipIdx k := by
  have : j ∈ (l.zipIdx k).map Prod.snd := by simp [List.mem_range'_1]; omega
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 this; exact ⟨x.1, hx⟩
theorem flat_zip {α β} {l : List α} {k} {f : α → List β} {g : Nat → List β}
    (h : ∀ x ∈ l.zipIdx k, f x.1 = g x.2) : l.flatMap f = (List.range' k l.length).flatMap g := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    simp only [List.zipIdx_cons, List.forall_mem_cons] at h
    simp [List.range'_succ, h.1, ih h.2]
theorem Run.last_mem {R : Run Nat} (h : R.D1 P H) :
    ∃ c, (c, R.hi - 1) ∈ R.cells.zipIdx R.lo ∧ R.lastFee = c.fee := by
  obtain ⟨h1, -, h3, -⟩ := h
  rcases List.eq_nil_or_concat R.cells with e | ⟨l, c, e⟩
  · simp [e] at h3; omega
  · refine ⟨c, ?_, by simp [Run.lastFee, e]⟩
    simp [e] at h3; simp [e, List.zipIdx_append]; right; omega

theorem approval_owner (hP : P.Ok) (hH : InjR 5 H) (an Y runs avk β N f f' j) :
    ApprovalOwner P H S an Y runs avk β N f f' j := by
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

theorem approval_truth (hP : P.Ok) (hH : InjR 5 H) (an Y R) : ApprovalTruth P H an Y R := by
  intro r h
  have l := r.last hP
  refine ⟨⟨h.eff hH, fun x hx => ?_⟩, fun c hc => ?_, fun h0 h1 => ?_⟩
  · obtain ⟨_, a⟩ := h.alike hH r hx
    refine ⟨a.acts, (ins_eq hH _ a.acts).1, fun N hN => ?_, by simpa using a.some⟩
    have := Cell.ak_mem hN; rw [a.ak] at this
    obtain ⟨b, hb, e⟩ := List.mem_map.1 this; exact ⟨b, hb, e.symm⟩
  · obtain ⟨j, hx⟩ := mem_zip R.lo hc
    obtain ⟨lt, a⟩ := h.alike hH r hx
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
    refine ⟨by rw [e, (h.alike hH r hc).2.some]; have := r.1.c_pos hP; simp; omega, ?_, ?_⟩
    · simp only [WForm.ins, Run.acts, List.filter_flatMap, List.map_flatMap, List.range_eq_range', ← hl, ← h0]
      exact (flat_zip fun x hx => (ins_eq hH _ (h.alike hH r hx).2.acts).1).symm
    · simp only [WForm.outs, Run.acts, List.filter_flatMap, List.map_flatMap, List.range_eq_range', ← hl, ← h0]
      exact (flat_zip fun x hx => (ins_eq hH _ (h.alike hH r hx).2.acts).2.1).symm

theorem net_range (Y : WForm) (lo k : Nat) (h : lo + k + 1 ≤ Y.eff.c) :
    ((List.range' lo (k + 1)).map Y.net).sum =
    ((List.range' lo (k + 1)).flatMap fun j => (Y.v j).acts.map (·.net)).sum
      - if lo + k + 1 = Y.eff.c then (Y.v (lo + k)).w else 0 := by
  induction k with
  | zero => simp [WForm.net, Cell.net]
  | succ m ih =>
    rw [List.range'_concat, List.map_append, List.sum_append, ih (by omega), if_neg (by omega)]
    simp [WForm.net, Cell.net, List.flatMap_append]; ring
theorem approval_runs (hP : P.Ok) (hH : InjR 5 H) (an Y R R') : ApprovalRuns P H an Y R R' := by
  intro r h h'
  have d := h.1.1; have d' := h'.1.1
  obtain ⟨c, hc, e⟩ := Run.last_mem d
  obtain ⟨lt, a⟩ := h.alike hH r hc
  have := d.1; have := d'.1; have := d.2.2.1; have := d'.2.2.1
  refine ⟨?_, ?_, by rw [e, a.some]; simp; omega⟩
  · by_cases h1 : R.hi ≤ R'.lo; · exact .inl h1
    by_cases h2 : R'.hi ≤ R.lo; · exact .inr (.inl h2)
    obtain ⟨x, hx⟩ := zip_mem (l := R.cells) (k := R.lo) (j := max R.lo R'.lo) (by omega) (by omega)
    obtain ⟨x', hx'⟩ := zip_mem (l := R'.cells) (k := R'.lo) (j := max R.lo R'.lo) (by omega) (by omega)
    have a := (h.alike hH r hx).2; have a' := (h'.alike hH r hx').2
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
        fun x hx => (ins_eq hH _ (h.alike hH r hx).2.acts).2.2, hk, e,
      show R.lo + k = R.hi - 1 by omega]
    congr 1
    have s := a.some; have f := a.fee
    cases hf : c.fee <;> simp [hf] at s f ⊢ <;> simp [s, f]

theorem sum_split (l : List Nat) (g : Nat → Int) (p : Nat → Bool) :
    (l.map g).sum = ((l.filter p).map g).sum + ((l.filter (!p ·)).map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : p a <;> simp [h, ih] <;> ring
theorem filter_range {c lo hi : Nat} (h : lo ≤ hi) (h2 : hi ≤ c) :
    (List.range c).filter (fun j => lo ≤ j ∧ j < hi) = List.range' lo (hi - lo) := by
  apply List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h h' => by omega)
    (List.pairwise_lt_range.filter _) List.pairwise_lt_range'
  apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) List.nodup_range').2
  intro a; simp [List.mem_range'_1]; omega
theorem approval_all_runs (hP : P.Ok) (hH : InjR 5 H) (an Y Rs) : ApprovalGaps P H an Y Rs := by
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
          rcases (approval_runs hP hH an Y R R' r h (hR R' (by simp [m]))).1 with h | h | h
          exacts [.inl h, .inr h, absurd ⟨R', m, h.1, h.2.1⟩ dup]
        obtain ⟨-, n, lf⟩ := approval_runs hP hH an Y R R r h h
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

def WForm.racts (Y : WForm) : List (Act Nat × Nat) :=
  (List.range Y.eff.c).flatMap fun j => (Y.v j).acts.map (·, (Y.v j).ρ)
theorem WForm.acts_eq (Y : WForm) : Y.acts = Y.racts.map (·.1) := by
  simp [WForm.acts, WForm.racts, List.map_flatMap, Function.comp_def]
theorem Ring.pairs' (hP : P.Ok) {an Y} (h : Ring P H an Y) :
    Y.pairs = Y.racts.map fun x => x.1.pair H x.2 Y.e := by
  rw [h.pairs hP]; simp [WForm.racts, List.map_flatMap, Function.comp_def]
end
variable {P : Params} {H : Hash Nat}
theorem acts_same (hH : InjR 5 H) (ρ ρ') : ∀ {a b : List (Act Nat)},
    a.map (fun a => (a.isSpend, a.tri H ρ)) = b.map (fun a => (a.isSpend, a.tri H ρ')) →
    Cell.ins { (default : Cell Nat) with acts := a } = Cell.ins { (default : Cell Nat) with acts := b } ∧
    (a.filter (!·.isSpend)).map (·.tri H ρ) = (b.filter (!·.isSpend)).map (·.tri H ρ')
  | [], [], _ => ⟨rfl, rfl⟩
  | [], _ :: _, e => by simp at e
  | _ :: _, [], e => by simp at e
  | x :: a, y :: b, e => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at e
    obtain ⟨i1, i2⟩ := acts_same hH ρ ρ' e.2
    obtain ⟨⟨e1, e2⟩, -⟩ := e
    simp only [Cell.ins] at i1 ⊢
    cases x <;> cases y <;> try cases e1
    · exact ⟨List.cons_eq_cons.2 ⟨(Full.tri_inj hH).1 e2, i1⟩, i2⟩
    · exact ⟨i1, List.cons_eq_cons.2 ⟨e2, i2⟩⟩
theorem same_tx (hP : P.Ok) (hH : InjR 5 H) (an an') (X Y : WForm) : Ring P H an X → Ring P H an' Y → X.eff.tx H = Y.eff.tx H → X.eff = Y.eff ∧ X.ins = Y.ins ∧ X.outs H = Y.outs H ∧
    (∀ (i : Nat) a, X.acts[i]? = some a → ¬ a.isSpend → X.pairs[i]? = Y.pairs[i]?) ∧
    (X.last.κs = Y.last.κs ∧ X.last.w = Y.last.w ∧ X.last.cap = Y.last.cap) ∧ ∀ j < X.eff.c, (X.v j).eb = (Y.v j).eb := by
  intro r r' e
  have e := (Eff.tx_inj hH).1 e
  have cell : ∀ j < X.eff.c, (X.v j).acts.map (fun a => (a.isSpend, a.tri H (X.v j).ρ)) =
      (Y.v j).acts.map (fun a => (a.isSpend, a.tri H (Y.v j).ρ)) ∧ (X.v j).eb = (Y.v j).eb ∧ (j + 1 = X.eff.c →
        (X.v j).κs = (Y.v j).κs ∧ (X.v j).w = (Y.v j).w ∧ (X.v j).cap = (Y.v j).cap) := by
    intro j hj
    have h : X.op P H j = Y.op P H j := by
      rw [← Opening.desc_inj hH, r.desc hj, r'.desc (e ▸ hj), e]
    simp only [WForm.op, Cell.opening, Opening.mk.injEq, hH.eq, true_and] at h
    obtain ⟨-, h3, -, -, -, h5⟩ := h
    obtain ⟨h6, h7⟩ := bArgs_inj (alpha_ne hH _ _ _ _) (alpha_ne hH _ _ _ _) h3
    exact ⟨map_eq_imp (fun x y e => by rw [alpha_inj hH, Tri.cm_inj hH] at e; simp [e]) h6, h5,
      fun l => by simpa [← e, l, hH.eq] using h7⟩
  have ra : X.racts.map (fun x => (x.1.isSpend, x.1.tri H x.2)) = Y.racts.map fun x => (x.1.isSpend, x.1.tri H x.2) := by
    simp only [WForm.racts, ← e, List.map_flatMap, List.map_map]
    exact List.flatMap_congr fun j hj => (cell j (List.mem_range.1 hj)).1
  have hc := r.1.c_pos hP
  refine ⟨e, ?_, ?_, ?_, ?_, fun j hj => (cell j hj).2.1⟩
  · simp only [WForm.ins, ← e]; exact List.flatMap_congr fun j hj => (acts_same hH _ _ (cell j (List.mem_range.1 hj)).1).1
  · simp only [WForm.outs, ← e]; exact List.flatMap_congr fun j hj => (acts_same hH _ _ (cell j (List.mem_range.1 hj)).1).2
  · intro i a ha hs
    rw [r.pairs' hP, r'.pairs' hP]; rw [X.acts_eq] at ha
    have g := congrArg (·[i]?) ra
    simp only [List.getElem?_map, Option.map_eq_some_iff] at ha g ⊢
    obtain ⟨⟨x, ρ⟩, hx, rfl⟩ := ha
    rw [hx] at g ⊢
    obtain ⟨⟨y, ρ'⟩, hy, g⟩ := Option.map_eq_some_iff.1 g.symm
    rw [hy]; obtain ⟨g1, g2⟩ := Prod.mk.inj g
    cases x <;> cases y <;> first | exact absurd rfl hs | cases g1
    exact congrArg (fun t : Tri Nat => some (t.cm H, t.ψ)) g2.symm
  · simp only [WForm.last, ← e]; exact (cell _ (by omega)).2.2 (by omega)
end PrunedLedger
