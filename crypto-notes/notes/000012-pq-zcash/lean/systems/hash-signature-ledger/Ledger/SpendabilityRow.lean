import Ledger.BreakTable
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace PrunedLedger
instance : Ok 6 .cell .cell := ⟨by decide⟩
instance : Ok 6 .link .link := ⟨by decide⟩
instance : Ok 6 .an .an := ⟨by decide⟩
instance : Ok 6 .nd .nd := ⟨by decide⟩
instance : Ok 6 .cm .cm := ⟨by decide⟩
instance : Ok 6 .own .own := ⟨by decide⟩
instance : Ok 6 .pk .pk := ⟨by decide⟩
instance : Ok 6 .nk .nk := ⟨by decide⟩
instance : Ok 6 .mk .mk := ⟨by decide⟩
instance : Ok 6 .hn .hn := ⟨by decide⟩
instance : Ok 6 .gap .gap := ⟨by decide⟩
instance : Ok 6 .pad .pad := ⟨by decide⟩
instance : Ok 6 .rho .rho := ⟨by decide⟩
instance : Ok 6 .pub .pub := ⟨by decide⟩
instance : Ok 6 .tx .tx := ⟨by decide⟩
instance : Ok 6 .nf .nf := ⟨by decide⟩
instance : Ok 6 .rk .rk := ⟨by decide⟩
instance : Ok 6 .acts .acts := ⟨by decide⟩
instance : Ok 6 .sp .sp := ⟨by decide⟩
instance : Ok 6 .out .out := ⟨by decide⟩
instance : Ok 6 .fee .fee := ⟨by decide⟩
instance : Ok 6 .ak .ak := ⟨by decide⟩
instance : Ok 6 .rng .rng := ⟨by decide⟩
instance : Ok 6 .msg .msg := ⟨by decide⟩
instance : Ok 6 .co .co := ⟨by decide⟩
instance : Ok 6 .nf .cm := ⟨by decide⟩
instance : Ok 6 .pad .cell := ⟨by decide⟩
instance : Ok 6 .cm .pub := ⟨by decide⟩
instance : Ok 6 .nf .pad := ⟨by decide⟩
instance : Ok 6 .cm .pad := ⟨by decide⟩
instance : Ok 6 .sp .out := ⟨by decide⟩
instance : Ok 6 .cm .nf := ⟨by decide⟩
instance : Ok 6 .cell .pad := ⟨by decide⟩
instance : Ok 6 .pub .cm := ⟨by decide⟩
instance : Ok 6 .pad .nf := ⟨by decide⟩
instance : Ok 6 .pad .cm := ⟨by decide⟩
instance : Ok 6 .out .sp := ⟨by decide⟩
instance : Zo 6 .nd := ⟨by decide⟩
instance : Zo 6 .cm := ⟨by decide⟩
instance : Zo 6 .hn := ⟨by decide⟩
instance : Zo 6 .gap := ⟨by decide⟩
instance : Zo 6 .nf := ⟨by decide⟩
instance : Zo 6 .pad := ⟨by decide⟩
instance : Zo 6 .sp := ⟨by decide⟩
instance : Zo 6 .out := ⟨by decide⟩
instance : Zo 6 .fee := ⟨by decide⟩
section
variable {P : Params} {H : Hash Nat} {S : Scheme Nat}

theorem Tri.cm_inj (hH : InjR 6 H) {t t' : Tri Nat} : t.cm H = t'.cm H ↔ t = t' := by
  cases t; cases t'; simp [Tri.cm, hH.eq]
theorem Note.tri_inj (hH : InjR 6 H) {N N' : Note Nat} : N.tri H = N'.tri H ↔ N = N' := by
  cases N; cases N'; simp [Note.tri, hH.eq]; tauto
theorem Full.pk_inj (hH : InjR 6 H) {N N' : Full Nat} : N.pk H = N'.pk H ↔ N.ak = N'.ak ∧ N.nk = N'.nk := by
  simp [Full.pk, hH.eq]
theorem Full.note_inj (hH : InjR 6 H) {N N' : Full Nat} : N.note H = N'.note H ↔ N = N' := by
  cases N; cases N'; simp [Full.note, Full.pk_inj hH]; tauto
theorem Full.tri_inj (hH : InjR 6 H) {N N' : Full Nat} : N.tri H = N'.tri H ↔ N = N' := by
  simp [Full.tri, Note.tri_inj hH, Full.note_inj hH]
theorem Full.cm_inj (hH : InjR 6 H) {N N' : Full Nat} : N.cm H = N'.cm H ↔ N = N' := by
  simp [Full.cm, Tri.cm_inj hH, Full.tri_inj hH]
theorem Full.mk_inj (hH : InjR 6 H) {N N' : Full Nat} :
    N.mk' H = N'.mk' H ↔ N.nk = N'.nk ∧ N.ak = N'.ak ∧ N.rcm = N'.rcm ∧ N.ψ = N'.ψ := by
  simp [Full.mk', hH.eq]
theorem Full.nf_inj (hH : InjR 6 H) {N N' : Full Nat} {f f'} :
    N.nf H f = N'.nf H f' ↔ N.mk' H = N'.mk' H ∧ f = f' := by simp [Full.nf, hH.eq]
theorem Opening.desc_inj (hH : InjR 6 H) {x y : Opening Nat} : x.desc H = y.desc H ↔ x = y := by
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
theorem Eff.tx_inj (hH : InjR 6 H) {x y : Eff Nat} : x.tx H = y.tx H ↔ x = y :=
  ⟨fun h => Eff.args_inj (hH.eq.1 h).2, fun h => h ▸ rfl⟩
theorem alpha_inj (hH : InjR 6 H) {s s' θ θ' c c'} :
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
theorem Ring.prev (hH : InjR 6 H) {an Y j} (h : Ring P H an Y) (hj : j < Y.eff.c) :
    (Y.v j).prev = Y.op P H ((j + Y.eff.c - 1) % Y.eff.c) := by
  rw [← Opening.desc_inj hH, h.desc (Nat.mod_lt _ (by omega))]; exact (h.2 j hj).2.1.2.2
theorem Ring.prev_succ (hH : InjR 6 H) {an Y j} (h : Ring P H an Y) (hj : j + 1 < Y.eff.c) :
    (Y.v (j + 1)).prev = Y.op P H j := by
  rw [h.prev hH hj, show j + 1 + Y.eff.c - 1 = j + Y.eff.c by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
theorem Ring.prev_zero (hP : P.Ok) (hH : InjR 6 H) {an Y} (h : Ring P H an Y) :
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

theorem val_cons {α} (v : α → Nat) (a l) : val v (a :: l) = v a + val v l := by simp [val]
theorem val_append {α} (v : α → Nat) (a l) : val v (a ++ l) = val v a + val v l := by simp [val]
theorem Cell.acts_net (c : Cell Nat) :
    (c.acts.map (·.net)).sum = val (·.v) c.ins - val (·.v) (c.outs H) := by
  unfold Cell.ins Cell.outs
  induction c.acts with
  | nil => simp [val]
  | cons a l ih =>
    cases a <;> simp [List.filter_cons, Act.isSpend, val_cons, Act.net, Act.v, Act.tri] at ih ⊢ <;> omega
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
theorem flat_net (Y : WForm) (l : List Nat) : ((l.flatMap fun j => (Y.v j).acts).map (·.net)).sum =
    val (·.v) (l.flatMap fun j => (Y.v j).ins) - val (·.v) (l.flatMap fun j => (Y.v j).outs H) := by
  induction l with
  | nil => simp [val]
  | cons j l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, val_append, Cell.acts_net (H := H)]
    ring
theorem Ring.net (hP : P.Ok) (hH : InjR 6 H) {an Y} (h : Ring P H an Y) :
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
theorem Ring.bal (hP : P.Ok) (hH : InjR 6 H) {an Y} (h : Ring P H an Y) : Bal H Y := by
  have hc := h.1.c_pos hP
  have k := h.net hP hH
  have s := Y.net_sum (Y.eff.c - 1) (by omega)
  rw [show Y.eff.c - 1 + 1 = Y.eff.c by omega, if_pos rfl, flat_net (H := H)] at s
  unfold Bal WForm.ins WForm.outs WForm.last; omega

theorem ring_balance (hP : P.Ok) (hH : InjR 6 H) (an : Nat) (Y : WForm) : RingBalance P H an Y := by
  intro h; refine ⟨h.bal hP hH, ?_⟩
  have hc := h.1.c_pos hP
  let good := fun j => ∃ i < Y.eff.c,
    (Y.v i).clear ∧ (Y.v j).ρ = H .rho [(Y.v i).τ, (Y.v i).g] ∧ (Y.v i).g ∈ Y.grounds H
  have v4 := fun j hj => (h.2 j hj).2.2.2.1
  have clr : ∀ j < Y.eff.c, (Y.v j).clear → good j := by
    intro j hj hcl
    obtain ⟨a, b⟩ := (v4 j hj).2.2.2 hcl
    refine ⟨j, hj, hcl, a, ?_⟩
    simp only [WForm.grounds, WForm.ins, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
    rcases b with ⟨N, hN, e⟩ | ⟨b, e⟩
    · exact .inl ⟨N, ⟨j, hj, hN⟩, e.symm⟩
    · right; simp only [Form.inst] at b e; simp [b, e]
  have new0 : (Y.v 0).new := (v4 0 hc).1 (by simp [Form.inst])
  have up : ∀ j < Y.eff.c, (Y.v j).owed = false → good j := by
    intro j hj
    induction j with
    | zero => intro ho; apply clr 0 hj; simpa [Cell.owed, new0] using ho
    | succ j ih =>
      intro ho
      by_cases hcl : (Y.v (j+1)).clear = true
      · exact clr _ hj hcl
      simp [Cell.owed, hcl] at ho
      have e := (v4 _ hj).2.2.1 (by simp [ho.1])
      have p := h.prev_succ hH hj
      rw [p] at ho e
      have := ih (by omega) (by have := ho.2; simp only [WForm.op, Cell.opening] at this; simpa using this)
      simp only [good]; rw [e]; exact this
  have down : ∀ k j, j + k + 1 = Y.eff.c → good j := by
    intro k
    induction k with
    | zero =>
      intro j hj; apply up j (by omega)
      have := (v4 0 hc).2.1 new0
      rw [h.prev_zero hP hH, show Y.eff.c - 1 = j by omega] at this
      simp only [WForm.op, Cell.opening] at this; simpa using this
    | succ k ih =>
      intro j hj
      by_cases ho : (Y.v j).owed = false
      · exact up j (by omega) ho
      have hj' : j + 1 < Y.eff.c := by omega
      have p := h.prev_succ hH hj'
      have e := (v4 _ hj').2.2.1 (by
        intro hn; have := (v4 _ hj').2.1 hn
        rw [p] at this; simp only [WForm.op, Cell.opening] at this; simp_all)
      have := ih (j + 1) (by omega)
      simp only [good] at this ⊢; rw [e, p] at this; exact this
  intro j hj; exact down (Y.eff.c - j - 1) j (by omega)

theorem Cell.mem_outs {c : Cell Nat} {t} : t ∈ c.outs H ↔
    ∃ ak θ s, .out ak t.v θ t.κ s ∈ c.acts ∧ t.ψ = H .pad [c.ρ, s] := by
  simp only [Cell.outs, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, hs⟩, rfl⟩
    cases a with
    | spend => simp [Act.isSpend] at hs
    | out ak v θ κ s => exact ⟨ak, θ, s, ha, rfl⟩
  · rintro ⟨ak, θ, s, ha, e⟩
    exact ⟨_, ⟨ha, rfl⟩, by cases t; simp_all [Act.tri]⟩
theorem Cell.mem_ins {c : Cell Nat} {N} : N ∈ c.ins ↔ ∃ θ, .spend N θ ∈ c.acts := by
  simp only [Cell.ins, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, e⟩; cases a <;> simp at e; exact ⟨_, e ▸ ha⟩
  · rintro ⟨θ, h⟩; exact ⟨_, h, rfl⟩
theorem Ring.psi (hP : P.Ok) {an Y t} (h : Ring P H an Y) (ht : t ∈ Y.makes H) :
    ∃ j < Y.eff.c, (∃ s, t.ψ = H .pad [(Y.v j).ρ, s]) ∨ t.ψ = (Y.op P H j).desc H := by
  have hc := h.1.c_pos hP
  simp only [WForm.makes, WForm.outs, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_singleton, Cell.mem_outs] at ht
  rcases ht with ⟨j, hj, _, _, s, _, e⟩ | rfl
  · exact ⟨j, hj, .inl ⟨s, e⟩⟩
  · exact ⟨Y.eff.c - 1, by omega, .inr (h.desc (by omega)).symm⟩
theorem Eff.mem_A {x : Eff Nat} {a} : a ∈ x.A ↔ ∃ j < x.c, x.a j = a := by
  simp only [Eff.c, Eff.a, List.mem_iff_getElem]
  constructor <;> rintro ⟨j, hj, e⟩ <;> exact ⟨j, hj, by simpa [List.getD, hj] using e⟩

theorem sharing_desc_rho (hP : P.Ok) (hH : InjR 6 H) (an an' : Nat) (X Y : WForm) : RingSharing P H an an' X Y := by
  intro hX hY hs
  have d : ∀ i j, (X.op P H i).desc H = (Y.op P H j).desc H → (X.v i).ρ = (Y.v j).ρ :=
    fun i j e => congrArg Opening.ρ ((Opening.desc_inj hH).1 e)
  have : ∃ i < X.eff.c, ∃ j < Y.eff.c, (X.v i).ρ = (Y.v j).ρ := by
    rcases hs with ⟨t, ht, t', ht', e⟩ | ⟨a, ha, ha'⟩ | e
    · obtain ⟨i, hi, a⟩ := hX.psi hP ht
      obtain ⟨j, hj, b⟩ := hY.psi hP ht'
      refine ⟨i, hi, j, hj, ?_⟩
      rcases a with ⟨s, a⟩ | a <;> rcases b with ⟨s', b⟩ | b <;> rw [a, b] at e
      · simp [hH.eq] at e; exact e.1
      · simp [hH.eq, Opening.desc] at e
      · simp [hH.eq, Opening.desc] at e
      · exact d _ _ e
    · obtain ⟨i, hi, a⟩ := Eff.mem_A.1 ha
      obtain ⟨j, hj, b⟩ := Eff.mem_A.1 ha'
      exact ⟨i, hi, j, hj, d _ _ (by rw [hX.desc hi, hY.desc hj, a, b])⟩
    · have e := (Eff.tx_inj hH).1 e
      exact ⟨0, hX.1.c_pos hP, 0, hY.1.c_pos hP,
        d _ _ (by rw [hX.desc (hX.1.c_pos hP), hY.desc (hY.1.c_pos hP), e])⟩
  obtain ⟨i, hi, j, hj, e⟩ := this
  obtain ⟨i', _, _, a, ga⟩ := (ring_balance hP hH an X hX).2 i hi
  obtain ⟨j', _, _, b, gb⟩ := (ring_balance hP hH an' Y hY).2 j hj
  rw [a, b] at e; simp [hH.eq] at e
  rw [← e.2] at gb
  refine ⟨⟨_, ga, gb⟩, ?_⟩
  generalize (X.v i').g = g at *
  simp only [WForm.grounds, List.mem_append, List.mem_map] at ga gb
  rcases ga with ⟨N, hN, a⟩ | a <;> rcases gb with ⟨N', hN', b⟩ | b
  · exact .inl ⟨N, hN, N', hN', a.trans b.symm⟩
  · subst a; simp [Full.cm, Tri.cm, hH.eq] at b
  · subst b; simp [Full.cm, Tri.cm, hH.eq] at a
  · right; simp at a b; refine ⟨a.1, ?_⟩; have := a.2.symm.trans b.2; simpa [hH.eq] using this

end
section
variable {P : Params} {H : Hash Nat} {h : List Nat → Nat}

theorem climb_append (x π π') : climb h x (π ++ π') = climb h (climb h x π) π' := by simp [climb]
theorem spell_concat (π : Path) (s) : spell (π ++ [s]) = spell π + 2 ^ π.length * s.1.toNat := by
  induction π with
  | nil => simp [spell]
  | cons a π ih => simp only [List.cons_append, spell, ih, List.length_cons]; ring
theorem spell_lt (π : Path) : spell π < 2 ^ π.length := by
  induction π with
  | nil => simp [spell]
  | cons a π ih => have := a.1.toNat_le; simp only [spell, List.length_cons, Nat.pow_succ]; omega
theorem climb_ne (hz : ∀ a, h a ≠ 0) {x} (hx : x ≠ 0) (π : Path) : climb h x π ≠ 0 := by
  induction π generalizing x with
  | nil => exact hx
  | cons s π ih => exact ih (hz _)
theorem tree_succ (d) {l : List Nat} (hl : l ≠ []) :
    tree h (d + 1) l = h [tree h d (l.take (2 ^ d)), tree h d (l.drop (2 ^ d))] := by
  cases l with | nil => exact absurd rfl hl | cons => rfl
theorem tree_nil (d) : tree h d [] = 0 := by cases d <;> rfl
theorem tree_climb (hi : ∀ a b, h a = h b → a = b) (hz : ∀ a, h a ≠ 0) {x} (hx : x ≠ 0) (π : Path) :
    ∀ l, climb h x π = tree h π.length l → l[spell π]? = some x := by
  induction π using List.reverseRecOn with
  | nil => intro l e; cases l <;> simp_all [climb, tree, spell]
  | append_singleton π s ih =>
    intro l e
    have hl : l ≠ [] := by rintro rfl; exact climb_ne hz hx _ (e.trans (tree_nil _))
    rw [climb_append, List.length_append, List.length_singleton, tree_succ _ hl] at e
    have e := hi _ _ e
    have lt := spell_lt π
    rw [spell_concat]
    obtain ⟨b, y⟩ := s
    cases b <;> simp [side] at e ⊢
    · have := ih _ e.1; rw [List.getElem?_take] at this; simpa [lt] using this
    · have := ih _ e.2; rw [List.getElem?_drop] at this; rw [Nat.add_comm]; exact this
theorem forest_climb (hP : 1 ≤ P.d) (hi : ∀ a b, h a = h b → a = b) (hz : ∀ a, h a ≠ 0) {x π ls}
    (hx : x ≠ 0) (c : Climbs P h x π (forest P h ls)) :
    index P π < ls.length ∧ x ∈ ls.getD (index P π) [] := by
  obtain ⟨c1, c2⟩ := c
  rw [← List.take_append_drop P.d π, climb_append] at c2
  have a := tree_climb hi hz (climb_ne hz hx (π.take P.d)) (π.drop P.d) (ls.map (tree h P.d))
    (by rw [c2, List.length_drop, c1, Nat.add_sub_cancel_left]; rfl)
  rw [List.getElem?_map, Option.map_eq_some_iff] at a
  obtain ⟨l, a, b⟩ := a
  have := tree_climb hi hz hx (π.take P.d) l (by rw [← b]; congr 1; simp; omega)
  refine ⟨(List.getElem?_eq_some_iff.1 a).1, ?_⟩
  unfold index; rw [List.getD, a]; exact List.mem_of_getElem? this
theorem path_climb_sound (hP : P.Ok) (hH : InjR 6 H) (t : Tag) [Ok 6 t t] [Zo 6 t] {x π ls} (hx : x ≠ 0)
    (c : Climbs P (H t) x π (forest P (H t) ls)) :
    index P π < ls.length ∧ x ∈ ls.getD (index P π) [] :=
  forest_climb hP.d (fun _ _ e => (hH.eq.1 e).2) (fun _ => hH.ne) hx c

theorem sibs_len (d l i) : (sibs h d l i).length = d := by
  induction d generalizing l i with
  | zero => rfl
  | succ d ih => unfold sibs; split <;> simp [ih]
theorem sibs_ok (d l i x) (hi : i < 2 ^ d) (hx : l[i]? = some x) :
    climb h x (sibs h d l i) = tree h d l ∧ spell (sibs h d l i) = i := by
  induction d generalizing l i with
  | zero =>
    obtain rfl : i = 0 := by simpa using hi
    cases l <;> simp_all [sibs, climb, tree, spell]
  | succ d ih =>
    have hl : l ≠ [] := by rintro rfl; simp at hx
    unfold sibs; rw [tree_succ _ hl]; split
    · rename_i c
      obtain ⟨a, b⟩ := ih (l.take (2 ^ d)) i c (by rw [List.getElem?_take]; simpa [c] using hx)
      rw [climb_append, a, spell_concat, b]; simp [climb, side]
    · rename_i c
      obtain ⟨a, b⟩ := ih (l.drop (2 ^ d)) (i - 2 ^ d) (by rw [Nat.pow_succ] at hi; omega)
        (by rw [List.getElem?_drop, ← hx]; congr 1; omega)
      rw [climb_append, a, spell_concat, b, sibs_len]; simp [climb, side]; omega
theorem paths_complete (h : List Nat → Nat) {ls : List (List Nat)} {i x} (hm : ls.length ≤ 2 ^ P.d')
    (hi : i < ls.length) (hl : (ls.getD i []).length ≤ 2 ^ P.d) (hx : x ∈ ls.getD i []) :
    Climbs P h x (pathTo P h ls i x) (forest P h ls) ∧ index P (pathTo P h ls i x) = i := by
  have lt := List.idxOf_lt_length_of_mem hx
  obtain ⟨a, _⟩ := sibs_ok (h := h) P.d (ls.getD i []) _ x (lt.trans_le hl)
    (by rw [List.getElem?_eq_getElem lt]; simp)
  obtain ⟨b, c⟩ := sibs_ok (h := h) P.d' (ls.map (tree h P.d)) i (tree h P.d (ls.getD i []))
    (hi.trans_le hm) (by simp [List.getD, hi])
  refine ⟨⟨by simp [pathTo, sibs_len], ?_⟩, ?_⟩
  · rw [pathTo, climb_append, a, b]; rfl
  · rw [index, pathTo, List.drop_left' (sibs_len ..), c]

/-! gaps -/
theorem mem_ins {x y l} : y ∈ ins x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons z l ih => unfold ins; split; simp; split <;> simp_all; tauto
theorem ins_sorted {x l} (hl : l.Pairwise (· < ·)) : (ins x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [ins]
  | cons z l ih =>
    have ⟨a, b⟩ := List.pairwise_cons.1 hl
    unfold ins; split
    · rename_i c; refine List.pairwise_cons.2 ⟨?_, hl⟩
      intro w hw; rcases List.mem_cons.1 hw with rfl | hw; exact c; exact c.trans (a w hw)
    split
    · exact hl
    · refine List.pairwise_cons.2 ⟨?_, ih b⟩
      intro w hw; rcases mem_ins.1 hw with rfl | hw; omega; exact a w hw
theorem ins_len (x l) : (ins x l).length ≤ l.length + 1 := by
  induction l with
  | nil => simp [ins]
  | cons z l ih => unfold ins; split; simp; split <;> simp; omega
theorem mem_sort {y} {s : List Nat} : y ∈ s.foldr ins [] ↔ y ∈ s := by
  induction s <;> simp_all [mem_ins]
theorem sort_sorted (s : List Nat) : (s.foldr ins []).Pairwise (· < ·) := by
  induction s with | nil => simp | cons _ _ ih => exact ins_sorted ih
theorem sort_len (s : List Nat) : (s.foldr ins []).length ≤ s.length := by
  induction s with | nil => simp | cons x _ ih => exact (ins_len ..).trans (by simpa using ih)
theorem gaps_len (s : List Nat) : (gaps s).length ≤ s.length + 1 := by
  have := sort_len s; simp [gaps]; omega
theorem zip_gap {q lo hi : Nat} : ∀ (l : List Nat) (a : Nat), (a :: l).Pairwise (· < ·) →
    (lo, hi) ∈ (a :: l).zip (l ++ [0]) → lo < q → (q < hi ∨ hi = 0) → a ≤ lo ∧ q ∉ l
  | [], a, _, m, _, _ => by simp at m; simp [m.1]
  | b :: l, a, s, m, h1, h2 => by
    have ⟨s1, s2⟩ := List.pairwise_cons.1 s
    have ab := s1 b (by simp)
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at m
    rcases m with ⟨rfl, rfl⟩ | m
    · refine ⟨le_rfl, fun m => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · omega
      · have := (List.pairwise_cons.1 s2).1 q m; omega
    · have := zip_gap l b s2 m h1 h2
      refine ⟨by omega, fun m => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · omega
      · exact this.2 m
theorem gap_absent {s : List Nat} {q lo hi} (hz : 0 ∉ s) (m : (lo, hi) ∈ gaps s) (h1 : lo < q)
    (h2 : q < hi ∨ hi = 0) : q ∉ s := fun hq =>
  (zip_gap _ 0 (List.pairwise_cons.2 ⟨fun a ha => Nat.pos_of_ne_zero fun e => hz (e ▸ mem_sort.1 ha),
    sort_sorted s⟩) m h1 h2).2 (mem_sort.2 hq)
theorem zip_find {q : Nat} : ∀ (l : List Nat) (a : Nat), a < q → q ∉ l →
    ∃ g ∈ (a :: l).zip (l ++ [0]), g.1 < q ∧ (q < g.2 ∨ g.2 = 0)
  | [], a, h, _ => ⟨(a, 0), by simp, h, .inr rfl⟩
  | b :: l, a, h, m => by
    simp only [List.mem_cons, not_or] at m
    by_cases c : q < b
    · exact ⟨(a, b), by simp, h, .inl c⟩
    · obtain ⟨g, m, r⟩ := zip_find l b (by omega) m.2
      exact ⟨g, by simp only [List.cons_append, List.zip_cons_cons]; exact List.mem_cons_of_mem _ m, r⟩
theorem gap_exists {s : List Nat} {q} (h0 : q ≠ 0) (hq : q ∉ s) :
    ∃ g ∈ gaps s, g.1 < q ∧ (q < g.2 ∨ g.2 = 0) :=
  zip_find _ 0 (by omega) fun m => hq (mem_sort.1 m)

/-! forms -/
theorem mem_forms {α} {ch : List (List α)} {x} : x ∈ forms ch ↔ ∃ b, ch[x.1]? = some b ∧ x.2 ∈ b := by
  simp only [forms, List.mem_flatMap, List.mem_map, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨b, hb, Y, hY, rfl⟩; exact ⟨_, hb, hY⟩
  · rintro ⟨b, hb, hY⟩; exact ⟨(b, x.1), hb, _, hY, rfl⟩
theorem forms_lt {α} {ch : List (List α)} {x} (m : x ∈ forms ch) : x.1 < ch.length := by
  obtain ⟨b, hb, _⟩ := mem_forms.1 m; exact (List.getElem?_eq_some_iff.1 hb).1
theorem forms_concat {α} (ch : List (List α)) (b) :
    forms (ch ++ [b]) = forms ch ++ b.map fun Y => (ch.length, Y) := by
  simp [forms, List.zipIdx_append]
theorem forms_pub (ch : WChain) : forms ch.pub = (forms ch).map fun x => (x.1, x.2.toForm) := by
  induction ch using List.reverseRecOn with
  | nil => rfl
  | append_singleton ch b ih =>
    simp only [WChain.pub, List.map_append, List.map_cons, List.map_nil, forms_concat] at ih ⊢
    rw [ih]; simp [Function.comp_def]
theorem forms_sorted {α} (ch : List (List α)) : (forms ch).Pairwise fun x y => x.1 ≤ y.1 := by
  induction ch using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton ch b ih =>
    rw [forms_concat, List.pairwise_append]
    refine ⟨ih, by simp [List.pairwise_map, List.pairwise_of_forall], fun x hx y hy => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy; exact (forms_lt hx).le
theorem mem_forms_take {α} {ch : List (List α)} {x ℓ} :
    x ∈ forms (ch.take ℓ) ↔ x ∈ forms ch ∧ x.1 < ℓ := by
  simp only [mem_forms, List.getElem?_take]; split <;> simp_all
@[simp] theorem pub_len (ch : WChain) : ch.pub.length = ch.length := by simp [WChain.pub]
theorem pub_concat (ch : WChain) (b) : WChain.pub (ch ++ [b]) = ch.pub ++ [b.map (·.toForm)] := by
  simp [WChain.pub]
theorem mem_shown {ch : Chain} {a} :
    a ∈ shown P ch ↔ ∃ x ∈ forms ch, ∃ p ∈ x.2.pairs, a = ⟨x.1 / P.E, x.2.e, p⟩ := by
  simp only [shown, List.mem_flatMap, List.mem_map, eq_comm]
theorem mem_F {ch : Chain} {f q} : q ∈ F P ch f ↔ ∃ a ∈ shown P ch, a.filed = (f, q) := by
  simp only [F, List.mem_map, List.mem_filter, decide_eq_true_eq, Shown.filed, Prod.mk.injEq, and_assoc]
theorem leaf_iff {ch : Chain} {w} :
    Leaf ch w ↔ ∃ x ∈ forms ch, (∃ p ∈ x.2.pairs, p.1 = w) ∨ w = x.2.cms := by
  simp only [Leaf, leaves, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_singleton, mem_forms]
  constructor
  · rintro ⟨b, hb, Y, hY, r⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hb
    exact ⟨(i, Y), ⟨b, hi, hY⟩, r⟩
  · rintro ⟨x, ⟨b, hb, hY⟩, r⟩; exact ⟨b, List.mem_of_getElem? hb, _, hY, r⟩
theorem ep_mul_le (ℓ) : ep P ℓ * P.E ≤ ℓ := (Nat.div_mul_le_self ..).trans (by omega)
theorem ep_le {ℓ h} (hl : ℓ ≤ h) : ep P ℓ ≤ h / P.E := Nat.div_le_div_right (by omega)
theorem F_final (hP : P.Ok) {ch : Chain} {ℓ f q} (hf : f < ep P ℓ) : q ∈ F P (ch.take ℓ) f ↔ q ∈ F P ch f := by
  simp only [mem_F, mem_shown, mem_forms_take]
  constructor
  · rintro ⟨a, ⟨x, ⟨hx, _⟩, r⟩, e⟩; exact ⟨a, ⟨x, hx, r⟩, e⟩
  · rintro ⟨a, ⟨x, hx, p, hp, rfl⟩, e⟩
    refine ⟨_, ⟨x, ⟨hx, ?_⟩, p, hp, rfl⟩, e⟩
    have e : x.1 / P.E = f := congrArg Prod.fst e
    have := (Nat.div_lt_iff_lt_mul (k := P.E) (by have := hP.L; omega)).1 (e ▸ hf)
    exact this.trans_le (ep_mul_le ℓ)
theorem heights (hP : P.Ok) (ℓ) : ℓ + (P.E - P.L) ≤ (ep P ℓ + 2) * P.E := by
  have hL := hP.L
  have := Nat.div_add_mod (ℓ - 1 - P.L) P.E
  have := Nat.mod_lt (ℓ - 1 - P.L) (show 0 < P.E by omega)
  rw [Nat.add_mul, ep, Nat.mul_comm]; omega

end
section
variable {P : Params} {H : Hash Nat}

def PairsOk (H : Hash Nat) (Y : WForm) : Prop := Y.pairs =
    (List.range Y.eff.c).flatMap fun j => (Y.v j).acts.map (·.pair H (Y.v j).ρ Y.e)
structure Base (P : Params) (H : Hash Nat) (ch : WChain) : Prop where
  n2 : ∀ x ∈ forms ch, N2 P x.1 x.2.toForm
  n4 : N4 P ch.pub
  pairs : ∀ x ∈ forms ch, PairsOk H x.2
  cms : ∀ x ∈ forms ch, x.2.cms = x.2.change.cm H
  v : ∀ x ∈ forms ch, ∀ j < x.2.eff.c, V1 H (x.2.inst P (anchor P H (ch.pub.take x.2.ℓ)) j) (x.2.v j) ∧
    V7 P H (x.2.v j) ∧ V8 P H (x.2.inst P (anchor P H (ch.pub.take x.2.ℓ)) j) (x.2.v j)
  bal : ∀ x ∈ forms ch, Bal H x.2
theorem mem_pub {ch : WChain} {x} (hx : x ∈ forms ch) : (x.1, x.2.toForm) ∈ forms ch.pub := by
  rw [forms_pub]; exact List.mem_map.2 ⟨x, hx, rfl⟩
theorem of_mem_pub {ch : WChain} {y} (hy : y ∈ forms ch.pub) : ∃ x ∈ forms ch, y = (x.1, x.2.toForm) := by
  rw [forms_pub] at hy; obtain ⟨x, hx, e⟩ := List.mem_map.1 hy; exact ⟨x, hx, e.symm⟩
theorem WitV.ring {ch : WChain} (h : WitV P H ch) {x} (hx : x ∈ forms ch) :
    Ring P H (anchor P H (ch.pub.take x.2.ℓ)) x.2 := ⟨(h.1.2.2.1 _ (mem_pub hx)).1, h.2 x hx⟩
theorem WitV.base (hP : P.Ok) (hH : InjR 6 H) {ch : WChain} (h : WitV P H ch) : Base P H ch where
  n2 _ hx := (h.1.2.2.1 _ (mem_pub hx)).2.1
  n4 := h.1.2.2.2
  pairs _ hx := (h.ring hx).pairs hP
  cms _ hx := ((h.ring hx).last hP).2.2.2
  v x hx j hj := have v := h.2 x hx j hj; ⟨v.1, v.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2⟩
  bal _ hx := (h.ring hx).bal hP hH

theorem mem_Yins {Y : WForm} {N} : N ∈ Y.ins ↔ ∃ j < Y.eff.c, N ∈ (Y.v j).ins := by simp [WForm.ins]
theorem mem_Youts {Y : WForm} {t} : t ∈ Y.outs H ↔ ∃ j < Y.eff.c, t ∈ (Y.v j).outs H := by
  simp [WForm.outs]
theorem outs_pad {Y : WForm} {t} (h : t ∈ Y.outs H) : ∃ a, t.ψ = H .pad a := by
  obtain ⟨j, _, h⟩ := mem_Youts.1 h
  obtain ⟨_, _, _, _, e⟩ := Cell.mem_outs.1 h; exact ⟨_, e⟩
theorem PairsOk.mem {Y : WForm} (h : PairsOk H Y) {p} : p ∈ Y.pairs ↔
    (∃ N ∈ Y.ins, p = (N.nf H Y.e, N.nf H (Y.e + 1))) ∨ ∃ t ∈ Y.outs H, p = (t.cm H, t.ψ) := by
  rw [h]; simp only [List.mem_flatMap, List.mem_range, List.mem_map, mem_Yins, mem_Youts]
  constructor
  · rintro ⟨j, hj, a, ha, rfl⟩
    cases a with
    | spend N θ => exact .inl ⟨N, ⟨j, hj, Cell.mem_ins.2 ⟨θ, ha⟩⟩, rfl⟩
    | out ak v θ κ s => exact .inr ⟨_, ⟨j, hj, Cell.mem_outs.2 ⟨ak, θ, s, ha, rfl⟩⟩, rfl⟩
  · rintro (⟨N, ⟨j, hj, m⟩, rfl⟩ | ⟨t, ⟨j, hj, m⟩, rfl⟩)
    · obtain ⟨θ, m⟩ := Cell.mem_ins.1 m; exact ⟨j, hj, _, m, rfl⟩
    · obtain ⟨ak, θ, s, m, e⟩ := Cell.mem_outs.1 m
      refine ⟨j, hj, _, m, ?_⟩; cases t; simp_all [Act.pair, Act.tri]
theorem mem_shows {Y : Form} {w} : w ∈ Y.shows ↔ ∃ p ∈ Y.pairs, p.1 = w ∨ p.2 = w := by
  simp only [Form.shows, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, eq_comm]
theorem PairsOk.shows {Y : WForm} (h : PairsOk H Y) {w} : w ∈ Y.shows ↔
    (∃ N ∈ Y.ins, w = N.nf H Y.e ∨ w = N.nf H (Y.e + 1)) ∨ ∃ t ∈ Y.outs H, w = t.cm H ∨ w = t.ψ := by
  simp only [mem_shows, h.mem]
  constructor
  · rintro ⟨p, ⟨N, m, rfl⟩ | ⟨t, m, rfl⟩, e⟩
    · exact .inl ⟨N, m, e.imp .symm .symm⟩
    · exact .inr ⟨t, m, e.imp .symm .symm⟩
  · rintro (⟨N, m, e⟩ | ⟨t, m, e⟩)
    · exact ⟨_, .inl ⟨N, m, rfl⟩, e.imp .symm .symm⟩
    · exact ⟨_, .inr ⟨t, m, rfl⟩, e.imp .symm .symm⟩
theorem nf_ne_cm (hH : InjR 6 H) {N : Full Nat} {f} {t : Tri Nat} : N.nf H f ≠ t.cm H := by
  simp [Full.nf, Tri.cm, hH.eq]
theorem nf_ne_out (hH : InjR 6 H) {N : Full Nat} {f} {Y : WForm} {t} (h : t ∈ Y.outs H) : N.nf H f ≠ t.ψ := by
  obtain ⟨a, e⟩ := outs_pad h; simp [Full.nf, e, hH.eq]
theorem cm_ne_out (hH : InjR 6 H) {t' : Tri Nat} {Y : WForm} {t} (h : t ∈ Y.outs H) : t'.cm H ≠ t.ψ := by
  obtain ⟨a, e⟩ := outs_pad h; simp [Tri.cm, e, hH.eq]
theorem PairsOk.nf (hH : InjR 6 H) {Y : WForm} (h : PairsOk H Y) {N : Full Nat} {f}
    (m : N.nf H f ∈ Y.shows) : ∃ N' ∈ Y.ins, N.mk' H = N'.mk' H := by
  rcases h.shows.1 m with ⟨N', m, e | e⟩ | ⟨t, m, e | e⟩
  · exact ⟨N', m, ((Full.nf_inj hH).1 e).1⟩
  · exact ⟨N', m, ((Full.nf_inj hH).1 e).1⟩
  · exact absurd e (nf_ne_cm hH)
  · exact absurd e (nf_ne_out hH m)
theorem F_shows {ch : Chain} {f q} (m : q ∈ F P ch f) : ∃ x ∈ forms ch, q ∈ x.2.shows := by
  obtain ⟨a, ha, e⟩ := mem_F.1 m
  obtain ⟨x, hx, p, hp, rfl⟩ := mem_shown.1 ha
  refine ⟨x, hx, mem_shows.2 ⟨p, hp, ?_⟩⟩
  have e : (if _ then p.1 else p.2) = q := congrArg Prod.snd e
  split at e; exact .inl e; exact .inr e
theorem Base.leaf (hH : InjR 6 H) {ch} (B : Base P H ch) {x} (hx : x ∈ forms ch) {t : Tri Nat} :
    ((∃ p ∈ x.2.pairs, p.1 = t.cm H) ∨ t.cm H = x.2.cms) ↔ t ∈ x.2.makes H := by
  rw [B.cms x hx, Tri.cm_inj hH, WForm.makes, List.mem_append, List.mem_singleton]
  refine or_congr_left ⟨?_, fun m => ⟨_, (B.pairs x hx).mem.2 (.inr ⟨t, m, rfl⟩), rfl⟩⟩
  rintro ⟨p, hp, e⟩
  rcases (B.pairs x hx).mem.1 hp with ⟨N, _, rfl⟩ | ⟨t', m, rfl⟩
  · exact absurd e (nf_ne_cm hH)
  · exact (Tri.cm_inj hH).1 e ▸ m
theorem mem_made {ch : WChain} {t} : t ∈ made H ch ↔ ∃ x ∈ forms ch, t ∈ x.2.makes H := by
  simp only [made, List.mem_flatMap]
theorem mem_spent {ch : WChain} {N} : N ∈ spent ch ↔ ∃ x ∈ forms ch, N ∈ x.2.ins := by
  simp only [spent, List.mem_flatMap]
theorem Base.leaf_iff (hH : InjR 6 H) {ch} (B : Base P H ch) {t : Tri Nat} :
    Leaf ch.pub (t.cm H) ↔ t ∈ made H ch := by
  rw [PrunedLedger.leaf_iff, mem_made]
  constructor
  · rintro ⟨y, hy, r⟩; obtain ⟨x, hx, rfl⟩ := of_mem_pub hy; exact ⟨x, hx, (B.leaf hH hx).1 r⟩
  · rintro ⟨x, hx, r⟩; exact ⟨_, mem_pub hx, (B.leaf hH hx).2 r⟩
theorem Base.F_ne (hH : InjR 6 H) {ch} (B : Base P H ch) (f) : 0 ∉ F P ch.pub f := fun m => by
  obtain ⟨y, hy, m⟩ := F_shows m
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  rcases (B.pairs x hx).shows.1 m with ⟨N', m, e | e⟩ | ⟨t, m, e | e⟩
  · exact hH.ne e.symm
  · exact hH.ne e.symm
  · exact hH.ne e.symm
  · obtain ⟨a, e'⟩ := outs_pad m; exact hH.ne (e'.symm.trans e.symm)

theorem Base.birth_absence (hP : P.Ok) (hH : InjR 6 H) {ch} (B : Base P H ch) {ℓ x w} (hl : ℓ ≤ ch.length)
    (ha : x.an = anchor P H (ch.pub.take ℓ)) (v1 : V1 H x w) (v7 : V7 P H w) (v8 : V8 P H x w) :
    x.e = ep P ℓ ∧ ∀ s ∈ w.spends,
    (index P s.2.π < ℓ ∧ ∃ Y, (index P s.2.π, Y) ∈ forms ch ∧ s.1.tri H ∈ Y.makes H) ∧
    ∀ f < x.e, s.2.birth P ≤ f → s.1.nf H f ∉ F P ch.pub f := by
  have len : (ch.pub.take ℓ).length = ℓ := by simp [hl]
  have e := v1.symm.trans ha
  simp only [anchor, hH.eq, true_and, List.cons.injEq, and_true, len] at e
  obtain ⟨e1, e2, e3⟩ := e
  refine ⟨e1, fun s hs => ⟨?_, fun f hf hb => ?_⟩⟩
  · have c := v7.2 s hs
    rw [e2] at c
    obtain ⟨a, b⟩ := path_climb_sound hP hH .nd (hH.ne) c
    rw [List.length_map, len] at a
    refine ⟨a, ?_⟩
    have a' : index P s.2.π < ch.length := by omega
    simp only [List.getD, List.getElem?_map, List.getElem?_take, a, if_true, WChain.pub,
      List.getElem?_eq_getElem a', Option.map_some, Option.getD_some, leaves, List.mem_flatMap,
      List.mem_map, List.mem_append, List.mem_singleton] at b
    obtain ⟨_, ⟨Y, hY, rfl⟩, b⟩ := b
    have m : (index P s.2.π, Y) ∈ forms ch := mem_forms.2 ⟨_, List.getElem?_eq_getElem a', hY⟩
    exact ⟨Y, m, (B.leaf hH m).1 b⟩
  · obtain ⟨r, _, i, h1, h2, c⟩ := v8.1 s hs f hf hb
    rw [e3] at c
    obtain ⟨a, b⟩ := path_climb_sound hP hH .hn (hH.ne) c
    rw [e1] at hf
    simp only [i, files, len, List.getD, List.getElem?_map, List.getElem?_range hf, Option.map_some,
      Option.getD_some, file, List.mem_map, hH.eq, true_and, List.cons.injEq, and_true] at b
    obtain ⟨⟨lo, hi⟩, m, rfl, rfl⟩ := b
    rw [← F_final hP hf]
    exact gap_absent (fun z => B.F_ne hH f ((F_final hP hf).1 z)) m h1 h2
theorem birth_absence_chain (hP : P.Ok) (hH : InjR 6 H) (ch : WChain) (ℓ x w) : BirthOrder P H ch ℓ x w :=
  fun h hl ha v => (h.base hP hH).birth_absence hP hH hl ha v.1 v.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2

theorem Base.spend (hP : P.Ok) (hH : InjR 6 H) {ch} (B : Base P H ch) {x} (hx : x ∈ forms ch) {s}
    (hs : s ∈ x.2.spends) : (index P s.2.π < x.1 ∧ ∃ Y, (index P s.2.π, Y) ∈ forms ch ∧
      s.1.tri H ∈ Y.makes H) ∧ ∀ f < x.2.e, s.2.birth P ≤ f → s.1.nf H f ∉ F P ch.pub f := by
  simp only [WForm.spends, List.mem_flatMap, List.mem_range] at hs
  obtain ⟨j, hj, hs⟩ := hs
  obtain ⟨a, b, c⟩ := B.v x hx j hj
  have n := (B.n2 x hx).1
  have := (B.birth_absence hP hH (n.trans (forms_lt hx).le) rfl a b c).2 s hs
  exact ⟨⟨this.1.1.trans_le n, this.1.2⟩, this.2⟩
theorem spends_fst {Y : WForm} (h : ∀ j < Y.eff.c, V7 P H (Y.v j)) : Y.spends.map (·.1) = Y.ins := by
  unfold WForm.spends WForm.ins; rw [List.map_flatMap]
  exact List.flatMap_congr fun j hj => List.map_fst_zip (h j (List.mem_range.1 hj)).1.ge
theorem flat_sub {α β} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, (f a).Sublist (g a)) →
    (l.flatMap f).Sublist (l.flatMap g)
  | [], _ => .slnil
  | a :: _, h => (h a (by simp)).append (flat_sub fun b hb => h b (by simp [hb]))
theorem PairsOk.ins_sub {Y : WForm} (h : PairsOk H Y) :
    (Y.ins.map fun N => (N.nf H Y.e, N.nf H (Y.e + 1))).Sublist Y.pairs := by
  rw [h, WForm.ins, List.map_flatMap]
  refine flat_sub fun j _ => ?_
  unfold Cell.ins
  induction (Y.v j).acts with
  | nil => simp
  | cons a l ih =>
    cases a with
    | spend => exact ih.cons_cons _
    | out => exact ih.cons _
theorem PairsOk.outs_sub {Y : WForm} (h : PairsOk H Y) :
    ((Y.outs H).map fun t => (t.cm H, t.ψ)).Sublist Y.pairs := by
  rw [h, WForm.outs, List.map_flatMap]
  refine flat_sub fun j _ => ?_
  unfold Cell.outs
  induction (Y.v j).acts with
  | nil => simp
  | cons a l ih =>
    cases a with
    | spend => exact ih.cons _
    | out => exact ih.cons_cons _
def sp (ch : WChain) : List ((Nat × WForm) × Full Nat × Evid) :=
  (forms ch).flatMap fun x => x.2.spends.map fun s => (x, s)
theorem mem_sp {ch a} : a ∈ sp ch ↔ a.1 ∈ forms ch ∧ a.2 ∈ a.1.2.spends := by
  simp only [sp, List.mem_flatMap, List.mem_map]
  exact ⟨by rintro ⟨x, hx, s, hs, rfl⟩; exact ⟨hx, hs⟩, fun h => ⟨_, h.1, _, h.2, rfl⟩⟩
theorem Base.spend_window_form (hP : P.Ok) (hH : InjR 6 H) {ch} (B : Base P H ch) : (sp ch).Pairwise fun a b =>
    a.2.1.mk' H = b.2.1.mk' H → a.1.1 / P.E < b.2.2.birth P := by
  let g : (Nat × WForm) × Full Nat × Evid → Shown := fun a =>
    ⟨a.1.1 / P.E, a.1.2.e, (a.2.1.nf H a.1.2.e, a.2.1.nf H (a.1.2.e + 1))⟩
  have sub : ((sp ch).map g).Sublist (shown P ch.pub) := by
    rw [shown, forms_pub, List.flatMap_map, sp, List.map_flatMap]
    refine flat_sub fun x hx => ?_
    have := ((B.pairs x hx).ins_sub).map fun p => (⟨x.1 / P.E, x.2.e, p⟩ : Shown)
    rw [← spends_fst fun j hj => (B.v x hx j hj).2.1] at this
    simp only [List.map_map] at this ⊢; exact this
  have p1 := List.pairwise_map.1 (B.n4.sublist sub)
  have p2 : (sp ch).Pairwise fun a b => a.1.1 ≤ b.1.1 := by
    rw [sp, List.pairwise_flatMap]
    refine ⟨fun x _ => by simp [List.pairwise_map, List.pairwise_of_forall], (forms_sorted ch).imp ?_⟩
    intro x y h a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb; exact h
  refine (p1.and p2).imp_of_mem fun {a b} ha hb ⟨⟨c1, c2⟩, le⟩ e => ?_
  have ma := sub.subset (List.mem_map_of_mem ha)
  obtain ⟨ha, ha'⟩ := mem_sp.1 ha; obtain ⟨hb, hb'⟩ := mem_sp.1 hb
  obtain ⟨n1, n2, n3⟩ := B.n2 _ ha
  have n4 := n3.trans (ep_le n1)
  have fl : (g a).filed = (a.1.1 / P.E, b.2.1.nf H (a.1.1 / P.E)) := by
    simp only [g, Shown.filed, Full.nf, ← e]
    split
    · rename_i c; rw [c]
    · rw [show a.1.1 / P.E = a.1.2.e + 1 by omega]
  have le' : a.1.1 / P.E ≤ b.1.2.e + 1 := (Nat.div_le_div_right le).trans (B.n2 _ hb).2.1
  rw [fl] at c1 c2
  by_contra hc
  refine (B.spend hP hH hb hb').2 (a.1.1 / P.E) ?_ (by omega) (mem_F.2 ⟨_, ma, fl⟩)
  have d1 : a.1.1 / P.E ≠ b.1.2.e := fun d => c1 (by rw [d])
  have d2 : a.1.1 / P.E ≠ b.1.2.e + 1 := fun d => c2 (by rw [d])
  omega
theorem spend_window_chain (hP : P.Ok) (hH : InjR 6 H) (ch : WChain) : SpendWindow P H ch := fun h => by
  have := (h.base hP hH).spend_window_form hP hH
  rw [show ((forms ch).flatMap fun x => x.2.spends.map fun s => (x.1, s)) =
    (sp ch).map fun a => (a.1.1, a.2) by simp [sp, List.map_flatMap, Function.comp_def]]
  exact List.pairwise_map.2 this

end
section
variable {P : Params} {H : Hash Nat} {ch : WChain}

theorem Base.ins_sp (B : Base P H ch) {x} (hx : x ∈ forms ch) {N} (m : N ∈ x.2.ins) :
    ∃ s ∈ x.2.spends, s.1 = N := by
  rw [← spends_fst fun j hj => (B.v x hx j hj).2.1] at m; exact List.mem_map.1 m
theorem Base.earlier (hP : P.Ok) (hH : InjR 6 H) (B : Base P H ch) {x} (hx : x ∈ forms ch) {N}
    (m : N ∈ x.2.ins) : ∃ y ∈ forms ch, y.1 < x.1 ∧ N.tri H ∈ y.2.makes H := by
  obtain ⟨s, hs, rfl⟩ := B.ins_sp hx m
  obtain ⟨⟨a, Y, b, c⟩, _⟩ := B.spend hP hH hx hs
  exact ⟨_, b, a, c⟩
theorem Base.spent_made (hP : P.Ok) (hH : InjR 6 H) (B : Base P H ch) {N} (m : N ∈ spent ch) :
    N.tri H ∈ made H ch := by
  obtain ⟨x, hx, m⟩ := mem_spent.1 m
  obtain ⟨y, hy, _, c⟩ := B.earlier hP hH hx m
  exact mem_made.2 ⟨y, hy, c⟩
def OneBirth (H : Hash Nat) (ch : WChain) (h : Nat) : Prop := ∀ x ∈ forms ch, ∀ y ∈ forms ch,
  x.1 < h → y.1 < h → x.1 ≠ y.1 → ¬ SamePsi H x.2 y.2
theorem sp_sorted (ch : WChain) : (sp ch).Pairwise fun a b => a.1.1 ≤ b.1.1 := by
  rw [sp, List.pairwise_flatMap]
  refine ⟨fun x _ => by simp [List.pairwise_map, List.pairwise_of_forall], (forms_sorted ch).imp ?_⟩
  intro x y h a ha b hb
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb; exact h
theorem spent_once_step (hP : P.Ok) (hH : InjR 6 H) (B : Base P H ch) {h} (A : OneBirth H ch h) :
    (sp ch).Pairwise fun a b => b.1.1 ≤ h → a.2.1 ≠ b.2.1 := by
  refine ((B.spend_window_form hP hH).and (sp_sorted ch)).imp_of_mem fun {a b} ha hb ⟨l, le⟩ hh e => ?_
  obtain ⟨ha, ha'⟩ := mem_sp.1 ha; obtain ⟨hb, hb'⟩ := mem_sp.1 hb
  obtain ⟨⟨a1, X, a2, a3⟩, _⟩ := B.spend hP hH ha ha'
  obtain ⟨⟨b1, Y, b2, b3⟩, _⟩ := B.spend hP hH hb hb'
  have l := l (by rw [e])
  have : index P a.2.2.π = index P b.2.2.π := by
    by_contra c
    exact A _ a2 _ b2 (by simp only; omega) (by simp only; omega) c ⟨_, a3, _, b3, by rw [e]⟩
  have : b.2.2.birth P ≤ a.1.1 / P.E := Nat.div_le_div_right (by omega)
  omega
theorem unshared_step (hP : P.Ok) (hH : InjR 6 H) (W : Wd P H ch) {h} (A : OneBirth H ch h) :
    (forms ch).Pairwise fun x y => y.1 ≤ h → ¬ (SamePsi H x.2 y.2 ∨ (∃ a ∈ x.2.eff.A, a ∈ y.2.eff.A) ∨
      x.2.eff.tx H = y.2.eff.tx H) := by
  have B := W.1.base hP hH
  have b := spent_once_step hP hH B A
  rw [sp, List.pairwise_flatMap] at b
  have n := W.2
  rw [N6, forms_pub, List.pairwise_map] at n
  refine (b.2.and n).imp_of_mem fun {x y} hx hy ⟨b, n⟩ hh s => ?_
  rcases (sharing_desc_rho hP hH _ _ _ _ (W.1.ring hx) (W.1.ring hy) s).2 with ⟨N, m, N', m', e⟩ | ⟨a, e⟩
  · obtain ⟨s, hs, rfl⟩ := B.ins_sp hx m
    obtain ⟨s', hs', rfl⟩ := B.ins_sp hy m'
    exact b _ (List.mem_map_of_mem hs) _ (List.mem_map_of_mem hs') hh ((Full.cm_inj hH).1 e)
  · exact n a e
theorem SamePsi.symm {X Y} : SamePsi H X Y → SamePsi H Y X := fun ⟨t, a, u, b, e⟩ => ⟨u, b, t, a, e.symm⟩
theorem oneBirth (hP : P.Ok) (hH : InjR 6 H) (W : Wd P H ch) (h) : OneBirth H ch h := by
  induction h with
  | zero => intro _ _ _ _ h; omega
  | succ h ih =>
    have c : (forms ch).Pairwise fun x y => x.1 < h + 1 → y.1 < h + 1 → x.1 ≠ y.1 → ¬ SamePsi H x.2 y.2 :=
      (unshared_step hP hH W ih).imp fun c _ b _ s => c (by omega) (.inl s)
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
    rcases Nat.lt_trichotomy i j with l | rfl | l
    · exact List.pairwise_iff_getElem.1 c i j hi hj l
    · exact fun _ _ n => absurd rfl n
    · exact fun a b n s => List.pairwise_iff_getElem.1 c j i hj hi l b a n.symm s.symm
theorem Wd.far (hP : P.Ok) (hH : InjR 6 H) (W : Wd P H ch) :
    (forms ch).Pairwise fun x y => ¬ (SamePsi H x.2 y.2 ∨ (∃ a ∈ x.2.eff.A, a ∈ y.2.eff.A) ∨
      x.2.eff.tx H = y.2.eff.tx H) :=
  (unshared_step hP hH W (oneBirth hP hH W ch.length)).imp_of_mem fun _ hy c => c (forms_lt hy).le
theorem snd_sub (l : List (Nat × Nat)) : (l.map (·.2)).Sublist (l.flatMap fun p => [p.1, p.2]) := by
  induction l with
  | nil => simp
  | cons a l ih => exact (ih.cons_cons _).cons _
theorem Ring.change_psi (hP : P.Ok) {an Y} (h : Ring P H an Y) : ∃ a, Y.change.ψ = H .cell a :=
  ⟨_, (h.desc (j := Y.eff.c - 1) (by have := h.1.c_pos hP; omega)).symm⟩
theorem Ring.makes_nodup (hP : P.Ok) (hH : InjR 6 H) {an Y} (h : Ring P H an Y)
    (n : ((Y.outs H).map (·.ψ)).Nodup) : ((Y.makes H).map (·.ψ)).Nodup := by
  rw [WForm.makes, List.map_append, List.nodup_append]
  refine ⟨n, by simp, fun a ha b hb e => ?_⟩
  obtain ⟨t, m, rfl⟩ := List.mem_map.1 ha
  obtain ⟨x, e1⟩ := outs_pad m
  obtain ⟨y, e2⟩ := h.change_psi hP
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
  rw [hb, e1, e2, hH.eq] at e; simp at e
theorem Wd.psi_nodup (hP : P.Ok) (hH : InjR 6 H) (W : Wd P H ch) : ((made H ch).map (·.ψ)).Nodup := by
  rw [made, List.map_flatMap, List.Nodup, List.pairwise_flatMap]
  refine ⟨fun x hx => (W.1.ring hx).makes_nodup hP hH ?_, (W.far hP hH).imp fun c a ha b hb e => ?_⟩
  · have n := (W.1.1.2.2.1 _ (mem_pub hx)).2.2
    have s := (PairsOk.outs_sub ((W.1.ring hx).pairs hP)).map (·.2)
    rw [List.map_map] at s
    exact (List.nodup_append.1 n).1.sublist (s.trans (snd_sub _))
  · obtain ⟨t, m, rfl⟩ := List.mem_map.1 ha; obtain ⟨u, m', rfl⟩ := List.mem_map.1 hb
    exact c (.inl ⟨t, m, u, m', e⟩)
theorem Wd.psi_inj (hP : P.Ok) (hH : InjR 6 H) (W : Wd P H ch) {t u} (a : t ∈ made H ch) (b : u ∈ made H ch)
    (e : t.ψ = u.ψ) : t = u := List.inj_on_of_nodup_map (W.psi_nodup hP hH) a b e
theorem Wd.mk_inj (hP : P.Ok) (hH : InjR 6 H) (W : Wd P H ch) {N N' : Full Nat} (a : N.tri H ∈ made H ch)
    (b : N'.tri H ∈ made H ch) (e : N.mk' H = N'.mk' H) : N = N' :=
  (Full.tri_inj hH).1 (W.psi_inj hP hH a b ((Full.mk_inj hH).1 e).2.2.2)

theorem Base.not_spent (B : Base P H ch) {N} (c : Credited P H ch.pub N) : N ∉ spent ch := fun m => by
  obtain ⟨x, hx, m⟩ := mem_spent.1 m
  exact c.2 _ (mem_shown.2 ⟨_, mem_pub hx, _, (B.pairs x hx).mem.2 (.inl ⟨N, m, rfl⟩), rfl⟩) rfl

theorem Wd.shown_nf (hP : P.Ok) (hH : InjR 6 H) (W : Wd P H ch) {N : Full Nat} (a : N.tri H ∈ made H ch)
    {x} (hx : x ∈ forms ch) {f} (m : N.nf H f ∈ x.2.shows) : N ∈ x.2.ins := by
  have B := W.1.base hP hH
  obtain ⟨N', m, e⟩ := (B.pairs x hx).nf hH m
  rwa [W.mk_inj hP hH a (B.spent_made hP hH (mem_spent.2 ⟨x, hx, m⟩)) e]
theorem Wd.credited_iff (hP : P.Ok) (hH : InjR 6 H) (W : Wd P H ch) {N : Full Nat} :
    Credited P H ch.pub N ↔ N.tri H ∈ made H ch ∧ N ∉ spent ch := by
  have B := W.1.base hP hH
  refine ⟨fun c => ⟨(B.leaf_iff hH).1 c.1, B.not_spent c⟩, fun c => ⟨(B.leaf_iff hH).2 c.1, fun a ha e => ?_⟩⟩
  obtain ⟨y, hy, p, hp, rfl⟩ := mem_shown.1 ha
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  exact c.2 (mem_spent.2 ⟨x, hx, W.shown_nf hP hH c.1 hx (mem_shows.2 ⟨p, hp, .inl e⟩)⟩)
theorem AtAnchor.made (hP : P.Ok) (hH : InjR 6 H) (W : WitV P H ch) {ℓ Y} (A : AtAnchor P H ch ℓ Y) {N}
    (m : N ∈ Y.ins) : N.tri H ∈ made H ch := by
  obtain ⟨j, hj, m⟩ := mem_Yins.1 m
  have v := A.2.2 j hj
  rw [← List.map_fst_zip v.2.2.2.2.2.2.1.1.ge] at m
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 m
  obtain ⟨⟨_, X, a, b⟩, _⟩ := (birth_absence_chain hP hH ch ℓ _ _ W A.1 rfl v).2 s hs
  exact mem_made.2 ⟨_, a, b⟩
theorem outs_makes {Y : WForm} {t} (m : t ∈ Y.outs H) : t ∈ Y.makes H := List.mem_append_left _ m
theorem meets_cases (hH : InjR 6 H) {X Y : WForm} (a : PairsOk H X) (b : PairsOk H Y)
    (m : Meets X.toForm Y.toForm) : (∃ N ∈ Y.ins, ∃ f, N.nf H f ∈ X.shows) ∨ SamePsi H X Y := by
  obtain ⟨w, m, m'⟩ := m
  rcases b.shows.1 m' with ⟨N, n, rfl | rfl⟩ | ⟨t, n, e⟩
  · exact .inl ⟨N, n, _, m⟩
  · exact .inl ⟨N, n, _, m⟩
  · right
    rcases a.shows.1 m with ⟨N, _, rfl | rfl⟩ | ⟨u, k, rfl | rfl⟩
    · exact (e.elim (nf_ne_cm hH) (nf_ne_out hH n)).elim
    · exact (e.elim (nf_ne_cm hH) (nf_ne_out hH n)).elim
    · exact ⟨u, outs_makes k, t, outs_makes n, e.elim (fun e => by rw [(Tri.cm_inj hH).1 e])
        fun e => (cm_ne_out hH n e).elim⟩
    · exact ⟨u, outs_makes k, t, outs_makes n, e.elim (fun e => (cm_ne_out hH k e.symm).elim) id⟩
theorem no_preemption_form (hP : P.Ok) (hH : InjR 6 H) (ch : WChain) (ℓ Y) : NoPreemption P H ch ℓ Y := by
  intro W A x hx m
  have s : SamePsi H x.2 Y → (∃ N ∈ Y.ins, N ∈ x.2.ins) ∨ (Y.eff.id ≠ 0 ∧ x.2.eff.id = Y.eff.id) := fun s => by
    rcases (sharing_desc_rho hP hH _ _ _ _ (W.1.ring hx) A.2 (.inl s)).2 with ⟨N, m, N', m', e⟩ | ⟨a, e⟩
    · exact .inl ⟨N', m', (Full.cm_inj hH).1 e ▸ m⟩
    · exact .inr ⟨e ▸ a, e⟩
  rcases m with m | m
  · rcases meets_cases hH ((W.1.ring hx).pairs hP) (A.2.pairs hP) m with ⟨N, n, f, m⟩ | m
    · exact .inl ⟨N, n, W.shown_nf hP hH (A.made hP hH W.1 n) hx m⟩
    · exact s m
  · exact s m
theorem public_events_form (hP : P.Ok) (hH : InjR 6 H) (ch : WChain) (ℓ Y) : PublicNoMeet P H ch ℓ Y := by
  intro W A c u y hy m
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  rcases no_preemption_form hP hH ch ℓ Y W A x hx (.inl m) with ⟨N, a, b⟩ | ⟨a, b⟩
  · exact (W.1.base hP hH).not_spent (c N a) (mem_spent.2 ⟨x, hx, b⟩)
  · exact u.elim a fun u => u _ hy b

end
section
variable {P : Params} {H : Hash Nat} {S : Scheme Nat} {ch : WChain}

/-! prefixes (any hash) -/
theorem sub_flat {α β} (f : α → List β) {a b : List α} (s : a.Sublist b) :
    (a.flatMap f).Sublist (b.flatMap f) := by
  induction s with
  | slnil => exact .slnil
  | cons _ _ ih => exact ih.trans (List.sublist_append_right ..)
  | cons_cons _ _ ih => exact (List.Sublist.refl _).append ih
theorem Wd.of_sub {a b : WChain} (W : Wd P H b) (len : a.length ≤ b.length)
    (lv : ∀ x ∈ a.pub, ∃ y ∈ b.pub, (leaves x).length ≤ (leaves y).length)
    (s : (forms a).Sublist (forms b)) (t : ∀ ℓ < a.length, a.pub.take ℓ = b.pub.take ℓ) : Wd P H a := by
  have s' : (forms a.pub).Sublist (forms b.pub) := by rw [forms_pub, forms_pub]; exact s.map _
  refine ⟨⟨⟨by have := W.1.1.1; simp at this ⊢; omega, fun x hx => ?_, fun x hx => W.1.1.2.2.1 x (s'.subset hx),
    W.1.1.2.2.2.sublist (sub_flat _ s')⟩, fun x hx => ?_⟩, W.2.sublist s'⟩
  · obtain ⟨y, hy, l⟩ := lv x hx; exact l.trans (W.1.1.2.1 y hy)
  · rw [t _ ((W.1.1.2.2.1 _ (mem_pub (s.subset hx))).2.1.1.trans_lt (forms_lt hx))]
    exact W.1.2 x (s.subset hx)
theorem Wd.init {rest : WChain} (W : Wd P H (ch ++ rest)) : Wd P H ch := by
  refine W.of_sub (by simp) (fun x hx => ⟨x, ?_, le_rfl⟩) ?_ fun ℓ hl => ?_
  · simp only [WChain.pub, List.map_append, List.mem_append] at hx ⊢; exact .inl hx
  · simp [forms, List.zipIdx_append]
  · simp only [WChain.pub, List.map_append]
    rw [List.take_append_of_le_length (by simp; omega)]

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
theorem alpha_ne (hH : InjR 6 H) {α} (l : List α) (s : α → Bool) (θ c : α → Nat) :
    ∀ x ∈ l.map fun a => alpha H (s a) (θ a) (c a), x ≠ 0 := by
  intro x hx; obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx; exact hH.ne

structure Alike (H : Hash Nat) (R : Run Nat) (c : DCell Nat) (w : Cell Nat) (last : Bool) : Prop where
  γ : w.γ = H .rng [c.ζ, R.lo, R.hi]
  ak : w.aks = c.β.map fun b => H .ak [R.avk, b]
  acts : c.acts.map (fun a => (a.spend, a.N.tri H)) = w.acts.map fun a => (a.isSpend, a.tri H w.ρ)
  some : c.fee.isSome ↔ last
  fee : ∀ f ∈ c.fee, w.κs = f.κ H ∧ w.w = f.w ∧ w.cap = f.cap
  eb : c.eb = w.eb
theorem alike (hH : InjR 6 H) {R : Run Nat} {c} {w : Cell Nat} {vb last}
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
theorem ins_eq (hH : InjR 6 H) (ρ) : ∀ {a : List (DAct Nat)} {b : List (Act Nat)},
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

theorem On.eff (hH : InjR 6 H) {R Y} (h : On P H R Y) : R.eff = Y.eff := (Eff.tx_inj hH).1 h.2
theorem On.range {R : Run Nat} (h : R.D1 P H) {x} (hx : x ∈ R.cells.zipIdx R.lo) : R.lo ≤ x.2 ∧ x.2 < R.hi := by
  have := List.mem_zipIdx hx; have := h.2.2.1; omega
theorem On.alike (hH : InjR 6 H) {an R Y} (r : Ring P H an Y) (h : On P H R Y) {x}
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

theorem approval_single_run (hP : P.Ok) (hH : InjR 6 H) (an Y R) : ApprovalTruth P H an Y R := by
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

def WForm.racts (Y : WForm) : List (Act Nat × Nat) :=
  (List.range Y.eff.c).flatMap fun j => (Y.v j).acts.map (·, (Y.v j).ρ)
end
section
variable {P : Params} {H : Hash Nat} {S : Scheme Nat}

theorem spend_own_keys_ok (hP : P.Ok) (hH : InjR 6 H) (ch R K k N) : SpendOwnKeys P H ch R K k N := by
  intro W x hx on h pk
  have r := W.1.ring hx
  have e : (K.full H k N).tri H = N.tri H := by simp only [Full.tri, Full.note, ← pk]; rfl
  have : N.tri H ∈ x.2.makes H := by
    rcases h with ⟨a, ha, s, rfl⟩ | ⟨c, hc, f, hf, rfl⟩
    · obtain ⟨c, hc, ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨j, hj⟩ := mem_zip R.lo hc
      obtain ⟨lt, al⟩ := on.alike hH r hj
      refine outs_makes (mem_Youts.2 ⟨j, lt, ?_⟩)
      rw [Cell.outs, ← (ins_eq hH _ al.acts).2.1]
      exact List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, by simpa using s⟩, rfl⟩
    · rw [WForm.makes, (((approval_single_run hP hH _ _ R r on).2.1 c hc).1 f hf).1]
      exact List.mem_append_right _ (List.mem_singleton.2 rfl)
  rw [Accept, W.credited_iff hP hH, e]
  exact ⟨fun h => h.2.2, fun h => ⟨pk, mem_made.2 ⟨x, hx, this⟩, h⟩⟩

end
section
variable {P : Params} {H : Hash Nat} {S : Scheme Nat} {K : Keys Nat} {q : Req Nat} {z : Nat}
  {dec : Nat → Nat} {memo : List Nat}

theorem order_perm : (order H K q z dec).Perm (q.ins.map Sum.inl ++ q.outs.map Sum.inr).zipIdx :=
  List.perm_insertionSort _ _
theorem order_fst : ((order H K q z dec).map (·.1)).Perm (q.ins.map Sum.inl ++ q.outs.map Sum.inr) := by
  simpa using (order_perm (H := H) (K := K) (q := q) (z := z) (dec := dec)).map Prod.fst
theorem order_len : (order H K q z dec).length = q.n := by simpa [Req.n] using order_perm.length_eq
theorem items_len : (items H K q z dec).length = q.n := by simp [items, order_len]
theorem order_inl {y i} (h : (Sum.inl y, i) ∈ order H K q z dec) : y ∈ q.ins := by
  simpa using order_fst.mem_iff.1 (List.mem_map_of_mem h)
theorem order_inr {y i} (h : (Sum.inr y, i) ∈ order H K q z dec) : y ∈ q.outs := by
  simpa using order_fst.mem_iff.1 (List.mem_map_of_mem h)
theorem full_note (ok : q.Ok P H K) {y} (h : y ∈ q.ins) : (K.full H y.1 y.2).note H = y.2 := by
  have := ok.2.2.2.2.2.2.2.2.1 y h
  simp only [Full.note, ← this]; rfl
theorem item_ok (ok : q.Ok P H K) {it} (h : it ∈ items H K q z dec) :
    it.act.ak = H .ak [K.avk, it.β] ∧ it.d.spend = it.act.isSpend ∧ it.d.θ = it.act.θ ∧
    it.d.N.tri H = it.act.tri H (rho H K q z dec) ∧ it.d.N.v = it.act.v ∧ it.act.v ≤ P.M := by
  obtain ⟨⟨x, i⟩, hx, rfl⟩ := List.mem_map.1 h
  rcases x with ⟨k, N⟩ | ⟨pk, v⟩
  · have m := order_inl hx
    exact ⟨rfl, rfl, rfl, by simp only [Act.tri, Full.tri, full_note ok m], rfl, ok.2.2.2.1 _ m⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, ok.2.2.2.2.1 _ (order_inr hx)⟩
theorem items_net (ok : q.Ok P H K) :
    ((items H K q z dec).map fun i => i.act.net).sum = q.vb + q.w := by
  have : (items H K q z dec).map (fun i => i.act.net) = ((order H K q z dec).map (·.1)).map
      (Sum.elim (fun x => (x.2.v : Int)) fun x => -(x.2 : Int)) := by
    simp only [items, List.map_map]; apply List.map_congr_left
    rintro ⟨x | x, i⟩ _ <;> rfl
  rw [this, (order_fst.map _).sum_eq, ← ok.2.2.2.2.2.2.2.2.2.1]
  have a : ∀ l : List (Nat × Note Nat), (l.map fun x => (x.2.v : Int)).sum = (l.map (·.2.v)).sum := by
    intro l; induction l <;> simp_all
  have b : ∀ l : List (Nat × Nat), (l.map fun x => -(x.2 : Int)).sum = -((l.map (·.2)).sum : Nat) := by
    intro l; induction l <;> simp_all; ring
  simp only [List.map_append, List.map_map, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    List.sum_append, a, b]
  ring
theorem chunk_sub {α} {l : List α} {j a} (h : a ∈ chunk P l j) : a ∈ l :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)
theorem chunk_len {α} {l : List α} {j} : (chunk P l j).length ≤ P.C := by simp [chunk]
theorem chunk_map {α β} (f : α → β) (l : List α) (j) : chunk P (l.map f) j = (chunk P l j).map f := by
  simp [chunk]
theorem mem_chunk (hP : P.Ok) {α} {l : List α} {i} (h : i < l.length) : l[i] ∈ chunk P l (i / P.C) := by
  have a := Nat.div_add_mod i P.C; have b := Nat.mod_lt i hP.C
  rw [Nat.mul_comm] at a
  apply List.mem_of_getElem? (i := i % P.C)
  simp [chunk, List.getElem?_take, b, a, h]
theorem Req.c_pos (hP : P.Ok) (ok : q.Ok P H K) : 0 < q.c P := by
  apply Nat.div_pos _ hP.C; have := ok.1; omega
theorem Req.le_cC (hP : P.Ok) : q.n ≤ q.c P * P.C := by
  have := Nat.div_add_mod (q.n + P.C - 1) P.C
  have := Nat.mod_lt (q.n + P.C - 1) hP.C
  rw [Nat.mul_comm, Req.c]; omega
theorem first_left {α β γ} : ∀ l : List ((α ⊕ β) × γ), (∃ y i, (Sum.inl y, i) ∈ l) →
    ∃ y i, l.findSome? (·.1.getLeft?) = some y ∧ l[l.findIdx (·.1.isLeft)]? = some (.inl y, i)
  | [], h => by simp at h
  | (.inl y, i) :: l, _ => ⟨y, i, rfl, by simp [List.findIdx_cons]⟩
  | (.inr y, i) :: l, h => by
    simpa [List.findIdx_cons, List.findSome?_cons] using first_left l (by simpa using h)
theorem clear_ok (hP : P.Ok) (ok : q.Ok P H K) : clearAt P H K q z dec < q.c P ∧
    ((∃ N ∈ (pcell P H K q z dec (clearAt P H K q z dec)).ins, ground H K q z dec = N.cm H) ∨
      (q.id ≠ 0 ∧ ground H K q z dec = H .pub [q.id])) := by
  by_cases hid : q.id ≠ 0
  · simp [clearAt, ground, hid, Req.c_pos hP ok]
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (ok.2.2.2.2.2.2.2.2.2.2.resolve_right hid)
  obtain ⟨y, i, a, b⟩ := first_left (order H K q z dec) (by
    have : Sum.inl y ∈ (order H K q z dec).map (·.1) := order_fst.mem_iff.2 (by simp [hy])
    obtain ⟨x, hx, e⟩ := List.mem_map.1 this; exact ⟨y, x.2, e ▸ hx⟩)
  obtain ⟨lt, b⟩ := List.getElem?_eq_some_iff.1 b
  have m := mem_chunk hP lt; rw [b] at m
  simp only [clearAt, ground, if_neg hid, a]
  refine ⟨(Nat.div_lt_iff_lt_mul hP.C).2 (by rw [order_len] at lt; have := q.le_cC hP; omega), .inl
    ⟨K.full H y.1 y.2, Cell.mem_ins.2 ⟨coin H K q z 1 i, ?_⟩, ?_⟩⟩
  · simp only [pcell, items, chunk_map, List.map_map]; exact List.mem_map.2 ⟨_, m, rfl⟩
  · simp only [Full.cm, Full.tri, full_note ok (order_inl (chunk_sub m))]

theorem pred_mod {j c : Nat} (h : j < c) : (j + c - 1) % c = if j = 0 then c - 1 else j - 1 := by
  split
  · subst j; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show j + c - 1 = j - 1 + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
theorem pcell_aks (ok : q.Ok P H K) (j) :
    (pcell P H K q z dec j).aks = (dcell P H K q z dec j).β.map fun b => H .ak [K.avk, b] := by
  simp only [pcell, dcell, Cell.aks, List.map_append, List.map_map]; congr 1
  exact List.map_congr_left fun it h => (item_ok ok (chunk_sub h)).1
theorem dcell_β (j) : (dcell P H K q z dec j).β.length = P.C := by
  have := chunk_len (P := P) (l := items H K q z dec) (j := j)
  simp [dcell, vacantβ]; omega
theorem popen_eq (hP : P.Ok) (ok : q.Ok P H K) {j} (hj : j < q.c P) : popen P H K q z dec j =
    (pcell P H K q z dec j).opening P H (if j = 0 then q.vb else 0) (j + 1 = q.c P) := by
  simp only [popen, Run.opening, Cell.opening, Opening.mk.injEq, Cell.rk, pcell_aks ok]
  refine ⟨rfl, ?_, rfl, ?_, ?_, rfl⟩
  · simp only [DCell.bArgs, Cell.bArgs]; congr 2
    · simp only [pcell, dcell, List.map_map]; apply List.map_congr_left; intro it h
      obtain ⟨_, a, b, c, _⟩ := item_ok ok (chunk_sub h); simp only [Function.comp, a, b, c]
    · by_cases l : j + 1 = q.c P <;> simp [pcell, dcell, l, FeeNote.κ]
  · have t := items_net (z := z) (dec := dec) ok
    have s : ∀ j, (((items H K q z dec).take ((j + 1) * P.C)).map fun i => i.act.net).sum =
        (((items H K q z dec).take (j * P.C)).map fun i => i.act.net).sum +
        ((chunk P (items H K q z dec) j).map fun i => i.act.net).sum := by
      intro j; rw [Nat.succ_mul, List.take_add]; simp [chunk]
    simp only [pcell, popen, Run.opening, dcell, Cell.net, pred_mod hj, List.map_map, Function.comp_def]
    rcases j with _ | j
    · rw [if_pos rfl, show q.c P - 1 + 1 = q.c P by omega,
        List.take_of_length_le (i := q.c P * P.C) (by rw [items_len]; exact q.le_cC hP), t, s]
      by_cases l : 0 + 1 = q.c P <;> simp only [l, Nat.zero_mul, List.take_zero, List.map_nil,
        List.sum_nil, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> omega
    · rw [s (j + 1)]
      have : ¬ j + 1 = q.c P := by omega
      by_cases l : j + 1 + 1 = q.c P <;> simp only [l, this, Nat.add_sub_cancel, Nat.succ_ne_zero,
        decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> omega
  · simp only [pcell, popen, Run.opening, dcell, Cell.owed, pred_mod hj]
    generalize clearAt P H K q z dec = k
    congr 1; rw [Bool.eq_iff_iff]
    rcases j with _ | j
    · simp; omega
    · by_cases h : j < k <;> simp [h] <;> omega

local notation "pl" => plan P H K q z dec memo
theorem plan_c : (pl).run.eff.c = q.c P := by simp [plan, Eff.c]
theorem plan_a {j} (hj : j < q.c P) : (pl).run.eff.a j = (popen P H K q z dec j).desc H := by
  simp [plan, Eff.a, List.getD, hj]
theorem plan_cell {j} (hj : j < q.c P) : (pl).cells.getD j default = pcell P H K q z dec j := by
  simp [plan, List.getD, hj]
theorem flat_items (hP : P.Ok) {β} (f : Item Nat → β) : ((List.range (q.c P)).flatMap fun j =>
    (chunk P (items H K q z dec) j).map f) = (items H K q z dec).map f := by
  rw [← List.map_flatMap, chunks_eq (by rw [items_len]; exact q.le_cC hP)]

variable {sig : Nat} {ch : Chain} {fee : Nat}
local notation "Y" => build P H (plan P H K q z dec memo) sig ch fee
theorem build_c : (Y).eff.c = q.c P := plan_c
theorem build_v {j} (hj : j < q.c P) : (Y).v j = ⟨pcell P H K q z dec j, rt P H ch, hist P H ch,
    (pcell P H K q z dec j).ins.map (evid P H ch)⟩ := by
  simp [build, WForm.v, plan, List.getD, hj]
theorem build_pairs (hP : P.Ok) : (Y).pairs =
    (items H K q z dec).map fun i => i.act.pair H (rho H K q z dec) (ep P ch.length) := by
  simp only [build, plan, List.flatMap_map, pcell, List.map_map]; exact flat_items hP _
theorem build_acts (hP : P.Ok) : (Y).acts = (items H K q z dec).map (·.act) := by
  rw [WForm.acts, build_c, ← flat_items hP]
  exact List.flatMap_congr fun j hj => by rw [build_v (List.mem_range.1 hj)]; rfl
theorem build_N1 (hP : P.Ok) (ok : q.Ok P H K) : N1 P (Y).toForm :=
  ⟨ok.1, ok.2.1, by rw [build_pairs hP]; simp [items_len, build, plan], build_c, ok.2.2.1⟩
theorem build_S (hS : S.Correct) {r} (hr : K.avk = S.pub r) (hs : sig = S.sign r ((pl).run.msg H)) :
    (Y).WitS P H S := by
  intro j hj; rw [build_c] at hj
  have : (Y).s j = ⟨K.avk, (pcell P H K q z dec j).γ,
      (popen P H K q z dec j).rest H, (dcell P H K q z dec j).β, 0, q.c P, sig⟩ := by
    simp [build, WForm.s, plan, List.getD, hj]
  rw [this]
  exact ⟨⟨dcell_β _, plan_a hj⟩, ⟨Nat.zero_le _, hj⟩, by rw [hs, hr]; exact hS _ _⟩
theorem build_V (hP : P.Ok) (ok : q.Ok P H K) (he : ep P ch.length ≤ q.eb) (hf : fee ≤ q.cap) {j}
    (hj : j < q.c P) : let x := (Y).inst P (anchor P H ch) j; let w := (Y).v j
    V1 H x w ∧ V2 H x w ∧ V3 P H x w ∧ V4 H x w ∧ V5 P H x w ∧ V6 H x w := by
  have cl := clear_ok (z := z) (dec := dec) hP ok
  rw [build_v hj]
  simp only [Form.inst, build_c]
  refine ⟨rfl, ⟨Bool.toNat_le _, ?_, (plan_a (Nat.mod_lt _ (by omega))).symm⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_, fun _ => rfl, ?_⟩, ⟨?_, he, ?_⟩, ?_⟩
  · simp only [pcell, popen, Run.opening, dcell]; omega
  · rw [pcell_aks ok, List.length_map, dcell_β]
  · refine Eq.trans ?_ (plan_a hj).symm
    rw [popen_eq hP ok hj]; congr 2
    · split <;> rfl
    · by_cases l : j + 1 = q.c P <;> simp [l]
  · simp [pcell]
  · simp only [pcell, popen, Run.opening, dcell, pred_mod hj]; have := cl.1; simp; rintro rfl; simp; omega
  · intro h
    have e : j = clearAt P H K q z dec := by simpa [pcell] using h
    have g : (pcell P H K q z dec j).g = ground H K q z dec := by simp [pcell, e]
    refine ⟨by simp [pcell, e, rho], ?_⟩
    rw [g]; exact e ▸ cl.2
  · intro a ha; obtain ⟨it, h, rfl⟩ := List.mem_map.1 ha; exact (item_ok ok (chunk_sub h)).2.2.2.2.2
  · intro l hl
    simp only [Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at hl
    obtain ⟨e, rfl⟩ := hl
    have := ok.2.2.2.2.2.1; have := ok.2.2.2.2.2.2.1
    refine ⟨by simpa [pcell, e, build], by simpa [pcell, e], by simpa [pcell, e], ?_⟩
    simp only [build, plan_c, show q.c P - 1 = j by omega, plan_cell hj]
  · simp only [V6, build_pairs hP, chunk_map, pcell, List.map_map]; rfl
theorem build_ins (hP : P.Ok) : (Y).ins.Perm (q.ins.map fun x => K.full H x.1 x.2) := by
  have : (Y).ins = Cell.ins { (default : Cell Nat) with acts := (Y).acts } := by
    simp only [WForm.ins, WForm.acts, Cell.ins, List.filterMap_flatMap]
  rw [this, build_acts hP]
  have : Cell.ins { (default : Cell Nat) with acts := (items H K q z dec).map (·.act) } =
      ((order H K q z dec).map (·.1)).filterMap
        (Sum.elim (fun x => some (K.full H x.1 x.2)) fun _ => none) := by
    simp only [Cell.ins, items, List.filterMap_map]; apply List.filterMap_congr
    rintro ⟨x | x, i⟩ _ <;> rfl
  rw [this]
  refine (order_fst.filterMap _).trans (.of_eq ?_)
  simp [List.filterMap_map, Function.comp_def]
theorem build_pads (hP : P.Ok) (hH : InjR 6 H) : (((Y).outs H).map (·.ψ)).Nodup := by
  have : (Y).outs H = ((items H K q z dec).filter (!·.act.isSpend)).map
      (·.act.tri H (rho H K q z dec)) := by
    rw [← chunks_eq (P := P) (l := items H K q z dec) (by rw [items_len]; exact q.le_cC hP),
      WForm.outs, build_c, List.filter_flatMap, List.map_flatMap]
    exact List.flatMap_congr fun j hj => by
      rw [build_v (List.mem_range.1 hj)]; simp [Cell.outs, pcell, List.filter_map, Function.comp_def]
  have nd : ((order H K q z dec).map (·.2)).Nodup :=
    (order_perm.map Prod.snd).nodup_iff.2 (by simp [List.nodup_range'])
  rw [this, items, List.filter_map, List.map_map, List.map_map, List.Nodup, List.pairwise_map,
    List.pairwise_filter]
  refine (List.pairwise_map.1 nd).imp ?_
  rintro ⟨x | x, i⟩ ⟨y | y, k⟩ h <;>
    simp [Act.isSpend, Act.tri, hH.eq, coin, coinArgs] at h ⊢
  exact h

end
section
variable {P : Params} {H : Hash Nat} {S : Scheme Nat} {K : Keys Nat} {q : Req Nat} {z : Nat}
  {dec : Nat → Nat} {memo : List Nat}

theorem shown_concat (ch : Chain) (b) : shown P (ch ++ [b]) =
    shown P ch ++ b.flatMap fun Y => Y.pairs.map fun p => ⟨ch.length / P.E, Y.e, p⟩ := by
  simp [shown, forms_concat, List.flatMap_map]
theorem Rules.init {ch : Chain} {b} (h : Rules P (ch ++ [b])) : Rules P ch := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by simp at h1; omega, fun c hc => h2 c (by simp [hc]),
    fun x hx => h3 x (by rw [forms_concat]; exact List.mem_append_left _ hx), ?_⟩
  rw [N4, shown_concat] at h4; exact (List.pairwise_append.1 h4).1
theorem Rules.take {ch : Chain} (h : Rules P ch) (ℓ) : Rules P (ch.take ℓ) := by
  induction ch using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton ch b ih =>
    by_cases l : ℓ ≤ ch.length
    · rw [List.take_append_of_le_length l]; exact ih h.init
    · rw [List.take_of_length_le (by simp; omega)]; exact h
theorem F_len' (hP : P.Ok) {ch : Chain} (h : ∀ b ∈ ch, (leaves b).length ≤ P.ν) (f) :
    (F P ch f).length ≤ (min ch.length (f * P.E + P.E) - f * P.E) * P.ν := by
  induction ch using List.reverseRecOn with
  | nil => simp [F, shown, forms]
  | append_singleton ch b ih =>
    have ih := ih fun c hc => h c (by simp [hc])
    simp only [F, shown_concat, List.filter_append, List.length_map, List.length_append] at ih ⊢
    by_cases e : ch.length / P.E = f
    · have a := Nat.div_add_mod ch.length P.E
      have c := Nat.mod_lt ch.length (show 0 < P.E by have := hP.L; omega)
      rw [e, Nat.mul_comm] at a
      have l : ∀ b : List Form, (b.flatMap fun Y => Y.pairs.map
          fun p => (⟨ch.length / P.E, Y.e, p⟩ : Shown)).length ≤ (leaves b).length := by
        intro b; induction b <;> simp_all [leaves]; omega
      have := (List.length_filter_le (fun x : Shown => x.y = f) _).trans ((l b).trans (h b (by simp)))
      rw [show min (ch.length + [b].length) (f * P.E + P.E) - f * P.E =
        (min ch.length (f * P.E + P.E) - f * P.E) + 1 by simp; omega, Nat.succ_mul]
      omega
    · rw [(List.filter_eq_nil_iff (l := b.flatMap _)).2 (by
        intro a ha; simp only [List.mem_flatMap, List.mem_map] at ha
        obtain ⟨_, _, _, _, rfl⟩ := ha; simpa using e)]
      exact ih.trans (Nat.mul_le_mul_right _ (by omega))
theorem F_len (hP : P.Ok) {ch : Chain} (h : Rules P ch) (f) : (F P ch f).length ≤ P.E * P.ν :=
  (F_len' hP h.2.1 f).trans (Nat.mul_le_mul_right _ (by omega))

theorem readOf_ok (hP : P.Ok) {c : Chain} (hc : Rules P c) {x f r} (hf : f < ep P c.length)
    (h : readOf P H c x f = some r) : r.Ok P H x f (hist P H c) ∧ x ∉ 0 :: F P c f := by
  simp only [readOf, Option.ite_none_left_eq_some, Option.map_eq_some_iff] at h
  obtain ⟨n, g, hg, rfl⟩ := h
  have p := List.find?_some hg; have m := List.mem_of_find?_eq_some hg
  simp only [decide_eq_true_eq] at p
  have e : (files P H c (ep P c.length)).getD f [] = file H (F P c f) := by simp [files, List.getD, hf]
  obtain ⟨a, b⟩ := paths_complete (P := P) (H .hn) (ls := files P H c (ep P c.length)) (i := f)
    (x := H .gap [g.1, g.2])
    (by have := hc.1; have := ep_le (P := P) (le_refl c.length); have := Nat.div_le_self c.length P.E
        simp [files]; omega) (by simpa [files])
    (by rw [e]; have := gaps_len (F P c f); have := F_len hP hc f; have := hP.cap; simp [file]; omega)
    (by rw [e]; exact List.mem_map.2 ⟨g, m, rfl⟩)
  exact ⟨⟨b, p.1, p.2, a⟩, by simp [n]; omega⟩
theorem readOf_some {c : Chain} {x f} (h : x ∉ 0 :: F P c f) : ∃ r, readOf P H c x f = some r := by
  simp only [List.mem_cons, not_or] at h
  obtain ⟨g, m, p⟩ := gap_exists h.1 h.2
  rw [← Option.isSome_iff_exists]
  simp only [readOf, if_neg h.2, Option.isSome_map, List.find?_isSome]
  exact ⟨g, m, by simpa using p⟩
abbrev Found (P : Params) (H : Hash Nat) (c : Chain) (N : Full Nat) : Prop := born c (N.cm H) < c.length ∧
  ∀ f ∈ List.range' (born c (N.cm H) / P.E) (ep P c.length - born c (N.cm H) / P.E), N.nf H f ∉ 0 :: F P c f
theorem evid_path (hP : P.Ok) {c : Chain} (hc : Rules P c) {N : Full Nat} (h : born c (N.cm H) < c.length) :
    Climbs P (H .nd) (N.cm H) (evid P H c N).π (rt P H c) ∧
      (evid P H c N).birth P = born c (N.cm H) / P.E := by
  have e : (c.map leaves).getD (born c (N.cm H)) [] = leaves c[born c (N.cm H)] := by simp [List.getD, h]
  obtain ⟨a, b⟩ := paths_complete (P := P) (H .nd) (ls := c.map leaves) (i := born c (N.cm H)) (x := N.cm H)
    (by simpa using hc.1.le) (by simpa)
    (by rw [e]; have := hc.2.1 _ (List.getElem_mem h); have := hP.cap
        have := Nat.le_mul_of_pos_left P.ν (show 0 < P.E by have := hP.L; omega); omega)
    (by rw [e]; exact of_decide_eq_true (List.findIdx_getElem (w := h)))
  simp only [evid, Evid.birth, if_pos h]; exact ⟨a, by rw [b]⟩
theorem evid_iff (hP : P.Ok) {c : Chain} (hc : Rules P c) {N : Full Nat} :
    (Climbs P (H .nd) (N.cm H) (evid P H c N).π (rt P H c) ∧ ∀ f < ep P c.length,
      (evid P H c N).birth P ≤ f → ∃ r ∈ (evid P H c N).reads, r.Ok P H (N.nf H f) f (hist P H c)) ↔
    Found P H c N := by
  by_cases h : born c (N.cm H) < c.length
  · obtain ⟨a, b⟩ := evid_path hP hc h
    rw [b]; simp only [evid, if_pos h, List.mem_filterMap, Found, List.mem_range'_1] at a ⊢
    constructor
    · refine fun g => ⟨h, fun f hf => ?_⟩
      obtain ⟨r, ⟨f', hf', e⟩, ok⟩ := g.2 f (by omega) hf.1
      have := readOf_ok hP hc (by omega) e
      rw [← ok.1, this.1.1]; exact this.2
    · refine fun g => ⟨a, fun f h1 h2 => ?_⟩
      obtain ⟨r, e⟩ := readOf_some (H := H) (g.2 f (by omega))
      exact ⟨r, ⟨f, by omega, e⟩, (readOf_ok hP hc h1 e).1⟩
  · have := hP.d; simp [evid, h, Climbs, Found]; omega
theorem evid_len {c : Chain} {N : Full Nat} (h : Found P H c N) :
    (evid P H c N).reads.length = ep P c.length - born c (N.cm H) / P.E := by
  simp only [evid, if_pos h.1]
  rw [List.length_filterMap_eq_countP, List.countP_eq_length.2, List.length_range']
  intro f hf; obtain ⟨r, e⟩ := readOf_some (H := H) (h.2 f hf); simp [e]

theorem build_iff (hP : P.Ok) {c : Chain} (hc : Rules P c) (ok : q.Ok P H K) {sig fee} :
    (build P H (plan P H K q z dec memo) sig c fee).WitV P H (anchor P H c) ↔
    ep P c.length ≤ q.eb ∧ fee ≤ q.cap ∧ ∀ x ∈ (plan P H K q z dec memo).cells,
      (∀ N ∈ x.ins, Found P H c N) ∧
      (x.ins.map fun N => ep P c.length - born c (N.cm H) / P.E).sum ≤ P.K := by
  have hc0 := Req.c_pos hP ok
  have key : ∀ (x : Cell Nat) (i : Inst), i.e = ep P c.length →
      let w : Wit := ⟨x, rt P H c, hist P H c, x.ins.map (evid P H c)⟩
      (V7 P H w ∧ V8 P H i w ↔ (∀ N ∈ x.ins, Found P H c N) ∧
        (x.ins.map fun N => ep P c.length - born c (N.cm H) / P.E).sum ≤ P.K) := by
    intro x i e w
    have s : w.spends = x.ins.map fun N => (N, evid P H c N) := by
      simp only [w, Wit.spends]; induction x.ins <;> simp_all
    have t : (∀ N ∈ x.ins, Found P H c N) → w.ev.map (·.reads.length) =
        x.ins.map fun N => ep P c.length - born c (N.cm H) / P.E := fun h => by
      simp only [w, List.map_map]; exact List.map_congr_left fun N m => evid_len (h N m)
    simp only [V7, V8, s, List.forall_mem_map, e]
    constructor
    · rintro ⟨⟨_, a⟩, b, d⟩
      have := fun N m => (evid_iff hP hc).1 ⟨a N m, b N m⟩
      exact ⟨this, t this ▸ d⟩
    · rintro ⟨a, d⟩
      have := fun N m => (evid_iff hP hc).2 (a N m)
      exact ⟨⟨by simp [w], fun N m => (this N m).1⟩, fun N m => (this N m).2, (t a).symm ▸ d⟩
  simp only [WForm.WitV, build_c]
  constructor
  · intro h
    have a := (h 0 hc0).2.2.2.2.1.2.1
    have b := ((h (q.c P - 1) (by omega)).2.2.2.2.1.2.2 (fee, _)
      (by simp only [Form.inst, build_c]; rw [if_pos (by omega)]; rfl)).1
    rw [build_v hc0] at a; rw [build_v (by omega)] at b
    refine ⟨a, by simpa [pcell, show q.c P - 1 + 1 = q.c P by omega] using b, fun x hx => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have hj := List.mem_range.1 hj
    have := (h j hj).2.2.2.2.2.2; rw [build_v hj] at this
    exact (key _ _ rfl).1 this
  · rintro ⟨a, b, h⟩ j hj
    obtain ⟨v1, v2, v3, v4, v5, v6⟩ := build_V (z := z) (dec := dec) (memo := memo) (sig := sig) hP ok a b hj
    refine ⟨v1, v2, v3, v4, v5, v6, ?_⟩
    rw [build_v hj]
    exact (key _ _ rfl).2 (h _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))

end
section
variable {P : Params} {H : Hash Nat} {S : Scheme Nat} {ch : WChain}

theorem PairsOk.perm {Y : WForm} (h : PairsOk H Y) : Y.pairs.Perm
    ((Y.ins.map fun N => (N.nf H Y.e, N.nf H (Y.e + 1))) ++ (Y.outs H).map fun t => (t.cm H, t.ψ)) := by
  rw [h, WForm.ins, WForm.outs, List.map_flatMap, List.map_flatMap]
  refine .trans (List.Perm.flatMap_left _ fun j _ => ?_) (List.flatMap_append_perm ..).symm
  unfold Cell.ins Cell.outs
  induction (Y.v j).acts with
  | nil => simp
  | cons a l ih =>
    cases a with
    | spend => exact ih.cons _
    | out => exact (ih.cons _).trans List.perm_middle.symm
theorem Ring.n3 (hP : P.Ok) (hH : InjR 6 H) {an Y} (r : Ring P H an Y) (a : (Y.ins.map (·.mk' H)).Nodup)
    (b : ((Y.outs H).map (·.ψ)).Nodup) : N3 Y.toForm := by
  have po : PairsOk H Y := r.pairs hP
  refine List.nodup_append.2 ⟨?_, by simp, fun w m u hu e => ?_⟩
  · rw [Form.shows, (po.perm.flatMap_right _).nodup_iff, List.flatMap_append, List.flatMap_map,
      List.flatMap_map, List.nodup_append]
    refine ⟨List.pairwise_flatMap.2 ⟨fun N _ => by simp [Full.nf_inj hH], (List.pairwise_map.1 a).imp
        fun n => by simp [Full.nf_inj hH, n]⟩, List.pairwise_flatMap.2 ⟨fun t m => by simp [cm_ne_out hH m],
        (List.pairwise_map.1 b).imp_of_mem fun {t u} m m' n => ?_⟩, fun x hx y hy => ?_⟩
    · have : t ≠ u := fun e => n (e ▸ rfl)
      simp [Tri.cm_inj hH, this, n, cm_ne_out hH m', (cm_ne_out hH m).symm]
    · obtain ⟨N, _, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨t, m, hy⟩ := List.mem_flatMap.1 hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact nf_ne_cm hH | exact nf_ne_out hH m
  · rw [List.mem_singleton.1 hu, (r.last hP).2.2.2] at e
    rcases po.shows.1 m with ⟨N, _, rfl | rfl⟩ | ⟨t, n, rfl | rfl⟩
    · exact nf_ne_cm hH e
    · exact nf_ne_cm hH e
    · obtain ⟨x, e1⟩ := outs_pad n
      obtain ⟨y, e2⟩ := r.change_psi hP
      rw [(Tri.cm_inj hH).1 e, e2, hH.eq] at e1; simp at e1
    · exact cm_ne_out hH n e.symm
theorem forms_snoc {α} (c : List (List α)) (b Y) :
    forms (c ++ [b ++ [Y]]) = forms (c ++ [b]) ++ [(c.length, Y)] := by simp [forms_concat]
theorem filed_mem (a : Shown) : a.filed.2 ∈ [a.tg.1, a.tg.2] := by unfold Shown.filed; split <;> simp
theorem n4_snoc {c : Chain} {b Y} (n : N4 P (c ++ [b])) (n3 : N3 Y)
    (m : ∀ x ∈ forms (c ++ [b]), ¬ Meets x.2 Y) : N4 P (c ++ [b ++ [Y]]) := by
  have k : ∀ a b : Shown, a.filed.2 ∉ [b.tg.1, b.tg.2] →
      a.filed ≠ (b.e, b.tg.1) ∧ a.filed ≠ (b.e + 1, b.tg.2) :=
    fun a b h => ⟨fun e => h (by simp [e]), fun e => h (by simp [e])⟩
  rw [N4, shown, forms_snoc, List.flatMap_append, List.pairwise_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine ⟨n, List.pairwise_map.2 ((List.pairwise_flatMap.1 (List.nodup_append.1 n3).1).2.imp
    fun h => k _ _ fun e => h _ (filed_mem ⟨_, _, _⟩) _ e rfl), fun a ha b' hb => k _ _ fun e => ?_⟩
  obtain ⟨x, hx, p, hp, rfl⟩ := mem_shown.1 ha
  obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hb
  exact m x hx ⟨_, List.mem_flatMap.2 ⟨p, hp, filed_mem ⟨_, _, _⟩⟩, List.mem_flatMap.2 ⟨p', hp', e⟩⟩
theorem take_pub {b ℓ} (h : ℓ ≤ ch.length) : (WChain.pub (ch ++ [b])).take ℓ = ch.pub.take ℓ := by
  rw [pub_concat, List.take_append_of_le_length (by simpa)]
theorem Wd.n34 (hP : P.Ok) (hH : InjR 6 H) {b} (W : Wd P H (ch ++ [b])) {ℓ Y} (hl : ℓ ≤ ch.length)
    (r : Ring P H (anchor P H (ch.pub.take ℓ)) Y) (a : Y.ins.Nodup) (p : ((Y.outs H).map (·.ψ)).Nodup)
    (c : ∀ N ∈ Y.ins, Credited P H (WChain.pub (ch ++ [b])) N) (u : Unused (WChain.pub (ch ++ [b])) Y.eff.id) :
    N3 Y.toForm ∧ N4 P (ch.pub ++ [b.map (·.toForm) ++ [Y.toForm]]) := by
  have n3 := r.n3 hP hH (a.map_on fun N m N' m' e => W.mk_inj hP hH ((W.credited_iff hP hH).1 (c N m)).1
    ((W.credited_iff hP hH).1 (c N' m')).1 e) p
  refine ⟨n3, n4_snoc (pub_concat ch b ▸ W.1.1.2.2.2) n3 ?_⟩
  rw [← pub_concat]
  exact public_events_form hP hH _ ℓ Y W ⟨by simp; omega, by rwa [take_pub hl]⟩ c u
theorem Wd.empty (W : Wd P H ch) (h : ch.length + 1 < 2 ^ P.d') : Wd P H (ch ++ [[]]) := by
  have f : forms (ch ++ [[]]) = forms ch := by simp [forms_concat]
  have f' : forms (WChain.pub (ch ++ [[]])) = forms ch.pub := by rw [forms_pub, f, forms_pub]
  refine ⟨⟨⟨by simpa, fun b hb => ?_, f' ▸ W.1.1.2.2.1, by rw [N4, shown, f']; exact W.1.1.2.2.2⟩,
    fun x hx => ?_⟩, by rw [N6, f']; exact W.2⟩
  · rw [pub_concat, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact W.1.1.2.1 b hb
    · simp [leaves]
  · rw [f] at hx
    rw [take_pub ((W.1.1.2.2.1 _ (mem_pub hx)).2.1.1.trans (forms_lt hx).le)]; exact W.1.2 x hx
theorem Wd.snoc {b Y} (W : Wd P H (ch ++ [b])) (p : Passes P H S ch.pub (b.map (·.toForm)) Y)
    (l : (leaves (b.map (·.toForm) ++ [Y.toForm])).length ≤ P.ν)
    (u : Unused (WChain.pub (ch ++ [b])) Y.eff.id) : Wd P H (ch ++ [b ++ [Y]]) := by
  have e : WChain.pub (ch ++ [b ++ [Y]]) = ch.pub ++ [b.map (·.toForm) ++ [Y.toForm]] := by
    simp [pub_concat]
  have f : forms (WChain.pub (ch ++ [b ++ [Y]])) =
      forms (WChain.pub (ch ++ [b])) ++ [(ch.pub.length, Y.toForm)] := by rw [e, forms_snoc, pub_concat]
  refine ⟨⟨⟨by simpa using W.1.1.1, fun c hc => ?_, fun x hx => ?_, e ▸ p.2.2.2.1⟩, fun x hx => ?_⟩, ?_⟩
  · rw [e, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact W.1.1.2.1 c (by rw [pub_concat]; exact List.mem_append_left _ hc)
    · exact l
  · rw [f, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact W.1.1.2.2.1 x hx
    · exact ⟨p.1, p.2.1, p.2.2.1⟩
  · rw [forms_snoc, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have a := (W.1.1.2.2.1 _ (mem_pub hx)).2.1.1
      have b := forms_lt hx
      have : x.2.ℓ ≤ ch.length := by simp at a b; omega
      have v := W.1.2 x hx
      rw [take_pub this] at v ⊢; exact v
    · rw [take_pub (by simpa using p.2.1.1)]; exact p.2.2.2.2.1
  · rw [N6, f, List.pairwise_append]
    refine ⟨W.2, by simp, fun x hx y hy n => ?_⟩
    rw [List.mem_singleton.1 hy]
    exact u.elim (fun z => z ▸ n) fun u => u x hx

end
section
variable {P : Params} {H : Hash Nat} {S : Scheme Nat} {K : Keys Nat} {r : Nat} {q : Req Nat} {z : Nat}
  {memo : List Nat} {ch : WChain} {ℓ fee : Nat}

theorem born_take {c : Chain} {x ℓ} (h : Leaf (c.take ℓ) x) :
    born (c.take ℓ) x < (c.take ℓ).length ∧ born (c.take ℓ) x = born c x := by
  have a : born (c.take ℓ) x < (c.take ℓ).length := List.findIdx_lt_length.2 (by simpa using h)
  refine ⟨a, ?_⟩
  unfold born at a ⊢
  rw [List.findIdx_take] at a ⊢; rw [List.length_take] at a; omega
theorem cell_ins (hP : P.Ok) {x} (hx : x ∈ (plan P H K q z id memo).cells) {N} (n : N ∈ x.ins) :
    ∃ y ∈ q.ins, K.full H y.1 y.2 = N := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  have hj := List.mem_range.1 hj
  exact List.mem_map.1 ((build_ins (z := z) (dec := id) (memo := memo) (sig := 0) (ch := []) (fee := 0) hP).mem_iff.1
    (mem_Yins.2 ⟨j, by rwa [build_c], by rw [build_v hj]; exact n⟩))
theorem due_wit (hP : P.Ok) (hH : InjR 6 H) (W : Wd P H ch) (ok : q.Ok P H K)
    (d : Due P H K q (plan P H K q z id memo) ch.pub ℓ fee) :
    Ring P H (anchor P H (ch.pub.take ℓ)) (pform P H S K r q z memo ch.pub ℓ fee) := by
  obtain ⟨d1, -, d3, d4, d5, -, d7⟩ := d
  have len : (ch.pub.take ℓ).length = ℓ := List.length_take_of_le d1
  refine ⟨build_N1 hP ok, (build_iff hP (W.1.1.take ℓ) ok).2 ⟨by rwa [len], d4, fun x hx => ⟨fun N n => ?_, ?_⟩⟩⟩
  · obtain ⟨y, hy, rfl⟩ := cell_ins hP hx n
    refine ⟨(born_take (d5 y hy).2).1, fun f _ m => ?_⟩
    rcases List.mem_cons.1 m with m | m
    · exact hH.ne m
    · obtain ⟨u, hu, m⟩ := F_shows m
      obtain ⟨v, hv, rfl⟩ := of_mem_pub (mem_forms_take.1 hu).1
      have c := (W.credited_iff hP hH).1 (d5 y hy).1
      exact c.2 (mem_spent.2 ⟨v, hv, W.shown_nf hP hH c.1 hv m⟩)
  · rw [len, List.map_congr_left (g := fun N => ep P ℓ - born ch.pub (N.cm H) / P.E)]
    · exact d7 x hx
    · intro N n; obtain ⟨y, hy, rfl⟩ := cell_ins hP hx n; rw [(born_take (d5 y hy).2).2]
theorem spend_lands (hP : P.Ok) (hH : InjR 6 H) (hS : S.Correct) (hr : K.avk = S.pub r) (q z memo ch ℓ fee ch' b) :
    SpendLands P H S K r q z memo ch ℓ fee ch' b := by
  intro W _ ok d W' t lt c u
  have R := due_wit (S := S) (r := r) hP hH W ok d
  have len : (ch.pub.take ℓ).length = ℓ := List.length_take_of_le d.1
  have hl : ℓ ≤ ch'.length := by have := congrArg List.length t; rw [len] at this; simp at this; omega
  have e1 : (pform P H S K r q z memo ch.pub ℓ fee).ℓ = ℓ := len
  have e2 : (pform P H S K r q z memo ch.pub ℓ fee).e = ep P ℓ := congrArg (ep P) len
  have pm : (pform P H S K r q z memo ch.pub ℓ fee).ins.Perm _ := build_ins hP
  rw [← t] at R
  have n := W'.n34 hP hH hl R (pm.nodup_iff.2 ?_) (build_pads hP hH) (fun N m => ?_) u
  · refine ⟨R.1, ⟨by rw [e1]; simpa, ?_, by rw [e1, e2]⟩, n.1, n.2, by rw [e1]; exact R.2, build_S hS hr rfl⟩
    rw [e2, pub_len]
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by have := hP.L; omega)).2 lt)
  · apply List.Nodup.of_map (·.cm H)
    rw [List.map_map, List.map_congr_left (g := fun x => (x.2.tri H).cm H)]
    · exact ok.2.2.2.2.2.2.2.1
    · intro y hy; simp only [Function.comp, Full.cm, Full.tri, full_note ok hy]
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (pm.mem_iff.1 m); exact c y hy
theorem spend_alone (hP : P.Ok) (hH : InjR 6 H) (hS : S.Correct) (hr : K.avk = S.pub r) (q z memo ch ℓ fee) :
    SpendAlone P H S K r q z memo ch ℓ fee := by
  intro W h ok d
  have W' := W.empty h
  have f : forms (ch ++ [[]]) = forms ch := by simp [forms_concat]
  have u : Unused (WChain.pub (ch ++ [[]])) q.id := by
    have := d.2.2.2.2.2.1; rwa [Unused, forms_pub, f, ← forms_pub]
  have p := spend_lands hP hH hS hr q z memo ch ℓ fee ch [] W h ok d W' rfl (by simpa using d.2.1) (fun x hx => by
    have := (W.credited_iff hP hH).1 (d.2.2.2.2.1 x hx).1
    rwa [W'.credited_iff hP hH, made, spent, f]) u
  refine ⟨if_pos ⟨d.1, fun x hx => ⟨ok.2.2.2.2.2.2.2.2.1 x hx, (d.2.2.2.2.1 x hx).1⟩,
    (due_wit hP hH W ok d).2⟩, p, W'.snoc p ?_ u⟩
  have := p.1.2.1; have := p.1.2.2.1; have := hP.ν
  simp [leaves]; omega
theorem Ring.makes_le (hP : P.Ok) {an Y t} (R : Ring P H an Y) (m : t ∈ Y.makes H) : t.v ≤ P.M := by
  rcases List.mem_append.1 m with m | m
  · obtain ⟨j, hj, m⟩ := mem_Youts.1 m
    obtain ⟨_, _, _, m, _⟩ := Cell.mem_outs.1 m
    exact (R.2 j hj).2.2.2.2.1.1 _ m
  · rw [List.mem_singleton.1 m]; exact (Nat.sub_le ..).trans (R.last hP).2.2.1
theorem sweep_accepted (hP : P.Ok) (hH : InjR 6 H) (hS : S.Correct) (hr : K.avk = S.pub r) (k N pk z ch) :
    SweepAccepted P H S K r k N pk z ch := by
  unfold SweepAccepted
  intro q W h a age
  obtain ⟨x, hx, m⟩ := mem_made.1 ((W.credited_iff hP hH).1 a.2).1
  have R := W.1.ring hx
  have v : N.v ≤ P.M := R.makes_le hP m
  have n : 1 ≤ P.nmax := R.1.1.trans R.1.2.1
  have ok : q.Ok P H K := by simp [Req.Ok, q, sweep, Req.n, v, n]; exact a.1
  have i : (pform P H S K r q z [] ch.pub ch.length 0).ins = [K.full H k N] :=
    List.perm_singleton.1 (build_ins hP)
  refine ⟨ok, spend_alone hP hH hS hr q z [] ch _ _ W h ok ⟨by simp, ?_, le_rfl, le_rfl, fun y hy => ?_, .inl rfl,
    fun c hc => ?_⟩, i⟩
  · have := heights hP ch.length; have := hP.L; rw [pub_len]; omega
  · obtain rfl := List.mem_singleton.1 hy
    exact ⟨a.2, by rw [List.take_of_length_le (by simp)]; exact a.2.1⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
    have s : (pcell P H K q z id j).ins.Sublist [K.full H k N] := by
      rw [← i, WForm.ins, pform, build_c]
      have := sub_flat (fun j => ((pform P H S K r q z [] ch.pub ch.length 0).v j).ins)
        (List.singleton_sublist.2 hj)
      simp only [pform, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        build_v (List.mem_range.1 hj)] at this
      exact this
    have e : (K.full H k N).cm H = (N.tri H).cm H := by
      rw [Full.cm, Full.tri, full_note ok (y := (k, N)) (by simp [q, sweep])]
    rcases List.sublist_singleton.1 s with s | s <;> rw [s] <;> simp
    rw [e]; omega

end
end PrunedLedger
