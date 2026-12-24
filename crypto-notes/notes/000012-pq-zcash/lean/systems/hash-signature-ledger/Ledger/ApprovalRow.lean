import Ledger.BreakTable
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace PrunedLedger
instance : Ok 7 .own .own := ⟨by decide⟩
instance : Ok 7 .cm .cm := ⟨by decide⟩
instance : Ok 7 .pk .pk := ⟨by decide⟩
instance : Ok 7 .nk .nk := ⟨by decide⟩
instance : Ok 7 .mk .mk := ⟨by decide⟩
instance : Ok 7 .nf .nf := ⟨by decide⟩
instance : Ok 7 .cell .cell := ⟨by decide⟩
instance : Ok 7 .rk .rk := ⟨by decide⟩
instance : Ok 7 .link .link := ⟨by decide⟩
instance : Ok 7 .acts .acts := ⟨by decide⟩
instance : Ok 7 .sp .sp := ⟨by decide⟩
instance : Ok 7 .out .out := ⟨by decide⟩
instance : Ok 7 .fee .fee := ⟨by decide⟩
instance : Ok 7 .ak .ak := ⟨by decide⟩
instance : Ok 7 .rng .rng := ⟨by decide⟩
instance : Ok 7 .tx .tx := ⟨by decide⟩
instance : Ok 7 .msg .msg := ⟨by decide⟩
instance : Ok 7 .sp .out := ⟨by decide⟩
instance : Ok 7 .nf .cm := ⟨by decide⟩
instance : Ok 7 .nf .pad := ⟨by decide⟩
instance : Ok 7 .out .sp := ⟨by decide⟩
instance : Ok 7 .cm .nf := ⟨by decide⟩
instance : Ok 7 .pad .nf := ⟨by decide⟩
instance : Zo 7 .sp := ⟨by decide⟩
instance : Zo 7 .out := ⟨by decide⟩
instance : Zo 7 .fee := ⟨by decide⟩
section
variable {P : Params} {H : Hash Nat} {S : Scheme Nat}

theorem Tri.cm_inj (hH : InjR 7 H) {t t' : Tri Nat} : t.cm H = t'.cm H ↔ t = t' := by
  cases t; cases t'; simp [Tri.cm, hH.eq]
theorem Note.tri_inj (hH : InjR 7 H) {N N' : Note Nat} : N.tri H = N'.tri H ↔ N = N' := by
  cases N; cases N'; simp [Note.tri, hH.eq]; tauto
theorem Full.pk_inj (hH : InjR 7 H) {N N' : Full Nat} : N.pk H = N'.pk H ↔ N.ak = N'.ak ∧ N.nk = N'.nk := by
  simp [Full.pk, hH.eq]
theorem Full.note_inj (hH : InjR 7 H) {N N' : Full Nat} : N.note H = N'.note H ↔ N = N' := by
  cases N; cases N'; simp [Full.note, Full.pk_inj hH]; tauto
theorem Full.tri_inj (hH : InjR 7 H) {N N' : Full Nat} : N.tri H = N'.tri H ↔ N = N' := by
  simp [Full.tri, Note.tri_inj hH, Full.note_inj hH]
theorem Full.cm_inj (hH : InjR 7 H) {N N' : Full Nat} : N.cm H = N'.cm H ↔ N = N' := by
  simp [Full.cm, Tri.cm_inj hH, Full.tri_inj hH]
theorem Full.mk_inj (hH : InjR 7 H) {N N' : Full Nat} :
    N.mk' H = N'.mk' H ↔ N.nk = N'.nk ∧ N.ak = N'.ak ∧ N.rcm = N'.rcm ∧ N.ψ = N'.ψ := by
  simp [Full.mk', hH.eq]
theorem Full.nf_inj (hH : InjR 7 H) {N N' : Full Nat} {f f'} :
    N.nf H f = N'.nf H f' ↔ N.mk' H = N'.mk' H ∧ f = f' := by simp [Full.nf, hH.eq]
theorem Opening.desc_inj (hH : InjR 7 H) {x y : Opening Nat} : x.desc H = y.desc H ↔ x = y := by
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
theorem Eff.tx_inj (hH : InjR 7 H) {x y : Eff Nat} : x.tx H = y.tx H ↔ x = y :=
  ⟨fun h => Eff.args_inj (hH.eq.1 h).2, fun h => h ▸ rfl⟩
theorem alpha_inj (hH : InjR 7 H) {s s' θ θ' c c'} :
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
theorem Ring.prev (hH : InjR 7 H) {an Y j} (h : Ring P H an Y) (hj : j < Y.eff.c) :
    (Y.v j).prev = Y.op P H ((j + Y.eff.c - 1) % Y.eff.c) := by
  rw [← Opening.desc_inj hH, h.desc (Nat.mod_lt _ (by omega))]; exact (h.2 j hj).2.1.2.2
theorem Ring.prev_succ (hH : InjR 7 H) {an Y j} (h : Ring P H an Y) (hj : j + 1 < Y.eff.c) :
    (Y.v (j + 1)).prev = Y.op P H j := by
  rw [h.prev hH hj, show j + 1 + Y.eff.c - 1 = j + Y.eff.c by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
theorem Ring.prev_zero (hP : P.Ok) (hH : InjR 7 H) {an Y} (h : Ring P H an Y) :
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
theorem Ring.net (hP : P.Ok) (hH : InjR 7 H) {an Y} (h : Ring P H an Y) :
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
theorem Ring.bal (hP : P.Ok) (hH : InjR 7 H) {an Y} (h : Ring P H an Y) : Bal H Y := by
  have hc := h.1.c_pos hP
  have k := h.net hP hH
  have s := Y.net_sum (Y.eff.c - 1) (by omega)
  rw [show Y.eff.c - 1 + 1 = Y.eff.c by omega, if_pos rfl, flat_net (H := H)] at s
  unfold Bal WForm.ins WForm.outs WForm.last; omega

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

end
section
variable {P : Params} {H : Hash Nat} {h : List Nat → Nat}

/-! gaps -/
theorem mem_ins {x y l} : y ∈ ins x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons z l ih => unfold ins; split; simp; split <;> simp_all; tauto
/-! forms -/
theorem forms_concat {α} (ch : List (List α)) (b) :
    forms (ch ++ [b]) = forms ch ++ b.map fun Y => (ch.length, Y) := by
  simp [forms, List.zipIdx_append]
theorem forms_pub (ch : WChain) : forms ch.pub = (forms ch).map fun x => (x.1, x.2.toForm) := by
  induction ch using List.reverseRecOn with
  | nil => rfl
  | append_singleton ch b ih =>
    simp only [WChain.pub, List.map_append, List.map_cons, List.map_nil, forms_concat] at ih ⊢
    rw [ih]; simp [Function.comp_def]
@[simp] theorem pub_len (ch : WChain) : ch.pub.length = ch.length := by simp [WChain.pub]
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
theorem WitV.ring {ch : WChain} (h : WitV P H ch) {x} (hx : x ∈ forms ch) :
    Ring P H (anchor P H (ch.pub.take x.2.ℓ)) x.2 := ⟨(h.1.2.2.1 _ (mem_pub hx)).1, h.2 x hx⟩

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
theorem nf_ne_cm (hH : InjR 7 H) {N : Full Nat} {f} {t : Tri Nat} : N.nf H f ≠ t.cm H := by
  simp [Full.nf, Tri.cm, hH.eq]
theorem nf_ne_out (hH : InjR 7 H) {N : Full Nat} {f} {Y : WForm} {t} (h : t ∈ Y.outs H) : N.nf H f ≠ t.ψ := by
  obtain ⟨a, e⟩ := outs_pad h; simp [Full.nf, e, hH.eq]
theorem PairsOk.nf (hH : InjR 7 H) {Y : WForm} (h : PairsOk H Y) {N : Full Nat} {f}
    (m : N.nf H f ∈ Y.shows) : ∃ N' ∈ Y.ins, N.mk' H = N'.mk' H := by
  rcases h.shows.1 m with ⟨N', m, e | e⟩ | ⟨t, m, e | e⟩
  · exact ⟨N', m, ((Full.nf_inj hH).1 e).1⟩
  · exact ⟨N', m, ((Full.nf_inj hH).1 e).1⟩
  · exact absurd e (nf_ne_cm hH)
  · exact absurd e (nf_ne_out hH m)

def sp (ch : WChain) : List ((Nat × WForm) × Full Nat × Evid) :=
  (forms ch).flatMap fun x => x.2.spends.map fun s => (x, s)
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
theorem alpha_ne (hH : InjR 7 H) {α} (l : List α) (s : α → Bool) (θ c : α → Nat) :
    ∀ x ∈ l.map fun a => alpha H (s a) (θ a) (c a), x ≠ 0 := by
  intro x hx; obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx; exact hH.ne

structure Alike (H : Hash Nat) (R : Run Nat) (c : DCell Nat) (w : Cell Nat) (last : Bool) : Prop where
  γ : w.γ = H .rng [c.ζ, R.lo, R.hi]
  ak : w.aks = c.β.map fun b => H .ak [R.avk, b]
  acts : c.acts.map (fun a => (a.spend, a.N.tri H)) = w.acts.map fun a => (a.isSpend, a.tri H w.ρ)
  some : c.fee.isSome ↔ last
  fee : ∀ f ∈ c.fee, w.κs = f.κ H ∧ w.w = f.w ∧ w.cap = f.cap
  eb : c.eb = w.eb
theorem alike (hH : InjR 7 H) {R : Run Nat} {c} {w : Cell Nat} {vb last}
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
theorem ins_eq (hH : InjR 7 H) (ρ) : ∀ {a : List (DAct Nat)} {b : List (Act Nat)},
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

theorem On.eff (hH : InjR 7 H) {R Y} (h : On P H R Y) : R.eff = Y.eff := (Eff.tx_inj hH).1 h.2
theorem On.range {R : Run Nat} (h : R.D1 P H) {x} (hx : x ∈ R.cells.zipIdx R.lo) : R.lo ≤ x.2 ∧ x.2 < R.hi := by
  have := List.mem_zipIdx hx; have := h.2.2.1; omega
theorem On.alike (hH : InjR 7 H) {an R Y} (r : Ring P H an Y) (h : On P H R Y) {x}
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
theorem zip_fst {α} {l : List α} {k x} (h : x ∈ l.zipIdx k) : x.1 ∈ l := by
  have := List.mem_map_of_mem (f := Prod.fst) h; simpa using this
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

theorem approval_owner_key (hP : P.Ok) (hH : InjR 7 H) (an Y runs avk β N f f' j) :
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

theorem approval_single_run (hP : P.Ok) (hH : InjR 7 H) (an Y R) : ApprovalTruth P H an Y R := by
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

theorem listed (hP : P.Ok) (hH : InjR 7 H) {an Y runs avk β} {N N' : Full Nat} (r : Ring P H an Y)
    (s : Y.WitS P H S) (ok : ∀ R ∈ runs, R.Ok P H) (nf : NoForgery H S runs avk Y) (o : N.Of H avk β)
    (m : N' ∈ Y.ins) (e : N'.pk H = N.pk H) :
    ∃ R ∈ runs, R.avk = avk ∧ Truth H R Y ∧ Obeys P H R Y ∧ R.Lists (N'.note H) := by
  obtain ⟨j, hj, m⟩ := mem_Yins.1 m
  obtain ⟨R, hR, a, e, l1, l2⟩ := approval_owner_key hP hH an Y runs avk β N 0 0 j r s ok nf hj (.inl ⟨o, N', m, .inl e⟩)
  obtain ⟨t, b⟩ := approval_single_run hP hH an Y R r ⟨ok R hR, by rw [e]⟩
  obtain ⟨c, hc⟩ := zip_mem (l := R.cells) l1 (by have := (ok R hR).1.2.2.1; omega)
  have : N'.note H ∈ (c.acts.filter (·.spend)).map (·.N) := by
    rw [(t.2 _ hc).2.1]; exact List.mem_map.2 ⟨_, m, rfl⟩
  obtain ⟨x, hx, e⟩ := List.mem_map.1 this
  rw [List.mem_filter] at hx
  exact ⟨R, hR, a, t, b, x, List.mem_flatMap.2 ⟨c, zip_fst hc, hx.1⟩, hx.2, e⟩
end
end PrunedLedger
