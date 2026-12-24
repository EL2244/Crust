import Ledger.Claims
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! The ring lemmas for injective H -/
namespace PrunedLedger
variable {P : Params} {H : Hash Nat} {S : Scheme Nat}

theorem Tri.cm_inj (hH : Inj H) {t t' : Tri Nat} : t.cm H = t'.cm H ↔ t = t' := by
  cases t; cases t'; simp [Tri.cm, hH.eq]
theorem Note.tri_inj (hH : Inj H) {N N' : Note Nat} : N.tri H = N'.tri H ↔ N = N' := by
  cases N; cases N'; simp [Note.tri, hH.eq]; tauto
theorem Full.pk_inj (hH : Inj H) {N N' : Full Nat} : N.pk H = N'.pk H ↔ N.ak = N'.ak ∧ N.nk = N'.nk := by
  simp [Full.pk, hH.eq]
theorem Full.note_inj (hH : Inj H) {N N' : Full Nat} : N.note H = N'.note H ↔ N = N' := by
  cases N; cases N'; simp [Full.note, Full.pk_inj hH]; tauto
theorem Full.tri_inj (hH : Inj H) {N N' : Full Nat} : N.tri H = N'.tri H ↔ N = N' := by
  simp [Full.tri, Note.tri_inj hH, Full.note_inj hH]
theorem Full.cm_inj (hH : Inj H) {N N' : Full Nat} : N.cm H = N'.cm H ↔ N = N' := by
  simp [Full.cm, Tri.cm_inj hH, Full.tri_inj hH]
theorem Full.mk_inj (hH : Inj H) {N N' : Full Nat} :
    N.mk' H = N'.mk' H ↔ N.nk = N'.nk ∧ N.ak = N'.ak ∧ N.rcm = N'.rcm ∧ N.ψ = N'.ψ := by
  simp [Full.mk', hH.eq]
theorem Full.nf_inj (hH : Inj H) {N N' : Full Nat} {f f'} :
    N.nf H f = N'.nf H f' ↔ N.mk' H = N'.mk' H ∧ f = f' := by simp [Full.nf, hH.eq]
theorem Opening.desc_inj (hH : Inj H) {x y : Opening Nat} : x.desc H = y.desc H ↔ x = y := by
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
theorem Eff.tx_inj (hH : Inj H) {x y : Eff Nat} : x.tx H = y.tx H ↔ x = y :=
  ⟨fun h => Eff.args_inj (hH.eq.1 h).2, fun h => h ▸ rfl⟩
theorem alpha_inj (hH : Inj H) {s s' θ θ' c c'} :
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

/-- the opening that V_j computes -/
def WForm.op (P : Params) (H : Hash Nat) (Y : WForm) (j : Nat) : Opening Nat :=
  (Y.v j).opening P H (if j = 0 then Y.eff.vb else 0) (j + 1 = Y.eff.c)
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
    chunk P Y.pairs j = (Y.v j).acts.map (·.pair H (Y.v j).ρ Y.e) := (h.2 j hj).2.2.2.2.2.1
/-- V6 for the whole form -/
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

theorem val_nil {α} (v : α → Nat) : val v [] = 0 := rfl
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
/-- all cells together have net vb -/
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

theorem ring_balance (hP : P.Ok) (hH : Inj H) (an : Nat) (Y : WForm) : RingBalance P H an Y := by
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

theorem ring_sharing (hP : P.Ok) (hH : Inj H) (an an' : Nat) (X Y : WForm) : RingSharing P H an an' X Y := by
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
end PrunedLedger
