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
instance : Ok 4 .cell .cell := ⟨by decide⟩
instance : Ok 4 .link .link := ⟨by decide⟩
instance : Ok 4 .an .an := ⟨by decide⟩
instance : Ok 4 .nd .nd := ⟨by decide⟩
instance : Ok 4 .cm .cm := ⟨by decide⟩
instance : Ok 4 .own .own := ⟨by decide⟩
instance : Ok 4 .pk .pk := ⟨by decide⟩
instance : Ok 4 .nk .nk := ⟨by decide⟩
instance : Ok 4 .mk .mk := ⟨by decide⟩
instance : Ok 4 .hn .hn := ⟨by decide⟩
instance : Ok 4 .gap .gap := ⟨by decide⟩
instance : Ok 4 .pad .pad := ⟨by decide⟩
instance : Ok 4 .rho .rho := ⟨by decide⟩
instance : Ok 4 .pub .pub := ⟨by decide⟩
instance : Ok 4 .tx .tx := ⟨by decide⟩
instance : Ok 4 .nf .nf := ⟨by decide⟩
instance : Ok 4 .nf .cm := ⟨by decide⟩
instance : Ok 4 .pad .cell := ⟨by decide⟩
instance : Ok 4 .cm .pub := ⟨by decide⟩
instance : Ok 4 .nf .pad := ⟨by decide⟩
instance : Ok 4 .cm .pad := ⟨by decide⟩
instance : Ok 4 .cm .nf := ⟨by decide⟩
instance : Ok 4 .cell .pad := ⟨by decide⟩
instance : Ok 4 .pub .cm := ⟨by decide⟩
instance : Ok 4 .pad .nf := ⟨by decide⟩
instance : Ok 4 .pad .cm := ⟨by decide⟩
instance : Zo 4 .nd := ⟨by decide⟩
instance : Zo 4 .cm := ⟨by decide⟩
instance : Zo 4 .hn := ⟨by decide⟩
instance : Zo 4 .gap := ⟨by decide⟩
instance : Zo 4 .nf := ⟨by decide⟩
instance : Zo 4 .pad := ⟨by decide⟩
section
variable {P : Params} {H : Hash Nat} {S : Scheme Nat}

theorem Tri.cm_inj (hH : InjR 4 H) {t t' : Tri Nat} : t.cm H = t'.cm H ↔ t = t' := by
  cases t; cases t'; simp [Tri.cm, hH.eq]
theorem Note.tri_inj (hH : InjR 4 H) {N N' : Note Nat} : N.tri H = N'.tri H ↔ N = N' := by
  cases N; cases N'; simp [Note.tri, hH.eq]; tauto
theorem Full.pk_inj (hH : InjR 4 H) {N N' : Full Nat} : N.pk H = N'.pk H ↔ N.ak = N'.ak ∧ N.nk = N'.nk := by
  simp [Full.pk, hH.eq]
theorem Full.note_inj (hH : InjR 4 H) {N N' : Full Nat} : N.note H = N'.note H ↔ N = N' := by
  cases N; cases N'; simp [Full.note, Full.pk_inj hH]; tauto
theorem Full.tri_inj (hH : InjR 4 H) {N N' : Full Nat} : N.tri H = N'.tri H ↔ N = N' := by
  simp [Full.tri, Note.tri_inj hH, Full.note_inj hH]
theorem Full.cm_inj (hH : InjR 4 H) {N N' : Full Nat} : N.cm H = N'.cm H ↔ N = N' := by
  simp [Full.cm, Tri.cm_inj hH, Full.tri_inj hH]
theorem Full.mk_inj (hH : InjR 4 H) {N N' : Full Nat} :
    N.mk' H = N'.mk' H ↔ N.nk = N'.nk ∧ N.ak = N'.ak ∧ N.rcm = N'.rcm ∧ N.ψ = N'.ψ := by
  simp [Full.mk', hH.eq]
theorem Full.nf_inj (hH : InjR 4 H) {N N' : Full Nat} {f f'} :
    N.nf H f = N'.nf H f' ↔ N.mk' H = N'.mk' H ∧ f = f' := by simp [Full.nf, hH.eq]
theorem Opening.desc_inj (hH : InjR 4 H) {x y : Opening Nat} : x.desc H = y.desc H ↔ x = y := by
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
theorem Eff.tx_inj (hH : InjR 4 H) {x y : Eff Nat} : x.tx H = y.tx H ↔ x = y :=
  ⟨fun h => Eff.args_inj (hH.eq.1 h).2, fun h => h ▸ rfl⟩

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
theorem Ring.prev (hH : InjR 4 H) {an Y j} (h : Ring P H an Y) (hj : j < Y.eff.c) :
    (Y.v j).prev = Y.op P H ((j + Y.eff.c - 1) % Y.eff.c) := by
  rw [← Opening.desc_inj hH, h.desc (Nat.mod_lt _ (by omega))]; exact (h.2 j hj).2.1.2.2
theorem Ring.prev_succ (hH : InjR 4 H) {an Y j} (h : Ring P H an Y) (hj : j + 1 < Y.eff.c) :
    (Y.v (j + 1)).prev = Y.op P H j := by
  rw [h.prev hH hj, show j + 1 + Y.eff.c - 1 = j + Y.eff.c by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
theorem Ring.prev_zero (hP : P.Ok) (hH : InjR 4 H) {an Y} (h : Ring P H an Y) :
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
theorem Ring.net (hP : P.Ok) (hH : InjR 4 H) {an Y} (h : Ring P H an Y) :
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
theorem Ring.bal (hP : P.Ok) (hH : InjR 4 H) {an Y} (h : Ring P H an Y) : Bal H Y := by
  have hc := h.1.c_pos hP
  have k := h.net hP hH
  have s := Y.net_sum (Y.eff.c - 1) (by omega)
  rw [show Y.eff.c - 1 + 1 = Y.eff.c by omega, if_pos rfl, flat_net (H := H)] at s
  unfold Bal WForm.ins WForm.outs WForm.last; omega

theorem ring_balance (hP : P.Ok) (hH : InjR 4 H) (an : Nat) (Y : WForm) : RingBalance P H an Y := by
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

theorem ring_sharing (hP : P.Ok) (hH : InjR 4 H) (an an' : Nat) (X Y : WForm) : RingSharing P H an an' X Y := by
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
theorem path_in_forest (hP : P.Ok) (hH : InjR 4 H) (t : Tag) [Ok 4 t t] [Zo 4 t] {x π ls} (hx : x ≠ 0)
    (c : Climbs P (H t) x π (forest P (H t) ls)) :
    index P π < ls.length ∧ x ∈ ls.getD (index P π) [] :=
  forest_climb hP.d (fun _ _ e => (hH.eq.1 e).2) (fun _ => hH.ne) hx c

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
theorem mem_sort {y} {s : List Nat} : y ∈ s.foldr ins [] ↔ y ∈ s := by
  induction s <;> simp_all [mem_ins]
theorem sort_sorted (s : List Nat) : (s.foldr ins []).Pairwise (· < ·) := by
  induction s with | nil => simp | cons _ _ ih => exact ins_sorted ih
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
theorem WitV.base (hP : P.Ok) (hH : InjR 4 H) {ch : WChain} (h : WitV P H ch) : Base P H ch where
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
theorem nf_ne_cm (hH : InjR 4 H) {N : Full Nat} {f} {t : Tri Nat} : N.nf H f ≠ t.cm H := by
  simp [Full.nf, Tri.cm, hH.eq]
theorem nf_ne_out (hH : InjR 4 H) {N : Full Nat} {f} {Y : WForm} {t} (h : t ∈ Y.outs H) : N.nf H f ≠ t.ψ := by
  obtain ⟨a, e⟩ := outs_pad h; simp [Full.nf, e, hH.eq]
theorem cm_ne_out (hH : InjR 4 H) {t' : Tri Nat} {Y : WForm} {t} (h : t ∈ Y.outs H) : t'.cm H ≠ t.ψ := by
  obtain ⟨a, e⟩ := outs_pad h; simp [Tri.cm, e, hH.eq]
theorem PairsOk.nf (hH : InjR 4 H) {Y : WForm} (h : PairsOk H Y) {N : Full Nat} {f}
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
theorem Base.leaf (hH : InjR 4 H) {ch} (B : Base P H ch) {x} (hx : x ∈ forms ch) {t : Tri Nat} :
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
theorem Base.leaf_iff (hH : InjR 4 H) {ch} (B : Base P H ch) {t : Tri Nat} :
    Leaf ch.pub (t.cm H) ↔ t ∈ made H ch := by
  rw [PrunedLedger.leaf_iff, mem_made]
  constructor
  · rintro ⟨y, hy, r⟩; obtain ⟨x, hx, rfl⟩ := of_mem_pub hy; exact ⟨x, hx, (B.leaf hH hx).1 r⟩
  · rintro ⟨x, hx, r⟩; exact ⟨_, mem_pub hx, (B.leaf hH hx).2 r⟩
theorem Base.F_ne (hH : InjR 4 H) {ch} (B : Base P H ch) (f) : 0 ∉ F P ch.pub f := fun m => by
  obtain ⟨y, hy, m⟩ := F_shows m
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  rcases (B.pairs x hx).shows.1 m with ⟨N', m, e | e⟩ | ⟨t, m, e | e⟩
  · exact hH.ne e.symm
  · exact hH.ne e.symm
  · exact hH.ne e.symm
  · obtain ⟨a, e'⟩ := outs_pad m; exact hH.ne (e'.symm.trans e.symm)

theorem Base.birth_order_base (hP : P.Ok) (hH : InjR 4 H) {ch} (B : Base P H ch) {ℓ x w} (hl : ℓ ≤ ch.length)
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
    obtain ⟨a, b⟩ := path_in_forest hP hH .nd (hH.ne) c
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
    obtain ⟨a, b⟩ := path_in_forest hP hH .hn (hH.ne) c
    rw [e1] at hf
    simp only [i, files, len, List.getD, List.getElem?_map, List.getElem?_range hf, Option.map_some,
      Option.getD_some, file, List.mem_map, hH.eq, true_and, List.cons.injEq, and_true] at b
    obtain ⟨⟨lo, hi⟩, m, rfl, rfl⟩ := b
    rw [← F_final hP hf]
    exact gap_absent (fun z => B.F_ne hH f ((F_final hP hf).1 z)) m h1 h2
theorem birth_order (hP : P.Ok) (hH : InjR 4 H) (ch : WChain) (ℓ x w) : BirthOrder P H ch ℓ x w :=
  fun h hl ha v => (h.base hP hH).birth_order_base hP hH hl ha v.1 v.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2

theorem Base.spend (hP : P.Ok) (hH : InjR 4 H) {ch} (B : Base P H ch) {x} (hx : x ∈ forms ch) {s}
    (hs : s ∈ x.2.spends) : (index P s.2.π < x.1 ∧ ∃ Y, (index P s.2.π, Y) ∈ forms ch ∧
      s.1.tri H ∈ Y.makes H) ∧ ∀ f < x.2.e, s.2.birth P ≤ f → s.1.nf H f ∉ F P ch.pub f := by
  simp only [WForm.spends, List.mem_flatMap, List.mem_range] at hs
  obtain ⟨j, hj, hs⟩ := hs
  obtain ⟨a, b, c⟩ := B.v x hx j hj
  have n := (B.n2 x hx).1
  have := (B.birth_order_base hP hH (n.trans (forms_lt hx).le) rfl a b c).2 s hs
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
theorem Base.spend_window_base (hP : P.Ok) (hH : InjR 4 H) {ch} (B : Base P H ch) : (sp ch).Pairwise fun a b =>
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
theorem spend_window_form (hP : P.Ok) (hH : InjR 4 H) (ch : WChain) : SpendWindow P H ch := fun h => by
  have := (h.base hP hH).spend_window_base hP hH
  rw [show ((forms ch).flatMap fun x => x.2.spends.map fun s => (x.1, s)) =
    (sp ch).map fun a => (a.1.1, a.2) by simp [sp, List.map_flatMap, Function.comp_def]]
  exact List.pairwise_map.2 this

end
section
variable {P : Params} {H : Hash Nat} {ch : WChain}

theorem Base.ins_sp (B : Base P H ch) {x} (hx : x ∈ forms ch) {N} (m : N ∈ x.2.ins) :
    ∃ s ∈ x.2.spends, s.1 = N := by
  rw [← spends_fst fun j hj => (B.v x hx j hj).2.1] at m; exact List.mem_map.1 m
theorem Base.earlier (hP : P.Ok) (hH : InjR 4 H) (B : Base P H ch) {x} (hx : x ∈ forms ch) {N}
    (m : N ∈ x.2.ins) : ∃ y ∈ forms ch, y.1 < x.1 ∧ N.tri H ∈ y.2.makes H := by
  obtain ⟨s, hs, rfl⟩ := B.ins_sp hx m
  obtain ⟨⟨a, Y, b, c⟩, _⟩ := B.spend hP hH hx hs
  exact ⟨_, b, a, c⟩
theorem Base.spent_made (hP : P.Ok) (hH : InjR 4 H) (B : Base P H ch) {N} (m : N ∈ spent ch) :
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
theorem spent_once_step (hP : P.Ok) (hH : InjR 4 H) (B : Base P H ch) {h} (A : OneBirth H ch h) :
    (sp ch).Pairwise fun a b => b.1.1 ≤ h → a.2.1 ≠ b.2.1 := by
  refine ((B.spend_window_base hP hH).and (sp_sorted ch)).imp_of_mem fun {a b} ha hb ⟨l, le⟩ hh e => ?_
  obtain ⟨ha, ha'⟩ := mem_sp.1 ha; obtain ⟨hb, hb'⟩ := mem_sp.1 hb
  obtain ⟨⟨a1, X, a2, a3⟩, _⟩ := B.spend hP hH ha ha'
  obtain ⟨⟨b1, Y, b2, b3⟩, _⟩ := B.spend hP hH hb hb'
  have l := l (by rw [e])
  have : index P a.2.2.π = index P b.2.2.π := by
    by_contra c
    exact A _ a2 _ b2 (by simp only; omega) (by simp only; omega) c ⟨_, a3, _, b3, by rw [e]⟩
  have : b.2.2.birth P ≤ a.1.1 / P.E := Nat.div_le_div_right (by omega)
  omega
theorem unshared_step (hP : P.Ok) (hH : InjR 4 H) (W : Wd P H ch) {h} (A : OneBirth H ch h) :
    (forms ch).Pairwise fun x y => y.1 ≤ h → ¬ (SamePsi H x.2 y.2 ∨ (∃ a ∈ x.2.eff.A, a ∈ y.2.eff.A) ∨
      x.2.eff.tx H = y.2.eff.tx H) := by
  have B := W.1.base hP hH
  have b := spent_once_step hP hH B A
  rw [sp, List.pairwise_flatMap] at b
  have n := W.2
  rw [N6, forms_pub, List.pairwise_map] at n
  refine (b.2.and n).imp_of_mem fun {x y} hx hy ⟨b, n⟩ hh s => ?_
  rcases (ring_sharing hP hH _ _ _ _ (W.1.ring hx) (W.1.ring hy) s).2 with ⟨N, m, N', m', e⟩ | ⟨a, e⟩
  · obtain ⟨s, hs, rfl⟩ := B.ins_sp hx m
    obtain ⟨s', hs', rfl⟩ := B.ins_sp hy m'
    exact b _ (List.mem_map_of_mem hs) _ (List.mem_map_of_mem hs') hh ((Full.cm_inj hH).1 e)
  · exact n a e
theorem SamePsi.symm {X Y} : SamePsi H X Y → SamePsi H Y X := fun ⟨t, a, u, b, e⟩ => ⟨u, b, t, a, e.symm⟩
theorem oneBirth (hP : P.Ok) (hH : InjR 4 H) (W : Wd P H ch) (h) : OneBirth H ch h := by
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
theorem Wd.far (hP : P.Ok) (hH : InjR 4 H) (W : Wd P H ch) :
    (forms ch).Pairwise fun x y => ¬ (SamePsi H x.2 y.2 ∨ (∃ a ∈ x.2.eff.A, a ∈ y.2.eff.A) ∨
      x.2.eff.tx H = y.2.eff.tx H) :=
  (unshared_step hP hH W (oneBirth hP hH W ch.length)).imp_of_mem fun _ hy c => c (forms_lt hy).le
theorem snd_sub (l : List (Nat × Nat)) : (l.map (·.2)).Sublist (l.flatMap fun p => [p.1, p.2]) := by
  induction l with
  | nil => simp
  | cons a l ih => exact (ih.cons_cons _).cons _
theorem Ring.change_psi (hP : P.Ok) {an Y} (h : Ring P H an Y) : ∃ a, Y.change.ψ = H .cell a :=
  ⟨_, (h.desc (j := Y.eff.c - 1) (by have := h.1.c_pos hP; omega)).symm⟩
theorem Ring.makes_nodup (hP : P.Ok) (hH : InjR 4 H) {an Y} (h : Ring P H an Y)
    (n : ((Y.outs H).map (·.ψ)).Nodup) : ((Y.makes H).map (·.ψ)).Nodup := by
  rw [WForm.makes, List.map_append, List.nodup_append]
  refine ⟨n, by simp, fun a ha b hb e => ?_⟩
  obtain ⟨t, m, rfl⟩ := List.mem_map.1 ha
  obtain ⟨x, e1⟩ := outs_pad m
  obtain ⟨y, e2⟩ := h.change_psi hP
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
  rw [hb, e1, e2, hH.eq] at e; simp at e
theorem Wd.psi_nodup (hP : P.Ok) (hH : InjR 4 H) (W : Wd P H ch) : ((made H ch).map (·.ψ)).Nodup := by
  rw [made, List.map_flatMap, List.Nodup, List.pairwise_flatMap]
  refine ⟨fun x hx => (W.1.ring hx).makes_nodup hP hH ?_, (W.far hP hH).imp fun c a ha b hb e => ?_⟩
  · have n := (W.1.1.2.2.1 _ (mem_pub hx)).2.2
    have s := (PairsOk.outs_sub ((W.1.ring hx).pairs hP)).map (·.2)
    rw [List.map_map] at s
    exact (List.nodup_append.1 n).1.sublist (s.trans (snd_sub _))
  · obtain ⟨t, m, rfl⟩ := List.mem_map.1 ha; obtain ⟨u, m', rfl⟩ := List.mem_map.1 hb
    exact c (.inl ⟨t, m, u, m', e⟩)
theorem Wd.psi_inj (hP : P.Ok) (hH : InjR 4 H) (W : Wd P H ch) {t u} (a : t ∈ made H ch) (b : u ∈ made H ch)
    (e : t.ψ = u.ψ) : t = u := List.inj_on_of_nodup_map (W.psi_nodup hP hH) a b e
theorem Wd.mk_inj (hP : P.Ok) (hH : InjR 4 H) (W : Wd P H ch) {N N' : Full Nat} (a : N.tri H ∈ made H ch)
    (b : N'.tri H ∈ made H ch) (e : N.mk' H = N'.mk' H) : N = N' :=
  (Full.tri_inj hH).1 (W.psi_inj hP hH a b ((Full.mk_inj hH).1 e).2.2.2)

theorem distinct_nullifiers (hP : P.Ok) (hH : InjR 4 H) (ch : WChain) (N N' f f') : DistinctNullifiers P H ch N N' f f' :=
  fun W a b n e => have B := W.1.base hP hH
  n (by rw [W.mk_inj hP hH ((B.leaf_iff hH).1 a) ((B.leaf_iff hH).1 b) ((Full.nf_inj hH).1 e).1])
theorem Wd.shown_nf (hP : P.Ok) (hH : InjR 4 H) (W : Wd P H ch) {N : Full Nat} (a : N.tri H ∈ made H ch)
    {x} (hx : x ∈ forms ch) {f} (m : N.nf H f ∈ x.2.shows) : N ∈ x.2.ins := by
  have B := W.1.base hP hH
  obtain ⟨N', m, e⟩ := (B.pairs x hx).nf hH m
  rwa [W.mk_inj hP hH a (B.spent_made hP hH (mem_spent.2 ⟨x, hx, m⟩)) e]
theorem PairsOk.get {Y : WForm} (h : PairsOk H Y) {i : Nat} {p} (hp : Y.pairs[i]? = some p) :
    ∃ j < Y.eff.c, ∃ a ∈ (Y.v j).acts, Y.acts[i]? = some a ∧ p = a.pair H (Y.v j).ρ Y.e := by
  let L := (List.range Y.eff.c).flatMap fun j => (Y.v j).acts.map fun a => (a, j)
  have a : Y.pairs = L.map fun x => x.1.pair H (Y.v x.2).ρ Y.e := by
    rw [h]; simp [L, List.map_flatMap, Function.comp_def]
  have b : Y.acts = L.map (·.1) := by simp [L, WForm.acts, List.map_flatMap, Function.comp_def]
  rw [a, List.getElem?_map, Option.map_eq_some_iff] at hp
  obtain ⟨x, hx, e⟩ := hp
  have m := List.mem_of_getElem? hx
  simp only [L, List.mem_flatMap, List.mem_range, List.mem_map] at m
  obtain ⟨j, hj, a, ha, rfl⟩ := m
  exact ⟨j, hj, a, ha, by rw [b, List.getElem?_map, hx]; rfl, e.symm⟩
theorem nf_ok (hP : P.Ok) (hH : InjR 4 H) (ch : WChain) (N f) : NullifierOnlySpend P H ch N f := by
  intro W l x hx i p hp e
  have B := W.1.base hP hH
  obtain ⟨j, hj, a, ha, g, rfl⟩ := (B.pairs x hx).get hp
  cases a with
  | spend N' θ =>
    have : N'.mk' H = N.mk' H := e.elim (fun e => ((Full.nf_inj hH).1 e).1) fun e => ((Full.nf_inj hH).1 e).1
    rw [← W.mk_inj hP hH (B.spent_made hP hH (mem_spent.2 ⟨x, hx, mem_Yins.2 ⟨j, hj,
      Cell.mem_ins.2 ⟨θ, ha⟩⟩⟩)) ((B.leaf_iff hH).1 l) this]
    exact ⟨θ, g⟩
  | out => simp [Act.pair, Act.tri, Tri.cm, Full.nf, hH.eq] at e
theorem AtAnchor.made (hP : P.Ok) (hH : InjR 4 H) (W : WitV P H ch) {ℓ Y} (A : AtAnchor P H ch ℓ Y) {N}
    (m : N ∈ Y.ins) : N.tri H ∈ made H ch := by
  obtain ⟨j, hj, m⟩ := mem_Yins.1 m
  have v := A.2.2 j hj
  rw [← List.map_fst_zip v.2.2.2.2.2.2.1.1.ge] at m
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 m
  obtain ⟨⟨_, X, a, b⟩, _⟩ := (birth_order hP hH ch ℓ _ _ W A.1 rfl v).2 s hs
  exact mem_made.2 ⟨_, a, b⟩
theorem outs_makes {Y : WForm} {t} (m : t ∈ Y.outs H) : t ∈ Y.makes H := List.mem_append_left _ m
theorem meets_cases (hH : InjR 4 H) {X Y : WForm} (a : PairsOk H X) (b : PairsOk H Y)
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
theorem no_preemption (hP : P.Ok) (hH : InjR 4 H) (ch : WChain) (ℓ Y) : NoPreemption P H ch ℓ Y := by
  intro W A x hx m
  have s : SamePsi H x.2 Y → (∃ N ∈ Y.ins, N ∈ x.2.ins) ∨ (Y.eff.id ≠ 0 ∧ x.2.eff.id = Y.eff.id) := fun s => by
    rcases (ring_sharing hP hH _ _ _ _ (W.1.ring hx) A.2 (.inl s)).2 with ⟨N, m, N', m', e⟩ | ⟨a, e⟩
    · exact .inl ⟨N', m', (Full.cm_inj hH).1 e ▸ m⟩
    · exact .inr ⟨e ▸ a, e⟩
  rcases m with m | m
  · rcases meets_cases hH ((W.1.ring hx).pairs hP) (A.2.pairs hP) m with ⟨N, n, f, m⟩ | m
    · exact .inl ⟨N, n, W.shown_nf hP hH (A.made hP hH W.1 n) hx m⟩
    · exact s m
  · exact s m
end
end PrunedLedger
