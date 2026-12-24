import NodeStrings.Proofs.StringShape
import NodeStrings.Proofs.BlockCoins
import Validator.ValidatorProofs.CoreStep
import Validator.ValidatorProofs.SubsidyCap
/-! The strings follow V. -/
set_option linter.deprecated false
namespace ByteValidator.NodeStrings
open ExecLedger LedgerBytes
variable {X : Type} {M : Mods X} {c : Cfg} {nf : Nets X} {g : Log} {bs L : List Str} {v u : CS} {ch : Chain}
theorem file1_iff : ∀ (l : List Slot) {S S'}, l.foldlM (file1 c) S = some S' → ∀ z, z ∈ S' ↔ z ∈ S ∨ z ∈ l.map fun b => (c.era b.t, b.filed c)
  | [], _, _, h, _ => by cases h; simp
  | b :: l, _, _, h, z => by
    obtain ⟨_, a, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨-, ⟨⟩⟩ := Option.ite_none_left_eq_some.1 a
    rw [file1_iff l h, Std.ExtHashSet.mem_insert, beq_iff_eq, List.map_cons, List.mem_cons, eq_comm]; tauto
theorem slots_eq (ok : c.Ok) {f : Form} (h : f.Ok c) : (f.slots c).map (fun b => (c.era b.t, b.filed c)) = (f.filed c).map (c.era f.t, some ·) := by
  have l := h.len.2.2
  simp only [Form.slots, Form.filed, Slot.filed, List.map_map]
  rcases era_window ok h.time.1 h.time.2.1 with e | e
  · have : f.n ≤ f.nf.length := by split at l <;> omega
    exact List.ext_getElem (by simp [e, this]) fun i a _ => by simp at a; simp [e]
  · rw [if_pos e.1] at l
    exact List.ext_getElem (by simp [e.2]; omega) fun i a _ => by simp at a; simp [e.2]
theorem prune_iff {t S} (h : ∀ z ∈ S, live c t z.1) (z) : z ∈ prune c (t + 1) S ↔ live c (t + 1) z.1 ∧ z ∈ S := by
  unfold prune; split
  · rw [Std.ExtHashSet.mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨by simpa using b, a⟩, fun ⟨a, b⟩ => ⟨b, by simpa using a⟩⟩
  · refine (and_iff_right_of_imp fun m => decide_eq_true (lt_of_le_of_ne (Nat.succ_le_of_lt (of_decide_eq_true (h z m))) fun e => ‹¬_› ?_)).symm
    rw [show t + 1 + 1 = _ from e, Nat.add_assoc, Nat.mul_add_mod_self_right]
theorem drain : ∀ {l : List Form}, (∀ f ∈ l, f.Ok c) → -(l.map fun x => x.vbal + (x.fee : ℤ)).sum ≤ 2 ^ 51 * acts l
  | [], _ => le_rfl
  | f :: _, h => by have := drain fun x m => h x (.tail _ m); have := (h f (.head _)).nums; simp only [acts, List.map_cons, List.sum_cons] at *; omega
theorem flat_len {w} {l : List Str} (h : ∀ x ∈ l, x.length = w) : l.flatten.length = w * l.length := by
  rw [List.length_flatten, List.map_congr_left h]; simp [mul_comm]
theorem nums_len : (nums v).length = 4 := rfl
theorem rest_ok {n} (l : n < 2 ^ 32) (f : v.s.fr.length = 25 ∧ ∀ x ∈ v.s.fr, x.length = 64) (h : v.m.hh.length = 32) {a T} (e : v.s.anc = a :: T)
    (w : a.1.length = 64 ∧ a.2.length = 40) : ∃ d, rest n v = [ev 6 n d, ev 4 n (a.2 ++ a.1)] ∧ (ev 6 n d).length = 1765 ∧ ∀ e ∈ rest n v,
      ht e ≤ n ∧ e ≠ [] ∧ tag e < 7 ∧ (tag e < 5 → e.length < [38, 79, 93, 44, 110][(tag e).1]!) := by
  refine ⟨_, by rw [rest, e]; rfl, ?_, by simp [rest, e, ht_ev l, w]; simp [ev]⟩
  simp only [len_ev, List.length_append, flat_len f.2, flat_len (List.forall_mem_map.2 fun x _ => le_len 32 x), List.length_map, nums_len]; omega
theorem Mv.ok {n A N P C i o} (m : Mv n A N P C i o) : (∀ a, a ≠ 2 ∧ a ≠ 3 → sel a A = []) ∧ ∀ e ∈ A,
    ht e ≤ n ∧ e ≠ [] ∧ tag e < 7 ∧ (tag e < 5 → e.length < [38, 79, 93, 44, 110][(tag e).1]!) :=
  ⟨fun _ h => sel_no fun e x y => (m.s e x).2.elim (h.1 <| y ▸ ·.1) (h.2 <| y ▸ ·.1), fun e x => ⟨(m.s e x).1.le, by
    rcases (m.s e x).2 with h | h <;> exact ⟨by rintro rfl; exact absurd h.1 (by decide), by rw [h.1]; exact ⟨by decide, fun _ => h.2⟩⟩⟩⟩
theorem rep_boot (T : Tidy c nf) (h : boot c g = some (v, L)) : Rep c nf g [] v L ⟨0, [], [], [], []⟩ := by
  obtain ⟨_, h1, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
  clear h
  obtain ⟨s, h, rfl⟩ := Option.map_eq_some_iff.1 h1
  clear h1
  have led : ledgerV c nf.net g [] = some (s, []) := by rw [ledgerV, h]; rfl
  simp only [LS.init, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, test_eq, exists_const] at h
  obtain ⟨ok, fs, hf, rfl⟩ := h
  have fr : ∀ x ∈ (List.range' 15 25).map emp, x.length = 64 := List.forall_mem_map.2 fun _ _ => emp_len _
  have w : (emp 40).length = 64 ∧ (zf 40 c.pid).length = 40 := ⟨emp_len _, by simp [zf, zero, ok.pid]⟩
  generalize hv : CS.mk .. = v
  obtain ⟨d, r1, r2, r3⟩ := rest_ok (v := v) (n := 0) (by decide) (hv ▸ ⟨rfl, fr⟩) (hv ▸ rfl) (by rw [← hv]) w
  have := T.life
  refine ⟨⟨rfl, _, by rw [← hv]; exact led⟩, ⟨by decide, List.prefix_rfl⟩, r3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try rw [r1]) <;> subst hv
  exacts [rfl, rfl, nofun, ⟨⟨rfl, rfl, .nil⟩, .nil, rfl, rfl⟩, by simp [sel, ht_ev, w, List.take_of_length_le, Nat.succ_le_iff, this],
    ⟨by rw [hf]; rfl, Nat.zero_le _⟩, ⟨rfl, List.forall_mem_singleton.2 r2⟩, ⟨by simp [named], [], rfl⟩, ⟨fr, List.forall_mem_singleton.2 w, rfl, le_rfl⟩,
    ⟨by simp, rfl, by simp⟩]
theorem grow_wf {b t fr an r} (h : grow c g b t fr an = some r) (f : ∀ x ∈ fr, x.length = 64) (a : an.1.length = 64 ∧ an.2.length = 40) :
    (∀ x ∈ r.1, x.length = 64) ∧ r.2.1.length = 64 ∧ r.2.2.length = 40 := by
  rw [grow] at h
  split at h
  · cases h; exact ⟨f, a⟩
  obtain ⟨_, e, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
  refine and_left_comm.1 (and_assoc.1 ⟨rise_wf _ _ _ _ ?_ f, fold_len (fun _ _ _ => zc_len) _ e a.2⟩)
  rw [List.getD_eq_getElem?_getD]
  cases x : (ups ..)[0]?
  exacts [by rw [Option.getD_none, empT_get (by decide)]; exact emp_len _, up_len _ _ _ _ _ (List.mem_of_getElem? x)]
theorem shut_ok {fd l : List Str} {t a a' n} (h : shut c g (fd :: l.map ([·])) t a = some a') (N : l.length + fd.length < 2 ^ 64) :
    let A := a'[a.size]?.toList.map fun F => ev 5 n (F.fw ++ (le 8 F.N ++ F.recs.getLast!))
    A.foldrM (fileD g) a = some a' ∧ 2 ^ 14 * sz A + (if (t + 1) % c.E = 0 then 0 else l.length + fd.length) + 2 ^ 22 * a.size ≤ 2 ^ 22 * a'.size + (l.length + fd.length) := by
  rw [shut] at h
  split at h
  · obtain ⟨F', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    clear h
    obtain ⟨F, b, h⟩ := Option.bind_eq_some_iff.1 h1
    clear h1
    obtain ⟨_, p, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨w, q, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨x1, x2, x3⟩ := add_eq h
    have lw := zf2_len q (zc_len p); have lr := not_not.1 (Option.ite_none_left_eq_some.1 h).1
    generalize hk : List.mergeSort _ _ = k at *
    have lk : k.length = l.length + fd.length := by simp [← hk, Function.comp_def]
    have := rec_le (c.era t) k
    generalize record .. = r at *
    simp only [Array.getElem?_push_size, Option.toList, List.map, x1, x2, x3, List.getLast!_eq_getLast?_getD, List.getLast?_concat, Option.getD_some]
    refine ⟨?_, by simp [sz, (‹_ ∧ _›).1]; omega⟩
    simp only [List.foldrM_cons, List.foldrM_nil, pure_bind, fileD, dat_ev, sub, show 48 = 40 + 8 from rfl, ← List.drop_drop, List.drop_left' lw, List.take_left' lw,
      List.drop_left' (le_len ..), List.take_left' (le_len ..), val_le, Nat.mod_eq_of_lt (show k.length < 256 ^ 8 by omega), push, b, Option.bind_some, h, Option.map_some]
  · cases h; simp [sz]; split <;> omega
end ByteValidator.NodeStrings
