import NodeStrings.Proofs.OneBlock
import NodeStrings.Proofs.StateView
import NodeStrings.Proofs.ProofDuties
import NodeStrings.LateClaim.ReplayDraw
import Validator.ValidatorProofs.SetUpTest
/-! The node answers as V does. -/
set_option linter.deprecated false
namespace ByteValidator.NodeStrings
open ExecLedger LedgerBytes
variable {X : Type} {M : Mods X} {c : Cfg} {nf : Nets X} {g : Log} {bs L : List Str} {v u : CS} {ch : Chain}
theorem acc (Z) : ∀ (l : List Str) v A, l.foldlM (step M c nf g) (v, A ++ Z) = (l.foldlM (step M c nf g) (v, A)).map fun z => (z.1, z.2 ++ Z)
  | [], _, _ => rfl
  | b :: l, v, A => by
    simp only [List.foldlM_cons, step]
    cases v.step M c nf g b; rfl
    simp only [Option.map_some, ← List.append_assoc]; exact acc Z l _ _
theorem rep_run (T : Tidy c nf) : ∀ (l : List Str) {bs v L ch u L'}, Rep c nf g bs v L ch → l.foldlM (step M c nf g) (v, L) = some (u, L') →
    ∃ ch' A, Rep c nf g (bs ++ l) u (A ++ L) ch' ∧ L' = A ++ L ∧ (∀ e ∈ A, bs.length < ht e) ∧ Bal A (held L)
  | [], _, _, _, _, _, _, R, h => by cases h; exact ⟨_, [], by simpa using R, rfl, nofun, .rfl⟩
  | b :: l, _, _, _, _, _, _, R, h => by
    obtain ⟨⟨_, _⟩, a, h⟩ := Option.bind_eq_some_iff.1 (List.foldlM_cons.symm.trans h)
    obtain ⟨_, A, R, rfl, x, y⟩ := rep_step T R a
    obtain ⟨_, B, R, rfl, x', y'⟩ := rep_run T l R h
    exact ⟨_, B ++ A, by simpa using R, by simp, List.forall_mem_append.2 ⟨fun e m => by have := x' e m; simp at this; omega, x⟩, y.app (held_app ▸ y')⟩
theorem trace_app (l) : trace M c nf g (bs ++ l) = (trace M c nf g bs).bind (l.foldlM (step M c nf g)) := by
  simp only [trace, Option.bind_assoc]; exact congrArg _ (funext fun _ => List.foldlM_append)
theorem split (T : Tidy c nf) (h : trace M c nf g bs = some (v, L)) {n} (l : n ≤ bs.length) : ∃ v0 A B ch c0, trace M c nf g (bs.take n) = some (v0, B) ∧ L = A ++ B ∧
    (∀ e ∈ B, ht e ≤ n) ∧ Rep c nf g bs v (A ++ B) ch ∧ Rep c nf g (bs.take n) v0 B c0 ∧ (∀ e ∈ A, n < ht e) ∧ Bal A (held B) := by
  rw [← List.take_append_drop n bs, trace_app] at h
  obtain ⟨⟨v0, B⟩, a, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨_, _⟩, b, d⟩ := Option.bind_eq_some_iff.1 a
  obtain ⟨_, _, R0, rfl, -⟩ := rep_run T _ (rep_boot T b) d
  obtain ⟨_, A, R, e, x⟩ := rep_run T _ R0 h
  have := R0.all
  rw [List.nil_append, List.length_take_of_le l] at this x
  exact ⟨_, A, _, _, _, a, e, fun e m => (this e m).1, by simpa using R, R0, x⟩
theorem trace_core : (trace M c nf g bs).map (·.1) = (CS.init c g).bind (bs.foldlM (CS.step M c nf g)) := by
  induction bs using List.reverseRecOn with
  | nil => rw [trace, boot]; cases CS.init c g <;> rfl
  | append_singleton bs b ih =>
    simp only [trace_app, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure, Option.bind_eq_bind, ← Option.bind_assoc]
    rw [← ih]; cases trace M c nf g bs; rfl
    simp [step, Function.comp_def]
variable {fl : List ByteArray} {r : Coin} {δ : ℕ} {y : Ghost} {s : List Str}
theorem run_iff : theN.run c fl r g bs ≠ none ↔ loads c g fl r ∧ trace theM c (Raws.of fl).load g bs ≠ none := by
  have := after_core (M := theM) (c := c) (nf := (Raws.of fl).load) (g := g) r bs
  rw [← trace_core] at this
  show ((Raws.of fl).check c g).bind (fun D => ((after theM c (Raws.of fl).load g r bs).map (·.R)).map (·.wider D)) ≠ none ↔ _
  rw [loads]
  generalize after .. = a, trace .. = t, Nets.ok .. = o at *
  cases Raws.check .. <;> cases a <;> cases t <;> cases o <;> simp at this ⊢
theorem tidy (h : loads c g fl r) : Tidy c (Raws.of fl).load := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 h).1
  obtain ⟨⟨-, a⟩, ⟨-, b, -⟩, -⟩ := roomy_ok h
  simp only [Raws.sane, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at a
  refine ⟨b.1.2.2.1, fun i => ?_⟩
  · obtain ⟨k, m, e⟩ := List.mem_map.1 (show _ ∈ ((Raws.of fl).b0 :: _).map Br0.files from kit_mem (nf := (Raws.of fl).load) i)
    obtain ⟨⟨⟨p, -⟩, q⟩, -⟩ := a.2 k m
    rw [← e]
    show k.rules.toArray[4]! < _ ∧ k.rules.toArray[7]! ≤ _
    simp only [List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD] at p ⊢
    exact ⟨by cases x : k.rules[4]?; exacts [by decide, q _ (List.mem_of_getElem? x)], p.2.2.1⟩
def Holds (g : Log) (δ : ℕ) (y : Ghost) (s : List Str) : Prop := (∃ r, loads y.c g y.fl r) ∧ (y.top - δ ≤ y.bs.length ∧ y.bs.length ≤ y.top ∧ y.top < 2 ^ 32) ∧
  ∃ z ∈ trace theM y.c (Raws.of y.fl).load g y.bs, s = save y.c δ y.top y.bs.length z.2
theorem go_eq (h : Holds g δ y s) (k l) : let z := y.next (.go k l); go theM y.c (Raws.of y.fl).load g δ k l s =
    if k ≤ y.bs.length ∧ y.top + k ≤ y.bs.length + δ then (trace theM y.c (Raws.of y.fl).load g z.bs).map (save y.c δ z.top z.bs.length ·.2) else none := by
  obtain ⟨⟨_, T⟩, t, ⟨v, L⟩, e, rfl⟩ := h
  replace T := tidy T
  simp only [save, go, val_le, Nat.mod_eq_of_lt (show y.top < 256 ^ 4 by omega), Nat.mod_eq_of_lt (show y.bs.length < 256 ^ 4 by omega), test, Ghost.next]
  split; swap; rfl
  obtain ⟨_, A, _, _, _, j, rfl, a1, -, R, a2, -⟩ := split T e (Nat.sub_le _ k)
  have n := List.length_take_of_le (Nat.sub_le y.bs.length k)
  obtain ⟨_, A', B, _, _, -, rfl, b1, -, -, b2, -⟩ := split T j (n := y.top - δ) (by omega)
  have w := view_ok T R
  have lo : y.top - δ ≤ y.bs.length - k := by omega
  rw [n] at w
  rw [← List.append_assoc, trim_at (List.forall_mem_append.2 ⟨fun e m => lo.trans_lt (a2 e m), b2⟩) b1, List.append_assoc,
    (low fun e m => a1 e (List.mem_append.2 ((List.mem_append.1 m).imp_right (base_sub e)))).1, (high a2).1, List.nil_append, keep_base lo, held_base, w, trace_app, j, n]
  simp only [bind, pure, Option.bind_some, acc, List.length_append, List.length_map, List.length_zipIdx, n]
  cases List.foldlM (m := Option) ..; rfl
  simp only [Option.map_some, Option.bind_some]
  rw [trim_base (by omega) b1]
theorem one (lt : LaterI) (h : Holds g δ y s ∨ y = ghost [] ∧ s = []) (o r) : let z := y.next o
    (∀ s' ∈ theNode δ y.c y.fl g s (o, r), y.May δ o ∧ Holds g δ z s' ∧ (Firm theN y.c y.fl → loads z.c g z.fl r)) ∧ ∀ bs, bs = z.bs ∨ (∃ b f p, o = .load b f p) →
      y.May δ o → loads z.c g z.fl r → trace theM z.c (Raws.of z.fl).load g bs ≠ none → theNode δ y.c y.fl g s (o, r) ≠ none := by
  have dead : ∀ {c : Cfg} {f}, c.life = 0 → ¬ loads c g f r := fun e x => (tidy x).life.ne' e
  rcases o with ⟨k, l⟩ | ⟨b, f, p⟩ | ⟨c, f⟩
  · rcases h with h | ⟨rfl, rfl⟩; swap; exact ⟨nofun, fun _ _ _ x => (dead rfl x).elim⟩
    refine ⟨fun s' e => ?_, fun _ e m _ t x => t ?_⟩
    · obtain ⟨m, e⟩ := Option.ite_none_right_eq_some.1 ((go_eq h k l).symm.trans e)
      obtain ⟨⟨v, L⟩, e, e'⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨⟨r0, d⟩, t, -⟩ := h
      obtain ⟨_, _, _, _, _, -, -, -, R, -⟩ := split (tidy d) e (Nat.zero_le _)
      refine ⟨m, ⟨⟨r0, d⟩, ?_, _, e, e'.symm⟩, fun F => (run_iff.1 (F r0 r ▸ run_iff.2 ⟨d, e.trans_ne nofun⟩)).1⟩
      have := R.hd.1
      simp only [Ghost.next, List.length_append, List.length_take] at this ⊢; omega
    · obtain rfl := e.resolve_right nofun
      exact Option.map_eq_none_iff.1 (((go_eq h k l).trans (if_pos m)).symm.trans x)
  · have n : val (s.headD []) = y.bs.length := h.elim (fun ⟨_, _, _, _, e⟩ => e ▸ (val_le ..).trans (Nat.mod_eq_of_lt (by omega))) fun ⟨a, b⟩ => a ▸ b ▸ rfl
    simp only [theNode, n]
    refine ⟨fun s' e => ?_, fun _ _ m d _ => (if_pos ⟨m, d⟩).trans_ne nofun⟩
    obtain ⟨⟨m, d⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    rcases h with ⟨⟨_, d0⟩, t, z, x, w⟩ | ⟨rfl, rfl⟩; swap; exact (dead rfl d).elim
    exact ⟨m, ⟨⟨r, d⟩, t, z, (lt y δ b f p g m (Bool.and_eq_true_iff.1 d0).1 (Bool.and_eq_true_iff.1 d).1).trans x, w⟩, fun _ => d⟩
  · have t : trace theM c (Raws.of f).load g [] = boot c g := Option.bind_fun_some _
    refine ⟨fun s' e => ?_, fun _ e _ d x w => x ?_⟩
    · obtain ⟨d, e⟩ := Option.ite_none_right_eq_some.1 e
      obtain ⟨z, e, e'⟩ := Option.map_eq_some_iff.1 e
      exact ⟨trivial, ⟨⟨r, d⟩, ⟨Nat.sub_le .., le_rfl, Nat.two_pow_pos _⟩, z, t.trans e, e'.symm⟩, fun _ => d⟩
    · obtain rfl := e.resolve_right nofun
      exact t.trans (Option.map_eq_none_iff.1 ((if_pos d).symm.trans w))
theorem holds (lt : LaterI) (m : Moves) : ∀ s ∈ theNode.after δ g m, Holds g δ (ghost m) s ∨ m = [] ∧ s = [] := by
  induction m using List.reverseRecOn with
  | nil => rintro _ ⟨⟩; exact .inr ⟨rfl, rfl⟩
  | append_singleton m o ih =>
    intro s e
    obtain ⟨s0, a, b⟩ := Option.bind_eq_some_iff.1 ((LateRecords.after_snoc ..).symm.trans e)
    rw [show ghost (m ++ [o]) = (ghost m).next o.1 from List.foldl_concat ..]
    exact .inl ((one lt ((ih _ a).imp_right (.imp_left (congrArg _))) o.1 o.2).1 s b).2.1
theorem has (lt : LaterI) : HasI := fun δ g m s e n => by
  obtain ⟨⟨r, d⟩, t, ⟨v, L⟩, x, rfl⟩ := (holds lt m s e).resolve_right (n ·.1)
  obtain ⟨_, _, _, _, _, -, rfl, b, R, R0, a, w⟩ := split (tidy d) x t.1
  exact ⟨⟨r, d⟩, tidy d, t, _, _, _, _, _, _, R, R0, a, w, by rw [save, trim_at a b]⟩
theorem replay_of (lt : LaterI) (δ) : Replay theN theNode (cast rfl) δ := fun g m o a F => by
  obtain ⟨s, a⟩ := Option.ne_none_iff_exists'.1 a
  obtain ⟨x, w⟩ := one lt ((holds lt m s a).imp_right (.imp_left (congrArg _))) o.1 o.2
  have f := F m.length
  rw [List.take_length] at f
  rw [LateRecords.after_snoc, a, show ghost (m ++ [o]) = (ghost m).next o.1 from List.foldl_concat ..]
  refine fun bs e => ⟨fun h => ?_, fun h => w bs (e.imp_right And.right) h.1 (run_iff.1 h.2).1 (run_iff.1 h.2).2⟩
  obtain ⟨_, h⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨p, ⟨-, -, _, t, -⟩, q⟩ := x _ h
  refine ⟨p, run_iff.2 ⟨q f, fun z => ?_⟩⟩
  rcases e with rfl | ⟨rfl, -⟩
  · cases z.symm.trans t
  · cases (congrArg (Option.bind · _) z).symm.trans ((trace_app (bs := []) _).symm.trans t)
end ByteValidator.NodeStrings
#print axioms ByteValidator.NodeStrings.replay_of
#print axioms ByteValidator.NodeStrings.kept_of
#print axioms ByteValidator.NodeStrings.has
