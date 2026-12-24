import Validator.ValidatorProofs.SetUpTest
import Validator.ValidatorProofs.CoreStep
import Validator.ValidatorProofs.SubsidyCap
/-! Always. -/
set_option linter.deprecated false
namespace ByteValidator
attribute [local irreducible] H hc zid in
theorem more_stop {c net ru g s s' m b k m'} (h : more c net ru g s s' m b k = .ok m') (e : s.len + 1 = c.stop) : sub b 132 32 = zero 32 := by
  unfold more at h
  dsimp only at h
  iterate 13 obtain ⟨_, -, h⟩ := bind_ok.1 h
  split at h; swap; cases h
  split at h; swap; cases h
  iterate 2 obtain ⟨_, -, h⟩ := bind_ok.1 h
  obtain ⟨_, h, -⟩ := bind_ok.1 h
  obtain ⟨_, -, x⟩ := Option.map_eq_some_iff.1 (of_decide_eq_true (by_contra fun n => nomatch (if_neg n).symm.trans h)).symm
  exact x.symm.trans (if_pos e)
theorem after_len {X M c} {nf : Nets X} {g r bs v} (h : after M c nf g r bs = some v) : v.s.len = bs.length := by
  obtain ⟨_, a, b⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, d, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 a).2
  obtain ⟨_, t, -⟩ := run_got (opt_ok.1 b)
  obtain ⟨-, _, -, n, I, -⟩ := ExecLedger.all_ok (Option.bind_eq_some_iff.2 ⟨_, d, t⟩)
  exact I.len.trans n
theorem always : Always theU := fun c _ _ _ bs _ e => by
  obtain ⟨_, R, x, y, rfl⟩ := run_in e
  obtain ⟨-, _, _, t, n, -⟩ := run_ok y
  obtain ⟨⟨-, z⟩, ⟨-, a, d⟩, -⟩ := roomy_ok x
  simp only [Raws.sane, Bool.and_eq_true, decide_eq_true_eq] at z
  refine ⟨n.imp_right (.imp (List.length_map _).trans_le (List.length_map _).trans_le), (ledgerV_always t).imp fun ch u => ⟨u.1, ⟨a, u.2.1, ?_⟩, u.2.2⟩⟩
  obtain ⟨p, p1, m1, m2, m3, m4⟩ := money _ _ _ _ _ _ a z.1.1.1 d t ch u.1
  refine ⟨p, p1, m1, m2, m3, fun l w k => ?_, m4⟩
  obtain ⟨bs, rfl⟩ := List.getLast?_eq_some_iff.1 k
  obtain ⟨-, _, i, j, -⟩ := ExecLedger.all_ok t
  cases i.symm.trans u.1
  obtain ⟨_, y, -⟩ := Option.map_eq_some_iff.1 y
  simp only [after_snoc, Option.bind_eq_some_iff, opt_ok, VS.step, bind_ok] at y
  obtain ⟨_, y, _, -, -, -, _, h, -⟩ := y
  exact more_stop h (by rw [after_len y, ← l, j, List.length_append]; rfl)
end ByteValidator
