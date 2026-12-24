import Validator.ValidatorProofs.Glue
/-! The state less the report steps as V does. -/
set_option linter.deprecated false
namespace ByteValidator
variable {X : Type} {M : Mods X} {c : Cfg} {nf : Nets X} {g : Log}
theorem opt_ok {α : Type} {x : Except String α} {a} : x.toOption = some a ↔ x = .ok a := by cases x <;> simp [Except.toOption]
theorem core_step (v : VS) (b) : (v.step M c nf g b).toOption.map VS.core = v.core.step M c nf g b := by
  by_cases f : fits c nf v.s.len b
  · ext u
    simp only [CS.step, VS.core, f, bind, pure, Option.bind_eq_some_iff, Option.map_eq_some_iff, test_ok, exists_const, true_and, opt_ok, Option.some.injEq]
    simp only [VS.step, bind_ok, orE_ok, pure_ok, test_ok, List.append_nil, List.length_append]
    constructor
    · rintro ⟨_, ⟨r, a, x, y, m, d, p, e, z, n, rfl⟩, rfl⟩
      exact ⟨_, ⟨r, a, x, y, m, d, p, e, z, by omega, rfl⟩, (), test_ok.2 n, by simp only [List.length_append]⟩
    · rintro ⟨_, ⟨r, a, x, y, m, d, p, e, z, -, rfl⟩, _, n, rfl⟩
      exact ⟨_, ⟨r, a, x, y, m, d, p, e, z, test_ok.1 n, rfl⟩, by simp only [List.length_append]⟩
  · rw [VS.fits M c nf g f, CS.step, show test (fits c nf v.core.s.len b) = none from if_neg f]; rfl
theorem after_core (r bs) : (after M c nf g r bs).map VS.core = if nf.ok M c r then (CS.init c g).bind (bs.foldlM (CS.step M c nf g)) else none := by
  induction bs using List.reverseRecOn with
  | nil => rw [after_nil, VS.init, CS.init]; split; (cases LS.init c g <;> rfl); rfl
  | append_singleton bs b ih =>
    rw [after_snoc, Option.map_bind, show (Option.map VS.core ∘ fun v => (v.step M c nf g b).toOption) = (CS.step M c nf g · b) ∘ VS.core from funext (core_step · b), ← Option.bind_map, ih]
    split; (simp only [List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure, Option.bind_assoc]; rfl); rfl
end ByteValidator
