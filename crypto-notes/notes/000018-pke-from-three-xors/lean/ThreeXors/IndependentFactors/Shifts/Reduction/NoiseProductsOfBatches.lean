import ThreeXors.IndependentFactors.Shifts.Reduction.ForestAndNormalForms

/-! # The noise products of the batches (Lemma 26.25)

Each pair of a batch and a type has a noise product of its own (`plane_inj`), in which the bins of the batch have
different names (`name_injective`). The file also shows that the value of a vertex is blind to its window
(`ev_sym_mem`). -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

theorem IsStage.le_L₀ {T : Setting} {h : Fam T.R} {e : ℕ} (s : IsStage h e) : e ≤ T.L₀ := by
  cases h with
  | inp => exact s.trans_le (Nat.zero_le _)
  | gate => exact s.2.1.trans (Nat.le_add_right ..)
  | tree => exact s.2.1
  | item => exact s.elim

namespace Ledger
variable (S : Ledger) (k : S.FKey)

/-- The value of a vertex is blind to its window. -/
theorem ev_sym_mem (ν : Node S.toSetting) : S.ev k (S.sym ν) ∈ Bl (S.win ν) := by
  unfold sym
  split_ifs with h
  · rw [ev, eval_X]
    exact S.F.valid_value k (⟨ν.1, h⟩, ν.2)
  · exact map_zero (S.ev k) ▸ zero_mem _

/-- The value of any expansion of a vertex is blind to the window of the vertex. -/
theorem ev_ex_mem (ν : Node S.toSetting) (d : ℕ) : S.ev k (S.ex ν d) ∈ Bl (S.win ν) := by
  unfold ex
  split_ifs with h
  exacts [Symbols.eval_mem_Bl (S.F.valid_value k) (S.F.expand_mem (⟨ν.1, h⟩, ν.2) d), map_zero (S.ev k) ▸ zero_mem _]

end Ledger

namespace Engine
variable {S : Engine} {u u' : S.Us} {ty ty' : S.Ty}

/-- The noise product of a batch and a type belongs to the noise design. -/
theorem isPlane_plane (u : S.Us) (ty) : S.IsPlane (S.plane u.1 ty) :=
  ⟨⟨u.2.stage.le_L₀.trans S.good.graded.L₀_eq.ge, u.2.pass, S.good.named.kind_lt .., u.2.id⟩, u.2.stage⟩

/-- The name of a valid bin is a name of its noise product. -/
theorem isName_name (ty) {y} (hy : S.IsTg u.1 y) : S.A.IsName (S.name u.1 ty y) := by
  refine ⟨(isPlane_plane u ty).1, ?_, S.good.named.pay_lt _⟩
  obtain ⟨Y | x, π⟩ := y
  exacts [⟨hy.car.1, hy.car.2.1⟩, ⟨hy.car.1, fun _ => hy.car.2.2.1.2⟩]

/-- Different batches and types have different noise products. -/
theorem plane_inj (e : S.plane u.1 ty = S.plane u'.1 ty') : u = u' ∧ ty = ty' := by
  obtain ⟨⟨h, l, i, σ, n, k⟩, hu⟩ := u
  obtain ⟨⟨h', l', i', σ', n', k'⟩, hu'⟩ := u'
  simp only [Ledger.plane, Plane.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, kind, rfl⟩ := e
  cases S.good.named.kind h i hu.pass (x₁ := (k, ty)) hu.kind (x₂ := (k', ty')) hu'.kind kind
  exact ⟨rfl, rfl⟩

/-- An unknown of a batch is determined by its index. -/
theorem unknown_eq_of_index {π π'} (h : S.IsPay u.1.chain u.1.level u.1.pass π)
    (h' : S.IsPay u.1.chain u.1.level u.1.pass π') (e : S.nm.pay π = S.nm.pay π') : π = π' :=
  have le := u.2.pass.trans (Nat.le_succ _)
  S.good.named.pay ⟨_, _, _, le, u.2.stage, h⟩ ⟨_, _, _, le, u.2.stage, h'⟩ e

/-- Different bins of a batch have different names. -/
theorem name_injective (u : S.Us) (ty) : Function.Injective fun y : S.Tgs u => S.name u.1 ty y.1 := fun y y' e =>
  Subtype.ext (Prod.ext (congrArg Name.x e) (unknown_eq_of_index y.2.pay y'.2.pay (congrArg Name.j e)))

end Engine

end Pke.IndependentFactors.Shift
