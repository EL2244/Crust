import Vrf.Symmetric.AesMode.Main
/-! # Witnesses, pins and a broken variant -/
noncomputable section
namespace Vrf.Symmetric.AesMode.Witness
open Classical Common Vrf.Core Setting
open AesSum (transfer_one)
attribute [-instance] instDecidableEqSum

/-- Blocks of 128 bits, hashed keys of 192 bits, and byte strings as inputs. -/
def aes : Setting where
  X := Fin 128 → ZMod 2
  A := Fin 192 → ZMod 2
  A' := Fin 128 → ZMod 2
  Seed := Fin 128 → ZMod 2
  In := Bytes
  xor x := funext fun i => CharTwo.add_self_eq_zero (x i)
  base s b := (s, if b then 1 else 0)
instance : Nonempty Setting := ⟨aes⟩
variable (C : Setting)
/-- One call of each kind, and one listed key. -/
def busy (x : C.In) (a : C.A) : C.Sys.Player (List C.X) := fun pk =>
  .ask (.inl (.inl (.inl a, true, 0))) fun _ => .ask (.inl (.inr (pk, x))) fun _ => .ask (.inr (.act (.inr (x, 0)))) fun _ =>
    .ask (.inr (.output x)) fun _ => .ret [0]
/-- The function with no key added to the output. -/
@[reducible] def bare : System C.Call C.Ans := { C.values with
  output := fun pk x k => do
    let e ← call (R := C.Ans) (.inr (pk, x)); Option.some <$> call (R := C.Ans) (.inl (.inl e.1, true, e.2 + k)) }
/-- It requests one value, hashes the input and inverts the cipher. -/
def peel (x : C.In) : C.Sys.Player (List C.X) := fun pk =>
  .ask (.inr (.output x)) fun v => .ask (.inl (.inr (pk, x))) fun e => .ask (.inl (.inl (.inl e.1, false, v.getD 0))) fun u =>
    .ret [u - e.2]

/-- The premises of the instance hold together, and its bound is below 1 at the largest q. -/
def Met : Prop := Fintype.card aes.X = 2 ^ 128 ∧ Fintype.card aes.A = 2 ^ 192 ∧ aes.Budget (busy aes [] fun _ => 0) 1 1 1 1 1 ∧
  (2.04 * 2 ^ 120 / 2 ^ 128 + (2 ^ 120) ^ 3 / 2 ^ 386 : ℝ) < 1 / 100
/-- Each count of the budget is needed for this attacker. -/
def Counts : Prop := ∀ (C : Setting) x a u h n g m, C.Budget (busy C x a) u h n g m ↔ 1 ≤ u ∧ 1 ≤ h ∧ 1 ≤ n ∧ 1 ≤ g ∧ 1 ≤ m
/-- The verdict: a listed key counts, a guess before the request counts if it is the value, and a guess after it does not. -/
def Verdicts : Prop := ∀ (C : Setting) g E pk k w x y r,
  fixed (tables g E) (C.lists w (pk, k, [])) = .pure (k ∈ w) ∧
  fixed (tables g E) (C.lists w (pk, k, [⟨.output x, r⟩, ⟨.act (.inr (x, y)), ()⟩])) =
    .pure (k ∈ w ∨ E (.inl (g (pk, x)).1) ((g (pk, x)).2 + k) + k = y) ∧
  fixed (tables g E) (C.lists w (pk, k, [⟨.act (.inr (x, y)), ()⟩, ⟨.output x, r⟩])) = .pure (k ∈ w)
/-- One listed key wins with chance at least 1/N, so the term in m is tight up to its denominator. -/
def Lucky : Prop := ∀ C : Setting, 1 / (Fintype.card C.X : ℝ) ≤ C.Sys.chance C.world C.lists fun _ => .ret [0]
/-- With no key added to the output, three calls give the key. -/
def Broken : Prop := ∀ (C : Setting) x, C.Budget (peel C x) 1 1 1 0 1 ∧
  (bare C).guessing.chance C.world (fun w s => pure (s.2.1 ∈ w)) (peel C x) = 1

set_option exponentiation.threshold 400 in
theorem witnesses : Met ∧ Counts ∧ Verdicts ∧ Lucky ∧ Broken := by
  have counts : Counts := fun C x a u h n g m =>
    have pk : C.PK := (Classical.arbitrary _, 0, 0)
    ⟨fun b => ⟨(b.cipher pk).1, ((b.hash pk).2 0).1, ((((b.ask pk).2 0).2 (a, 0)).2 ()).1, (((b.guess pk).2 0).2 (a, 0)).1,
        b.list pk 0 (a, 0) () none⟩,
      fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨fun _ => by simp [busy, Law.Calls, ciphers, h₁], fun _ => by simp [busy, Law.Calls, hashes, h₂],
        fun _ => by simp [busy, Law.Calls, requests, h₃], fun _ => by simp [busy, Law.Calls, guesses, h₄], fun _ _ _ _ _ => h₅⟩⟩
  refine ⟨⟨(by simp : Fintype.card (Fin 128 → ZMod 2) = _), (by simp : Fintype.card (Fin 192 → ZMod 2) = _), (counts ..).2 (by simp), by norm_num⟩, counts, fun C g E pk k w x y r => ⟨?_, ?_, ?_⟩,
    fun C => ?_, fun C x => ⟨⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ _ _ => le_rfl⟩, ?_⟩⟩
  · exact congrArg PMF.pure (by simp)
  · exact congrArg PMF.pure (by simp [System.Fresh, System.Opened, tables, AesSum.both, Core.both])
  · refine congrArg PMF.pure (propext ⟨fun h => h.elim id fun h => h.elim (fun h => (h.1.2 r List.mem_cons_self).elim)
      (by simp), .inl⟩)
  · have := transfer_one (unif (C.Key → Equiv.Perm C.X)) (fun π x => Core.both (π x.1) x.2) (fun _ : C.PK × C.In => unif (C.A × C.X))
      (sample (unif C.X)) (fun k => ind (k = 0)) ((C.Sys.game C.lists).run (fun _ => .ret [0]) ()) ind 0 fun E g => by
        rw [AesSum.fixed_sample, add_zero]
        refine le_trans (mean_mono _ fun k _ => ?_) (mean_bind _ _ _).ge
        refine le_trans (le_mean _ fun s _ => ?_) (mean_bind _ _ _).ge
        exact le_trans (ind_mono fun h => .inl (List.mem_singleton.2 h)) (mean_pure _ ind).ge
    rw [Env.law_sample, mean_ind_eq, unif_apply, add_zero, mean_ind_true] at this
    exact le_trans (by simp) (ENNReal.toReal_mono (PMF.apply_ne_top _ _) this)
  · simp [peel, Law.Calls, ciphers]
  · simp [peel, Law.Calls, hashes]
  · simp [peel, Law.Calls, requests]
  · simp [peel, Law.Calls, guesses]
  · refine le_antisymm (Env.pr_le_one _ _) ?_
    have := transfer_one (unif (C.Key → Equiv.Perm C.X)) (fun π x => Core.both (π x.1) x.2) (fun _ : C.PK × C.In => unif (C.A × C.X))
      (pure ()) (fun _ => 1) (((bare C).guessing.game fun w s => pure (s.2.1 ∈ w)).run (peel C x) ()) ind 0 fun E g => by
        rw [mean_const, add_zero]
        refine le_trans (le_mean _ fun k _ => ?_) (mean_bind _ _ _).ge
        refine le_trans (le_mean _ fun s _ => ?_) (mean_bind _ _ _).ge
        refine le_trans (ind_pos ?_).ge (mean_pure _ ind).ge
        simp [AesSum.both, Core.both]
    rw [mean_const, add_zero, mean_ind_true] at this
    exact le_trans (by simp) (ENNReal.toReal_mono (PMF.apply_ne_top _ _) this)
end Vrf.Symmetric.AesMode.Witness
