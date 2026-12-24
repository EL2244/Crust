import Vrf.Hash.Bias.Picked
import Vrf.Hash.Bias.Witness.Page
import Vrf.Hash.Bias.Witness.Main
/-! # Pins and figures where accounts pick names of 32 bytes -/
noncomputable section
namespace Vrf.Hash.Bias.Witness
open Classical Common Quantum Quantum.Textbook Vrf.Core
/-- A verifier that returns the key, on inputs that hold a name and a beacon. -/
@[reducible] def echoName : Verifier Unit fun _ => Bool := ⟨Fin 2, Node × Node, Fin 2, Unit, fun pk _ _ => pure (some pk)⟩
/-- A name has the key of its first entry, and none if it has no entry. For each name n, an input counts under the key
registered with n, and not at all under another name. -/
def Entered : Prop := (∀ n n' : Node, n ≠ n' → keyOf ![(n, 0), (n', 1), (n, 2)] n = some 0 ∧
    keyOf ![(n, 0), (n', 1), (n, 2)] n' = some 1 ∧ keyOf ![(n, 0)] n' = none) ∧
  ∀ n : Node, enrolled echoName (·.1) (·.2) 1 1 1 (fun f w => w = [(((f.1 0).1, f.2 0), 1)])
      (.ask (.inr fun _ => (n, 1)) fun u => .ret fun _ => ((n, u 0), ())) = 1 ∧
    ∀ n', n ≠ n' → enrolled echoName (·.1) (·.2) 1 1 1 (fun _ w => w ≠ [])
      (.ask (.inr fun _ => (n, 1)) fun u => .ret fun _ => ((n', u 0), ())) = 0
/-- With two names, two beacons and two claims, each claim counts under the key of its own name and under either beacon. -/
def Each : Prop := ∀ n n' : Node, n ≠ n' → enrolled echoName (·.1) (·.2) 2 2 2
    (fun f w => w = [(((f.1 0).1, f.2 1), 1), (((f.1 1).1, f.2 0), 0)])
    (.ask (.inr ![(n, 1), (n', 0)]) fun u => .ret ![((n, u 1), ()), ((n', u 0), ())]) = 1
/-- The bounds hold for each scheme of the class. -/
def InClass : Prop := ∀ (X Y Key In Proof : Type) [Fintype Y] [Nonempty Y] [Fintype In]
  (verify : Key → In → Proof → Program X Y (Option Y)) (P : Paths X Y Key In) (v : ℕ) (γ : ℝ), P.Ok γ →
  (∀ pk i π, P.Checks v (fun _ : Unit => some (pk, i)) ((fun y => (y.map ((), ·)).toList) <$> verify pk i π)) →
  Picked ⟨Key, In, Y, Proof, verify⟩ v (1 / Fintype.card Y + γ)
section
variable {X : Type} (S : Verifier X fun _ => Node) [Fintype S.In] [Fintype S.Out] [Nonempty S.Out]
/-- With up to 2^40 names of 32 bytes, 2^20 beacons and 2^20 claims, the gain is at most 2^-54, or 2^-35 in the root. -/
def FullPicked : Prop := ∀ (a : ℕ) (account beacon : S.In → Node) W (ε : ℝ), a ≤ 2 ^ 40 → 0 ≤ ε →
  (∀ r, pr (unif ((Fin (2 ^ 20) → Node) × (S.In → S.Out))) (fun u => Meets (W (r, u.1)) u.2) ≤ ε) →
  let P := enrolled S account beacon a (2 ^ 20) (2 ^ 20) W
  Large Sum.isLeft (fun A => P A ≤ ε + 1 / 2 ^ 54) fun A => √(P A) ≤ √ε + 1 / 2 ^ 35
end
def PickedAtPage : Prop := ∀ (X Msg : Type) [Fintype Msg],
  (∀ (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape), s.L + s.h + 1 ≤ 2 ^ 21 → FullPicked (ChainTree.scheme e s).toVerifier) ∧
  ∀ (e : Point Table.Key Half Msg ↪ X) (h : ℕ), h ≤ 32 → FullPicked (Table.scheme e h).toVerifier

theorem entered : Entered := by
  refine ⟨fun n n' h => by simp [keyOf, List.ofFn_succ, h], fun n => ⟨?_, fun n' h => ?_⟩⟩ <;> rw [enrolled, steers]
  · refine (late_first _ _ _ fun u => .ret _).trans (le_antisymm (pr_one ..) (le_pr_bind fun u => (sure fun H => ?_).ge))
    have d : ∃ i, u 0 = u i := ⟨0, rfl⟩
    have k : keyOf (fun _ : Fin 1 => (n, (1 : Fin 2))) n = some 1 := by simp [keyOf]
    simp only [Prog.ret_seq, accepted, if_pos d, k, Option.elim]
    exact congrArg PMF.pure (eq_true ⟨_, rfl, fun _ h => h⟩)
  · refine (late_first _ _ _ fun u => .ret _).trans (le_antisymm (pr_bind_le le_rfl fun u => ?_) (pr_pos ..))
    have k : keyOf (fun _ : Fin 1 => (n, (1 : Fin 2))) n' = none := by simp [keyOf, h]
    simp only [Prog.ret_seq, accepted, k, ite_self, Option.elim]
    show pr (.pure (Holds _ [])) _ ≤ 0
    simp [pr_mean, Holds]
theorem each' : Each := fun n n' h => by
  rw [enrolled, steers]
  refine (late_first _ _ _ fun u => .ret _).trans (le_antisymm (pr_one ..) (le_pr_bind fun u => (sure fun H => ?_).ge))
  have d (j : Fin 2) : ∃ i, u j = u i := ⟨j, rfl⟩
  have k : keyOf ![(n, (1 : Fin 2)), (n', 0)] n = some 1 := by simp [keyOf, List.ofFn_succ]
  have k' : keyOf ![(n, (1 : Fin 2)), (n', 0)] n' = some 0 := by simp [keyOf, List.ofFn_succ, h]
  have e : (![((n, u 1), ()), ((n', u 0), ())] : Fin 2 → (Node × Node) × Unit) =
      fun j => ((![n, n'] j, u j.rev), ()) := funext fun j => by fin_cases j <;> rfl
  have c (j : Fin 2) : keyOf ![(n, (1 : Fin 2)), (n', 0)] (![n, n'] j) = some j.rev := by fin_cases j; exacts [k, k']
  simp only [Prog.ret_seq, accepted, e, if_pos (d _), c, Option.elim]
  exact congrArg PMF.pure (eq_true ⟨_, rfl, fun _ h => h⟩)
theorem fullPicked {X : Type} (S : Verifier X fun _ => Node) [Fintype S.In] [Fintype S.Out] [Nonempty S.Out] {v : ℕ}
    (b : Picked S v (3 / 2 ^ 256)) (hv : v ≤ 2 ^ 21) : FullPicked S := by
  have hv : (v : ℝ) ≤ 2 ^ 21 := by exact_mod_cast hv
  have v0 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
  intro a account beacon W ε ha h0 hε
  have k := b Node account beacon a (2 ^ 20) (2 ^ 20) W ε h0 hε
  have ha : (a : ℝ) ≤ 2 ^ 40 := by exact_mod_cast ha
  refine ⟨fun A c => (k.1 A _ c).trans ?_, fun A q d h c hq => (k.2 A q d h c).trans ?_⟩ <;>
    rw [show ((2 ^ 20 : ℕ) : ℝ) = 2 ^ 20 by norm_num, add_assoc _ _ (2 ^ 20 * _)] <;> refine add_le_add_right ?_ _
  · rw [show ((2 ^ 100 : ℕ) : ℝ) = 2 ^ 100 by norm_num]
    calc _ ≤ (2 ^ 100 + 2 ^ 20 * 2 ^ 21 + 2 ^ 40) ^ 2 * (3 / 2 ^ 256 : ℝ) +
          2 ^ 20 * ((2 ^ 100 + 2 ^ 20 * 2 ^ 21 + 2 ^ 40) / 2 ^ 256) := by gcongr
      _ ≤ _ := by norm_num
  · have hq : ((q + h : ℕ) : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hq
    have n : ((q + h : ℕ) : ℝ) + 2 ^ 20 * v + a ≤ 2 ^ 60 + 2 ^ 42 := by linarith
    calc _ ≤ 6 / 2 ^ 38 + 2 ^ 20 * (2 * (2 ^ 60 + 2 ^ 42) / 2 ^ 128 : ℝ) := add_le_add (cubes (by positivity) n) (by gcongr)
      _ ≤ _ := by norm_num
theorem pickedPage : Entered ∧ Each ∧ InClass ∧ PickedAtPage := ⟨entered, each', picked.1, fun X Msg _ =>
  ⟨fun e s h => fullPicked _ (picked.2.1 X Msg e s) h, fun e h k => fullPicked _ (picked.2.2 X Msg e h k) (by omega)⟩⟩
end Vrf.Hash.Bias.Witness
