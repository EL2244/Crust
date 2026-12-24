import Vrf.Ring.Cipher.MainSound
import Vrf.Ring.Quantum.MainSound
import Vrf.Ring.Quantum.Witness.AnyKey
import Vrf.Ring.Witness.Hashed
/-! # Witnesses, broken schemes and pins for soundness on the code's calls -/
noncomputable section
namespace Vrf.Ring.Sound.Witness
open Common Classical Function Vrf.Ideal Vrf.Qrom Vrf.Ring.Witness Vrf.Ring.Owned.Witness Vrf.Vole Fintype
open scoped ENNReal

/-- **The premises hold together** at the code's parameters, and the bounds follow with the counts as numbers. -/
theorem code_meets (s : ℕ) (X M : Type) [Fintype X] (W₀ : Ideal.World) : ∃ u : (Code.salted s).Outputs (Code.saltedLanes s) X M,
    (((Code.salted s).called _ X M W₀ u).QSound (.random ((Code.salted s).called _ X M W₀ u).ν) fun q d h =>
      soundErr 13 (Core.work q d (h + 181536))) ∧
    (((Code.aes s X M).scheme u W₀).QSound (Setup.Aes.ideal u) fun q d h => aesErr (Core.work q d (h + 1299984))) ∧
    ((Code.aes s X M).told u W₀).Sound (Setup.Aes.ideal u) fun q d h n =>
      let W := Core.work q d (h + (n + 3) * 1209232); aesErr W + W ^ 2 / 2 ^ 256 := by
  obtain ⟨u⟩ := outputs_exist (Code.salted s) (Code.saltedLanes s) X M
  obtain ⟨a, b, c, -⟩ := codeBinds s X M
  obtain ⟨n, k, m⟩ := Code.counts s X M
  refine ⟨u, ?_, ?_, ?_⟩
  · have := (calledSound _ _ X M W₀ u a).1; rw [k, n] at this; exact_mod_cast this
  · have := aesSound _ _ X M W₀ u _ a b c
    simp only [m, n, add_assoc] at this
    convert this using 6; norm_num
  · have := aesSimSound _ _ X M W₀ u _ a b c; rw [m] at this; exact_mod_cast this
/-- At 2^40 queries in 2^40 layers, 2^64 calls and 2^40 simulated proofs the work is below 2^100, where the bounds are below 2^-25. -/
theorem work_at : Core.work (2 ^ 40) (2 ^ 40) (2 ^ 64 + (2 ^ 40 + 3) * 1209232) ≤ 2 ^ 100 := by
  have a : √((2 : ℝ) ^ 64 + (2 ^ 40 + 3) * 1209232) ≤ 2 ^ 33 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  have b : √((2 : ℝ) ^ 40 * 2 ^ 40) ≤ 2 ^ 40 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  unfold Core.work
  exact (pow_le_pow_left₀ (by positivity) (add_le_add a (mul_le_mul_of_nonneg_left b zero_le_two)) 2).trans (by norm_num)
/-- `Binds` says something: it fails if a commitment drops its blocks, if its two inputs are one, or if R or χ repeat a block. -/
theorem binds_needs (s : ℕ) (X M : Type) : let a := Code.aes s X M
    ¬ { a with cut := fun i y => (default, (a.cut i y).2) }.Binds ∧ ¬ { a with leaf := fun σ x _ => a.leaf σ x 0 }.Binds ∧
    ¬ { a with line := fun _ => default }.Binds ∧ ¬ { a with weight := fun _ => default }.Binds := by
  refine ⟨fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩
  · exact absurd (b.commits (⟨0, by decide⟩ : Fin 11) (fun _ => (0 : BitVec 128)) (fun _ => (1 : BitVec 128)) (by dsimp only)).1 (by decide : (0 : BitVec 128) ≠ 1)
  · obtain ⟨f, -, n, e⟩ := b.pair
    exact n _ (e (0 : BitVec 256) ⟨(⟨0, by decide⟩ : Fin 11), 0⟩).symm
  · exact absurd (congrArg Prod.fst (b.line (a₁ := (0, .inr (.inl (0 : Fin 8)))) (a₂ := (1, .inr (.inl (0 : Fin 8)))) rfl)) (by decide : (0 : Fin 4) ≠ 1)
  · exact nomatch b.weight (a₁ := .inl (.key 0)) (a₂ := .inr (.k3 0)) rfl

/-! ## The games, in a toy scheme -/
variable {f : Bool → Option Unit → Bool} {loose lax : Prop}
/-- A simulator that sends a fixed proof and programs nothing. -/
def idle (f loose lax) : (toy f loose lax).Told := ⟨Unit, (), fun _ z => .ask (.inl z) .ret, fun _ _ => pure (some true, ())⟩
abbrev false₀ : (toy same False lax).St := ⟨[], (), (), true⟩
theorem pr_const {Q : Type} {R : Q → Type} (E : Env Q R) (P : Prop) : E.Pr (pure P) = if P then 1 else 0 := Math.pr_pure E P
/-- The sound toy scheme meets both games with no error. **A verifier that accepts all** loses both with no call. -/
theorem toy_games : (toy f loose False).CSound (mute ..) (fun _ => 0) ∧ (idle f loose False).Sound (mute ..) (fun _ _ _ _ => 0) ∧
    ∀ b < (1 : ℝ), ¬ (toy same False True).CSound (mute ..) (fun _ => b) ∧ ¬ (idle same False True).Sound (mute ..) fun _ _ _ _ => b := by
  have no : ¬ ∃ w, toyRel same False (false₀ (lax := True), ()) w := fun ⟨_, h, _⟩ => h.elim id nofun
  refine ⟨fun _ _ _ B _ _ => le_of_eq (congrArg ENNReal.toReal (pr_never _ (Hop.leaves_bind (Hop.leaves_true _) fun x _ => ?_))),
    fun _ _ _ B _ _ _ _ _ _ => le_of_eq (congrArg ENNReal.toReal (pr_never _ (Hop.leaves_bind (Hop.leaves_true _) fun x _ => ?_))),
    fun b hb => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact fun u => u.2 ⟨x.2, (@of_decide_eq_true _ (_) u.1).resolve_left id⟩
  · exact fun u => u.2.2 ⟨x.1.2, (@of_decide_eq_true _ (_) u.1).resolve_left id⟩
  · refine hb.not_ge (le_trans (le_of_eq ?_) (h _ _ Env.closed (pure (false₀, true)) 0 trivial))
    exact ((pr_const _ _).trans (if_pos ⟨@decide_eq_true _ (_) (.inl trivial), no⟩)).symm
  · refine hb.not_ge (le_trans (le_of_eq ?_) (h _ _ Env.closed (pure (false₀, true)) 0 0 0 0 ((Quantum.Lifting.mixtures.1 _ _ _).1 _)
      ⟨(Counted.classical (p := .ret _) (h := 0) trivial).mono zero_le_one le_rfl le_rfl le_rfl, trivial⟩))
    exact ((pr_const _ _).trans (if_pos ⟨@decide_eq_true _ (_) (.inl trivial), nofun, no⟩)).symm
/-- A statement that was simulated does not count, and another one does. -/
theorem simulated_free (t : (toy same False True).St) : (idle same False True).lies Env.closed (mute ..)
    (.ask (.prove t ()) fun _ => .ret (false₀, true)) = if t = false₀ then 0 else 1 := by
  have no : ¬ ∃ w, toyRel same False (false₀ (lax := True), ()) w := fun ⟨_, h, _⟩ => h.elim id nofun
  refine (pr_const _ (@decide (True ∨ toyRel same False (false₀ (lax := True), ()) true) (_) = true ∧ false₀ ∉ [t] ∧
    ¬ ∃ w, toyRel same False (false₀ (lax := True), ()) w)).trans ?_
  split_ifs with a b b
  · exact (a.2.1 (b ▸ List.mem_cons_self)).elim
  · rfl
  · rfl
  · exact (a ⟨@decide_eq_true _ (_) (.inl trivial), fun m => b (List.mem_singleton.1 m).symm, no⟩).elim
/-- The final check runs under the simulator's answers, and tests fail there. -/
theorem told_pins {W : Ideal.World} {K X M V G : Type} {RG : G → Type} {S : Scheme W K X M V} (T : S.Told) (u z g s) :
    T.bare (RG := RG) (.other g) u = (·, u) <$> call (R := Two (Two W.R RG) S.RZ) (.inl g) ∧
    T.bare (RG := RG) (.hash z) u = (·, u) <$> Nizk.own ((T.query u.1 z).via fun | .inl z => call z | .inr _ => pure none) ∧
    T.bare (RG := RG) (.prove s ()) u = S.full s >>= fun x => (fun r => (r.1, r.2, s :: u.2)) <$> Nizk.own (T.simulate x u.1) :=
  ⟨rfl, congrArg (fun k => (·, u) <$> Nizk.own ((T.query u.1 z).via k)) (funext fun | .inl _ | .inr _ => rfl), rfl⟩
/-- Pins for the suite: which oracle answers which hash. -/
theorem suite_pins {S : Setup} {ℓ : S.Lanes} {X M : Type} (u : S.Outputs ℓ X M) (a : S.Aes X M) (σ i j s h α β x p e) :
    a.run u (.rest ⟨.node σ p s, e⟩) = (.ask (.inr (.inl (s, true, a.node σ p 0))) fun l => .ask (.inr (.inl (s, true, a.node σ p 1))) fun r => .ret (l, r)) ∧
    a.run u (.one h) = (fun y => (fun r k => a.toK (y (r, k)), ())) <$> Vole.all (fun x => .ask (.inr (.inr (h, true, a.line x))) .ret) ∧
    a.run u (.leaf σ i j s) = a.cut i <$> Vole.all (fun n => .ask (.inr (.inl (s, true, a.leaf σ ⟨i, j⟩ n))) .ret) ∧
    a.run u (.chi h) = Vole.all (fun k => a.toK <$> .ask (.inr (.inr (h, true, a.weight k))) .ret) ∧
    a.run u (.second h α β) = up ((S.blocks ℓ X M u).run (Setup.Hash.second h α β)) ∧
    a.run u (.inner x) = up ((S.blocks ℓ X M u).run (.inner x)) ∧
    Setup.Aes.ideal u = Core.beside (.random fun _ => unif _) (Core.beside (Core.idealCipher S.Seed S.Seed) (Core.idealCipher S.z.D S.Seed)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- Pins for the errors: with no chain left, the terms for leaves and for one lucky call remain. -/
theorem error_pins (W : ℝ) (h : 0 ≤ W) : soundErr 0 W = W / 2 ^ 129 + W * (3 / 2 ^ 128) ∧
    W / 2 ^ 127 + W / 2 ^ 130 + 3 * W / 2 ^ 128 ≤ aesErr W := by
  refine ⟨by simp only [soundErr, Select.chainBound, pow_zero, one_mul, Nat.cast_zero, zero_mul, zero_div, add_zero]; rw [Real.sq_sqrt (by positivity)], ?_⟩
  have a := chain_ge (W := W) (ε := 1 / 2 ^ 130) (a := √(1 / 2 ^ 130)) (b := 0) h (Real.sq_sqrt (by positivity)).le (by simpa) (by positivity) le_rfl
  have b := chain_ge (W := W) (ε := 3 / 2 ^ 128) (a := √(3 / 2 ^ 128)) (b := 0) h (Real.sq_sqrt (by positivity)).le (by simpa) (by positivity) le_rfl
  rw [mul_zero, zero_div, add_zero, Real.sq_sqrt (by positivity)] at a b
  exact add_le_add (add_le_add le_rfl ((div_eq_mul_one_div ..).trans_le a)) (le_trans (le_of_eq (by ring)) b)
end Vrf.Ring.Sound.Witness
