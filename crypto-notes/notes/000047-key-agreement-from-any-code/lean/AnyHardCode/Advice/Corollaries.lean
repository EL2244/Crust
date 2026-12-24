import AnyHardCode.Advice.ProtocolOrSolver
import AnyHardCode.Advice.Transporter
import Shared.LinearAlgebra.GrowthTactic

/-! # The corollaries of Theorem 11.2

The theorem offers either a secure protocol or a solver. Codes meet its hypotheses by Luks's algorithm, and hardness rules out
the solver. -/

namespace AnyHardCode.Advice
open Complexity Cryptography Filter LinearCode Shared Statements
open scoped RightActions

/-! ## One hard code -/

/-- An eavesdropper can skip a fixed string at no cost. -/
theorem exists_skipping {E : Eve} {S : ℕ} (size : E.HasSize S) (z : Word) :
    ∃ E' : Eve, E'.HasSize S ∧ ∀ t, E' (z :: t) = E t := by
  obtain ⟨m, C, ⟨r, few, D, circuit, coins⟩, reads⟩ := size
  let skip (v : Str ((true :: encode z).length + m)) : Str m := fun i => v (i.natAdd _)
  have size : HasRandomCirc (fun v => C (skip v)) S :=
    ⟨r, few, fun p => D (skip p.1, p.2), circuit.comp_proj (by fun_prop), fun _ => coins _⟩
  have shift (u w : Word) : (fun i => firstBits (u.length + m) (u ++ w) (i.natAdd _)) = firstBits m w := by
    simp [funext_iff, firstBits, List.getElem?_append_right]
  exact ⟨_, ⟨_, _, size, fun _ => rfl⟩, fun t => (congrArg C (shift (true :: encode z) (encode t))).trans (reads t).symm⟩

/-- So a string that is secure against all eavesdroppers who are shown it describes a secure protocol. -/
theorem secure_of_secureAgainst {P : Word → BitAgreement} {S : ℕ} {z : Word}
    (secure : ∀ E : Eve, E.HasSize S → SecureAgainst P S z E) :
    (P z).error ≤ 1 / S ∧ ∀ E : Eve, E.HasSize S → E.advantage (P z) ≤ 1 / S := by
  have idle : HasRandomCirc (fun _ : Str 0 => law fun _ : Str 0 => (0 : F2)) S :=
    ⟨0, S.zero_le, _, (IsProj.const 0).hasCirc, fun _ => rfl⟩
  refine ⟨(secure _ ⟨0, _, idle, fun _ => rfl⟩).1, fun E size => ?_⟩
  obtain ⟨E', size, skips⟩ := exists_skipping size z
  simpa only [skips] using (secure E' size).2

/-- Hardness also rules out a circuit that has no coins and is given the copy in echelon form. -/
theorem hardness_lt {F : Type} [Field F] [Bits F] {n s t : ℕ} {x : Mat F n} {T : ℝ} {f : Code F n → Mon F n} (hard : Hard x T)
    (echelon : HasCirc (fun y : Mat F n => ofGenerator y) s) (size : HasCirc f t)
    (solves : ∀ g : Mon F n, ofGenerator x <• f (ofGenerator x <• g) = ofGenerator x <• g) : T < (t + s : ℕ) := by
  refine hard _ _ ⟨0, Nat.zero_le _, _, (isProj_toMatrix.comp_circ (size.comp echelon)).comp_proj IsProj.id.fst, fun _ => rfl⟩
    fun y copy => ?_
  obtain ⟨g, maps⟩ := Mon.exists_unmasks_iff.1 copy
  norm_num [Law.pr, Mon.unmasks_iff, ← maps, solves]

/-- At the shortest length that Theorem 11.2 allows, its solver has size polynomial in `S` and quasi-polynomial in `n`. -/
theorem solver_is_small (C : ℕ) {s : ℕ → ℕ} (polynomial : PolyBounded s) :
    ∀ᶠ C' in atTop, ∀ n ≥ 4, ∀ S > 0, (S * (quasiPoly C n * Nat.log 2 S ^ C)) ^ C + s n ≤ S ^ C' * quasiPoly C' n := by
  filter_upwards [eventually_ge_atTop (C + C * C), eventually_le_quasiPoly fun n => quasiPoly C n ^ C + s n]
    with C' larger absorbs n four S pos
  calc (S * (quasiPoly C n * Nat.log 2 S ^ C)) ^ C + s n
      ≤ (S * (quasiPoly C n * S ^ C)) ^ C + S ^ (C + C * C) * s n := by
        grw [Nat.log_le_self, ← Nat.le_mul_of_pos_left (s n) (pow_pos pos (C + C * C))]
    _ = S ^ (C + C * C) * (quasiPoly C n ^ C + s n) := by ring
    _ ≤ S ^ C' * quasiPoly C' n := Nat.mul_le_mul (Nat.pow_le_pow_right pos larger) (absorbs n four)

/-- **Corollary 11.3,** from part (b). -/
theorem _root_.AnyHardCode.one_hard_code_with_advice : OneHardCodeWithAdvice := by
  intro maroti babai luks
  obtain ⟨P, uniform, dichotomy⟩ := secure_protocol_or_solver maroti babai
  refine ⟨P, uniform, fun F _ _ _ _ => ?_⟩
  obtain ⟨b, action⟩ := codes_efficient F luks
  obtain ⟨C, dichotomy⟩ := dichotomy F b
  obtain ⟨s, polynomial, echelon⟩ := polySize_ofGenerator F
  obtain ⟨C', larger, small⟩ := ((eventually_ge_atTop C).and (solver_is_small C polynomial)).exists
  use C'
  filter_upwards [action, dichotomy, eventually_ge_atTop 4] with n action dichotomy four x S two hard
  obtain ⟨z, length, secure⟩ | ⟨f, size, solves⟩ := (dichotomy (Code F n) action S two _ le_rfl).2 (ofGenerator x)
  · refine ⟨z, length.trans_le ?_, secure_of_secureAgainst secure⟩
    unfold quasiPoly
    gcongr
    exacts [Nat.log_pos one_lt_two (by omega), Nat.log_pos one_lt_two two]
  · exact absurd (hardness_lt hard (echelon n) size solves) (mod_cast (small n four S (by omega)).not_gt)

/-! ## The worst case -/

theorem _root_.AnyHardCode.Answers.isSome_iff {G X : Type} [Group G] [MulAction Gᵐᵒᵖ X] {x y : X} {answer : Option G}
    (correct : Answers ⊤ x y answer) : answer.isSome ↔ ∃ h : G, x <• h = y := by
  cases answer with
  | none => simpa [Answers] using correct
  | some h => exact iff_of_true rfl ⟨h, correct.2⟩

open Classical in
/-- To decide equivalence, bring both codes to echelon form, and see whether the search succeeds. -/
theorem hasCirc_equivalent {F : Type} [Field F] [Bits F] {n s t : ℕ} {f : Code F n × Code F n → Option (Mon F n)}
    (echelon : HasCirc (fun x : Mat F n => ofGenerator x) s) (size : HasCirc f t) (answers : ∀ x y, Answers ⊤ x y (f (x, y))) :
    HasCirc (fun x : Mat F n × Mat F n => decide (∃ h, Unmasks x.1 x.2 h)) (t + (s + s)) := by
  have flag : IsProj fun o : Option (Mon F n) => o.isSome := fun _ => .inl ⟨.inl (), funext fun o => by cases o <;> rfl⟩
  refine (flag.comp_circ (size.comp ((echelon.comp_proj IsProj.id.fst).prodMk (echelon.comp_proj IsProj.id.snd)))).congr
    fun (x, y) => ?_
  simp [Mon.exists_unmasks_iff, ← (answers _ _).isSome_iff, -Subtype.exists]

/-- **Corollary 11.4,** from part (a). We take a quasi-polynomial length `ℓ`, and a power of it for `S`. -/
theorem _root_.AnyHardCode.key_agreement_from_worst_case : KeyAgreementFromWorstCase := by
  intro maroti babai luks F _ _ _ _ hard
  obtain ⟨P, uniform, dichotomy⟩ := secure_protocol_or_solver maroti babai
  refine ⟨P, uniform, fun c => ?_⟩
  obtain ⟨b, action⟩ := codes_efficient F luks
  obtain ⟨C, dichotomy⟩ := dichotomy F b
  obtain ⟨s, _, echelon⟩ := polySize_ofGenerator F
  let ℓ (n : ℕ) := quasiPoly C n * n
  have long (n : ℕ) : n ≤ ℓ n := Nat.le_mul_of_pos_left n (quasiPoly_pos C n)
  have room : ∀ᶠ n in atTop, Nat.log 2 (ℓ n ^ (c + 1)) ^ C ≤ n := by unfold ℓ quasiPoly; growth
  obtain ⟨C', small⟩ := (eventually_le_quasiPoly fun n => (ℓ n ^ (c + 1) * ℓ n) ^ C + (s n + s n)).exists
  refine (tendsto_atTop_mono long tendsto_id).frequently ((hard C').mp ?_)
  filter_upwards [action, dichotomy, room, eventually_ge_atTop 4] with n action dichotomy room four hard
  rintro E ⟨m, _, ⟨r, few, D, size, coins⟩, reads⟩
  obtain rfl := funext fun t => (reads t).trans (coins _)
  have two : 2 ≤ ℓ n := by linarith [long n]
  have more : ℓ n ^ c ≤ ℓ n ^ (c + 1) := Nat.pow_le_pow_right (by omega) c.le_succ
  obtain ⟨everyPair, -⟩ := dichotomy (Code F n) action (ℓ n ^ (c + 1)) (two.trans (Nat.le_self_pow c.succ_ne_zero _)) (ℓ n)
    (Nat.mul_le_mul_left _ room)
  -- An eavesdropper who breaks every string of this length would decide code equivalence.
  contrapose! hard with breaks
  obtain ⟨A, answers, -, solver⟩ := everyPair m r (few.trans more) D fun z length secure =>
    breaks z length ⟨secure.1.trans (by gcongr), secure.2.trans (by gcongr)⟩
  exact (hasCirc_equivalent (echelon n) (solver (size.mono more)) answers).mono (small n four)

end AnyHardCode.Advice
