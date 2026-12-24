import QuantumIdealCipher.Background.Feistel
import QuantumIdealCipher.Equivalence.Restrictions
import QuantumIdealCipher.Equivalence.Rewriting
import QuantumIdealCipher.Statements

/-! # From a random oracle to an ideal cipher

This is the theorem on the universal simulator, in asymptotic form. That theorem numbers the rounds, while here they
have names of `k` bits, and some strings name no round. We first let each such string be a second name of some round,
and then give it a function of its own. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared Shared.Quantum Complexity Cryptography IdealModel
set_option synthInstance.maxSize 1024
variable {r k : ℕ} (κ : Polynomial ℕ) (name : Fin r → Word k) (round : Word k → Fin r)

/-! ## The construction takes polynomial time -/

/-- Decryption is encryption with the halves exchanged and the rounds in the opposite order. -/
theorem feistel_eq_foldr {K : Type} {n : ℕ} (F : Fin r × K × Word n → Word n) (back : Bool) (key : K) (x) :
    feistel F (back, key, x) = (if back then Prod.swap else id) ((List.finRange r).foldr
      (fun i x => (x.2, x.1 + F (if back then i else i.rev, key, x.2))) (if back then x.swap else x)) := by
  cases back
  · rw [feistel_encrypt, ← List.foldr_reverse, List.finRange_reverse, List.foldr_map]
    rfl
  · rw [feistel_decrypt]
    exact List.foldr_hom Prod.swap (init := x.swap) fun i y => by simp [ZModModule.sub_eq_add]

theorem computed_namedFeistel : (roundsModel k κ).Computed (cipherModel κ) (namedFeistel κ name) := by
  have rounds (l : List (Fin r)) : (roundsModel k κ).Evaluates fun n H (z : Bool × Word (κ.eval n) × Word n × Word n) =>
      l.foldr (fun i x => (x.2, x.1 + H (if z.1 then name i else name i.rev, z.2.1, x.2)))
        (if z.1 then z.2.2.swap else z.2.2) := by
    induction l with
    | nil =>
      exact .pure fun n (z : Bool × Word (κ.eval n) × Word n × Word n) => if z.1 then (z.2.2.2, z.2.2.1) else z.2.2
    | cons i l ih =>
      have query := Evaluates.query (A := roundsModel k κ) fun n (x : Word k × Word (κ.eval n) × Word n) => x
      exact ((ih.call query fun _ z x => (if z.1 then name i else name i.rev, z.2.1, x.2)).map
        fun _ _ p => (p.1.2, p.1.1 + p.2) :)
  have network := (rounds (.finRange r)).map fun _ z x => if z.1 then (x.2, x.1) else x
  refine Evaluates.computed (network.congr ?_)
  rintro n H ⟨back, key, x⟩
  rw [namedFeistel, feistel_eq_foldr]
  cases back <;> rfl

/-! ## Every string names a round -/

/-- `r` random round functions, where the string `w` is a name of the round `round w`. -/
@[reducible] def aliasedModel : IdealModel :=
  ⟨fun n => (randomOracle (Fin r × Word (κ.eval n) × Word n) (Word n)).map fun F (z : Word k × _) => F (round z.1, z.2)⟩

instance : (aliasedModel κ round).Plain := { point := .prod .word (.prod .word .word), answer := .word }

variable [NeZero r]

/-- Puts the number of the round, which it computes in a blank register, in the place of its name. -/
def numbering {X Y : Type} : ((Word k × X) × Y) × Fin r ≃ ((Fin r × X) × Y) × Word k where
  toFun p := (((Equiv.swap 0 (round p.1.1.1) p.2, p.1.1.2), p.1.2), p.1.1.1)
  invFun p := (((p.2, p.1.1.2), p.1.2), Equiv.swap 0 (round p.2) p.1.1.1)
  left_inv _ := by simp
  right_inv _ := by simp

theorem negligible_quarter : Negligible fun n => 1 / 2 ^ (n / 4 : ℝ) := fun c => by
  have base : (1 : ℝ) < 2 ^ (4⁻¹ : ℝ) := Real.one_lt_rpow one_lt_two (by positivity)
  refine (tendsto_pow_const_div_const_pow_of_one_lt c base).congr fun n => ?_
  rw [← Real.rpow_mul_natCast zero_le_two, inv_mul_eq_div, div_eq_mul_one_div]

theorem embeds_numbering :
    PEmbedding enc fun n => numbering (X := Word (κ.eval n) × Word n) (Y := Word n) round := by
  have number {α : Type} {e : α → Complexity.Tree} {w : α → Word k} {i : α → Fin r} (hw : PTime e w) (hi : PTime e i) :
      PTime e fun a => Equiv.swap 0 (round (w a)) (i a) :=
    PTime.constCases (f := fun (p : Word k × Fin r) _ => Equiv.swap 0 (round p.1) p.2) (fun _ => .const _) (hw.pair hi)
  exact .of_inverse (fun _ => (numbering round).symm) (by simp) (by simp only [numbering, Equiv.coe_fn_mk]; ptime)
    (by simp only [numbering, Equiv.coe_fn_symm_mk]; ptime)

/-- A distinguisher who names the rounds gives one who numbers them. -/
theorem exists_numbering {X Y R : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    [AddCommGroup Y] [Fintype R] [DecidableEq R] (D : QueryAlgorithm ((Word k × X) × Y ⊕ R) Bool) :
    ∃ D' : QueryAlgorithm ((Fin r × X) × Y ⊕ R) Bool, D'.queries = D.queries ∧ ∀ O, IsUnitary O →
      (∀ F, measuredAcceptance D' (memoryless (standardOracle F)) O =
        measuredAcceptance D (memoryless (standardOracle fun z => F (round z.1, z.2))) O) ∧
      ∀ Z, StatefulOracle.IsValid Z →
        measuredAcceptance D' Z O = measuredAcceptance D (rewritten (numbering round) 0 Z) O := by
  obtain ⟨D', queries, plays⟩ := exists_rewriting (numbering round) 0 D
  refine ⟨D', queries, fun O unitary => ⟨fun F => ?_, fun Z valid => plays Z O valid unitary⟩⟩
  rw [plays _ O (isValid_memoryless (isUnitary_standardOracle F)) unitary]
  exact acceptance_rewritten_basisMap _ _ (isUnitary_standardOracle F)
    (isUnitary_standardOracle fun z : Word k × X => F (round z.1, z.2)) (fun _ => by simp [numbering]) D unitary

variable {name round} (universal : FeistelUniversal) (enough : 13 ≤ r) (undo : ∀ i, round (name i) = i)
include universal enough undo

theorem aliased_stronglyIndifferentiable :
    (aliasedModel κ round).StronglyIndifferentiable (cipherModel κ) (namedFeistel κ name) := by
  obtain ⟨C, S, generated, close⟩ := universal r enough
  replace generated : UniversalSimulator.Generated fun n => S (n, κ.eval n) :=
    (PolyTime.call generated (x := fun p : ℕ × ℕ => ((p.1, κ.eval p.1), p.2)) (e := enc) (by ptime)).polyTime
  have numbered : PLayout enc fun n => (Fin r × Word (κ.eval n) × Word n) × Word n :=
    .prod (.prod (.fin r) (.prod (.word (by ptime)) (.word (by ptime)))) (.word (by ptime))
  obtain ⟨T, generatedT, simulates⟩ := generated.exists_rewritten (cipherModel κ) (fun _ => numbering round) 0
    (embeds_numbering κ round) (.prod (.prod .word (.prod .word .word)) .word) numbered
  refine .of_alike generatedT fun q poly => ?_
  refine ⟨_, negligible_quarter.poly_mul (m := fun n => C * q n ^ 4) (by fun_prop), .of_forall fun n D few => ?_⟩
  obtain ⟨-, valid, bound⟩ := close n (κ.eval n) D.queries
  obtain ⟨D', queries, plays⟩ := exists_numbering (X := Word (κ.eval n) × Word n) (Y := Word n) round D
  calc _ = (feistelNetwork r n (κ.eval n)).measuredAdvantage ((S (n, κ.eval n)).withOracle D.queries) D' := ?same
    _ ≤ C * D.queries ^ 4 / 2 ^ (n / 4 : ℝ) := bound D' queries.le
    _ ≤ C * q n ^ 4 / 2 ^ (n / 4 : ℝ) := by gcongr
    _ = _ := by push_cast; ring
  refine congrArg₂ (|· - ·|) ((Law.ex_map ..).trans (Law.ex_congr _ fun F => ?_)) (Law.ex_congr _ fun E => ?_)
  · simp only [namedFeistel, undo]
    exact ((plays _ (isUnitary_standardOracle (feistel F))).1 F).symm
  · exact (simulates n E D (valid E)).trans ((plays _ (isUnitary_standardOracle E)).2 _ (valid E)).symm

/-! ## Some strings name no round -/

omit [NeZero r] universal enough in
theorem rounds_stronglyIndifferentiable_aliased :
    (roundsModel k κ).StronglyIndifferentiable (aliasedModel κ round) fun _ H z => H (name (round z.1), z.2) := by
  have canonical {α : Type} {e : α → Complexity.Tree} {w : α → Word k} (hw : PTime e w) :
      PTime e fun a => name (round (w a)) :=
    PTime.constCases (f := fun w _ => name (round w)) (fun _ => .const _) hw
  refine .of_oneQuery (fun _ z => z) (fun _ z asked own => if (name (round z.1), z.2) = z then asked else own)
    (.of_forall fun n φ => ?_)
  rw [Law.ex_map]
  exact ex_unif_restrict (Prod.map name id) (Prod.map round id) (by simp [undo])
    fun H F => φ H fun z => F (round z.1, z.2)

omit [NeZero r] undo in
/-- **Thirteen or more Feistel rounds on a random oracle are strongly indifferentiable from an ideal cipher.** -/
theorem namedFeistel_stronglyIndifferentiable (injective : name.Injective) :
    (roundsModel k κ).StronglyIndifferentiable (cipherModel κ) (namedFeistel κ name) := by
  have : NeZero r := ⟨by omega⟩
  obtain ⟨round, undo⟩ := injective.hasLeftInverse
  have computed : (aliasedModel κ round).Computed (cipherModel κ) (namedFeistel κ name) := computed_namedFeistel κ name
  have both := (rounds_stronglyIndifferentiable_aliased κ undo).comp
    (aliased_stronglyIndifferentiable κ universal enough undo) computed
  simpa only [namedFeistel, undo _] using! both

end QuantumIdealCipher
