import QuantumIdealCipher.Equivalence.PlainModels
import QuantumIdealCipher.Equivalence.PrivateCipher.NewCells
import QuantumIdealCipher.Equivalence.PrivateCipher.QueryGates
import QuantumIdealCipher.Worlds.Ciphers

/-! # A simulator may use an ideal cipher of its own

It can imitate one by a compressed oracle (`QueryGates`). It is not told the number of queries, so its table starts with
no cells and gains one at each call (`FirstCells`, `GrowingTable`, `NewCells`). -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared Shared.Quantum Complexity Cryptography Compressed GrowingTable
open scoped Kronecker
set_option synthInstance.maxSize 2048

/-- The shape of a cipher with keys of `κ` bits and blocks of two words. -/
@[reducible] def Shape.cipher (κ : ℕ) : Shape := { Tag := Word κ, keyWords := 0, width := 2, invertible := true }

/-- An ideal cipher is a uniformly random oracle of that shape. -/
def Interface.cipher (κ n : ℕ) : Interface (.cipher κ) n id (idealCipher (Word κ) (Word n × Word n)) :=
  .ofCipher rfl (noWords _ n) (twoWords n)

theorem queryError_cipher_le (κ s n : ℕ) : queryError (.cipher κ) s n ≤ 4 * (3 * s / 2 ^ n) := by
  have blocks : (Fintype.card ((Shape.cipher κ).Block (Word n)) : ℝ) = (2 ^ n) ^ 2 := by simp
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) (by norm_num)
  rw [div_pow, blocks]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_self_pow two_ne_zero (3 * s)) (by positivity)

/-- Cells are added, and cursors dropped, in polynomial time. -/
theorem GrowingTable.pregisters {σ : ℕ → Shape} [∀ n, Coded (σ n).Tag] (keyWords : PolyTime fun n => (σ n).keyWords)
    (width : PolyTime fun n => (σ n).width) (tags : Stored enc fun p : ℕ × ℕ => (σ p.1).Tag) :
    Growth.PRegisters (fun n => addCell (σ := σ n) (n := n)) (fun _ => dropCursor)
      fun _ => ((fun _ => none, fun _ => 0), fun _ => 0) := by
  have keyWords₁ := keyWords.ptime
  have width₁ := width.ptime
  have keyWords₂ : PTime enc fun p : ℕ × ℕ => (σ p.1).keyWords := keyWords.call (by ptime)
  have width₂ : PTime enc fun p : ℕ × ℕ => (σ p.1).width := width.call (by ptime)
  have spots : Stored enc fun p : ℕ × ℕ => Spot (p.2 + 1) := .of_listed (by ptime)
  exact
    { memory := by ptime
      junk := by ptime
      new := by ptime
      blank := by ptime
      joins := .of_inverse (fun p => lastCell p.2) (fun _ => lastCell_addCell _)
        (by simp only [addCell, Table.atRest, Table.setFront]; ptime) (by simp only [lastCell, Table.front]; ptime)
      parts := .of_inverse (fun _ m => ((m.1.1, m.2), m.1.2)) (fun _ _ => rfl)
        (by simp only [dropCursor, Equiv.coe_fn_symm_mk]; ptime) }

/-! ## Querying an oracle and the cipher at once -/

section
variable {X Y : Type} {κ n : ℕ}

/-- A query to both, as a query to the oracle and a query to the cipher. -/
def bothQueries :
    (X × Bool × Word κ × Word n × Word n) × Y × Word n × Word n ≃ (X × Y) × Question (.cipher κ) n :=
  (Equiv.prodProdProdComm ..).trans (.prodCongr (.refl _) (Interface.cipher κ n).registers)

theorem standardOracle_both [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] (f : X → Y) (O) :
    standardOracle (Prod.map f ((Interface.cipher κ n).function O)) = trueCall bothQueries (standardOracle f) O := by
  ext a b
  rw [trueCall, submatrix_apply, kroneckerMap_apply, standardOracle, standardOracle, basisMap_apply, basisMap_apply,
    basisMap_apply, ite_zero_mul_ite_zero, mul_one]
  refine if_congr ((bothQueries.injective.eq_iff.symm.trans Prod.ext_iff).trans (and_congr_right fun _ => ?_)) rfl rfl
  exact iff_of_eq (congrArg _ ((Interface.cipher κ n).reply O (b.1.2, b.2.2)))

end

theorem GrowingTable.efficient_call {α : Type} {e : α → Complexity.Tree} {X Y : α → Type} [∀ a, Coded (X a)]
    [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Layout (X a)] [∀ a, Coded (Y a)] [∀ a, Fintype (Y a)]
    [∀ a, DecidableEq (Y a)] [∀ a, Layout (Y a)] [∀ a, AddCommGroup (Y a)] {κ s n : α → ℕ} (hX : PLayout e X)
    (hY : PLayout e Y) (hκ : PTime e κ) (hs : PTime e s) (hn : PTime e n) :
    EfficientOp e (fun a (f : X a → Y a) => queryGate f) True
      (fun a f => call (bothQueries (κ := κ a) (n := n a)) (standardOracle f) (s a)) fun _ => 1 := by
  have keyWords : PTime e fun a => (Shape.cipher (κ a)).keyWords := .const 0
  have width : PTime e fun a => (Shape.cipher (κ a)).width := .const 2
  have tags : Stored e fun a => (Shape.cipher (κ a)).Tag := (PLayout.word hκ).stored
  have points := hX.stored
  have answers := hY.stored
  have spots : Stored e fun a => Spot (s a) := .of_listed (by ptime)
  have cipher := Query.efficient_circuit (O := fun a (f : X a → Y a) => queryGate f) (σ := fun a => .cipher (κ a))
    keyWords width (.const true) hs hn tags
  have both := (cipher.one_kronecker (points.prod answers)).comp
    ((EfficientOp.query (hX.prod hY)).kronecker_one cipher.input)
  -- It remains to put the two blocks of the query into the port of the compressed oracle.
  refine both.rename
    (fun _ (((x, back, key, block), y, response), hidden, cells) => ((x, y), ((back, key), hidden),
      Sum.elim (Sum.elim (Sum.elim (fun _ => 0) fun l => if l = 0 then block.1 else block.2)
        fun l => if l = 0 then response.1 else response.2) cells))
    (fun _ ((x, y), ((back, key), hidden), w) =>
      (((x, back, key, w (.inl (.inl (.inr 0))), w (.inl (.inl (.inr 1)))), y, w (.inl (.inr 0)), w (.inl (.inr 1))),
        hidden, fun c => w (.inr c)))
    (fun _ _ => rfl) (fun _ u => Prod.ext rfl (Prod.ext rfl (funext ?_))) (fun a f y' y => ?_) (by ptime) (by polytime)
    (by polytime)
  · exact Sum.rec (Sum.rec (Sum.rec (·.elim0) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      fun _ => rfl
  · have pair (u v : Word (n a)) : (fun l : Fin 2 => if l = 0 then u else v) = twoWords _ (u, v) :=
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    simp only [pair, Unique.eq_default fun _ : Fin 0 => (0 : Word (n a))]
    rfl

/-! ## The model with a private cipher -/

namespace IdealModel
variable (B : IdealModel) (κ : ℕ → ℕ)

/-- `B` and an independent ideal cipher. A query goes to both at once. -/
@[reducible] def withCipher : IdealModel :=
  ⟨fun n => (B.law n).bind fun f => (idealCipher (Word (κ n)) (Word n × Word n)).map (Prod.map f)⟩

/-- The part of the joint function that belongs to `B`. -/
def firstPart : (B.withCipher κ).Map B := fun _ F x => (F (x, default)).1

variable {κ} [∀ n, Coded (B.Point n)] [∀ n, Coded (B.Answer n)] [plain : B.Plain]

theorem plain_withCipher (hκ : PolyTime κ) : (B.withCipher κ).Plain :=
  ⟨plain.point.prod (.prod .bool (.prod (.word hκ) .block)), plain.answer.prod .block, plain.add.prod (by ptime)⟩

/-- One sequence of circuits behaves almost like the growing table. The error comes from rolling the dice. -/
theorem exists_growingTable (hκ : PolyTime κ) : ∃ S : ℕ → UniversalSimulator, UniversalSimulator.Generated S ∧
    ∀ n q (f : B.Point n → B.Answer n), Growth.Close ((S n).withOracle q f)
      (oracle (bothQueries (κ := κ n) (n := n)) (standardOracle f) (2 * q)) q (3 * q / 2 ^ n) := by
  have := B.plain_withCipher hκ
  have hn : PTime enc fun p : ℕ × ℕ => p.1 := by ptime
  have layout : CallLayout enc (B.withCipher κ).Query B.Point B.Answer fun _ => 0 :=
    .of_surjective (B.withCipher κ).isString_query.playout (fun n => ((B.withCipher κ).full n).2) fun n => (B.full n).1
  have registers := pregisters (σ := fun n => .cipher (κ n)) (PTime.const 0).polyTime (PTime.const 2).polyTime
    (PLayout.word (hκ.call hn)).stored
  have calls := efficient_call (s := fun p : ℕ × ℕ => p.2 + 1) (plain.point.layout hn) (plain.answer.layout hn)
    (hκ.call hn) (by ptime) hn
  obtain ⟨S, efficient, close⟩ := exists_universalSimulator_of_reserves (k := fun n => n)
    (U := fun n f j => call (bothQueries (κ := κ n) (n := n)) (standardOracle f) (j + 1)) layout registers calls
    (fun _ f _ => isUnitary_reindex ((isUnitary_standardOracle f).kronecker compresses_queryOp.unitary') _)
    (fun _ _ _ => KeepsStart.zero) (.dice_and_words (.const _) (by ptime) (.const (Fin 2)) hn hn)
  exact ⟨S, efficient.generated, fun n q f => close n q f _ _ _ (reserves _ _ (by omega) _)⟩

/-- **An ideal cipher that the construction does not use can be simulated.** -/
theorem stronglyIndifferentiable_firstPart (hκ : PolyTime κ) :
    (B.withCipher κ).StronglyIndifferentiable B (B.firstPart κ) := by
  have := B.plain_withCipher hκ
  obtain ⟨S, generated, close⟩ := B.exists_growingTable hκ
  refine .of_alike generated fun q poly =>
    ⟨_, Negligible.inv_two_pow.poly_mul (m := fun n => 48 * q n ^ 2 + 3 * q n) (by fun_prop), .of_forall ?_⟩
  intro n D few
  rw [real, ideal, through, Law.ex_bind, ← Law.ex_sub]
  refine Law.abs_ex_le_const _ fun f => ?_
  have unitary := isUnitary_standardOracle f
  have compress := sound (s := 2 * D.queries) (bothQueries (κ := κ n) (n := n)) _ unitary unitary D le_rfl
  have roll := (abs_sub_comm ..).trans_le (close n D.queries f _ _ unitary D le_rfl)
  rw [Law.ex_map, (Interface.cipher (κ n) n).law_eq]
  simp only [standardOracle_both]
  calc _ ≤ (2 * D.queries : ℕ) * queryError (.cipher (κ n)) (2 * D.queries) n + 3 * D.queries / 2 ^ n :=
        (abs_sub_le ..).trans (add_le_add compress roll)
    _ ≤ (2 * D.queries : ℕ) * (4 * (3 * (2 * D.queries : ℕ) / 2 ^ n)) + 3 * D.queries / 2 ^ n := by
        gcongr
        exact queryError_cipher_le ..
    _ ≤ (2 * q n : ℕ) * (4 * (3 * (2 * q n : ℕ) / 2 ^ n)) + 3 * q n / 2 ^ n := by gcongr
    _ = _ := by push_cast; ring

end IdealModel
end QuantumIdealCipher
