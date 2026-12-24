import Planted.EmptyReportWardens
import Planted.ChainFacts
/-! The reader of seals is not free; Always bites, by branch; Tries is met and has no slack. -/
open Finset Polynomial Classical
namespace ByteValidator.PlantedCases
variable {V : Validator}
theorem word_nil (z : Tree) (r) : z.word V [] r = 0 := by
  have : ∀ f : ℕ → ℕ, val ((List.range 16).map fun t => ([] : Str).getD (f t) 0) = 0 := fun _ => by
    simp only [List.getD_nil]; decide
  simp only [Tree.word, this, sp]; simp
/-- Empty columns in the first tree name the zero table alone, whatever later trees, ctx and pass are. -/
theorem table_nil (f : Few V) {z l U φ} (u : ∀ q, U 0 q = []) (h : Table V (z :: l) U φ) : φ = 0 := by
  refine f.1 (z :: l) U h ?_
  obtain ⟨a, b, -, ψ, t, e⟩ := h
  refine ⟨a, b, fun J => by split <;> simp, ψ, t, fun r x => ?_⟩
  obtain ⟨n, -, -, -, -, -, s, -⟩ := e r x
  exact ⟨n, 1, 0, one_ne_zero, by simp, by simp, s, fun q _ => by simp [u, word_nil], by simp [poly, sp]⟩
theorem st_ext {a b : St} (h : ∀ n < 1600, a.bit n = b.bit n) : a = b := Vector.ext fun i l => UInt64.toNat_inj.mp (Nat.eq_of_testBit_eq fun j => by
  by_cases x : j < 64
  · have := h (64 * i + j) (by omega)
    simp only [St.bit, ubit, show (64 * i + j) / 64 = i by omega, show (64 * i + j) % 64 = j by omega, getElem!_pos, l] at this
    exact this
  · rw [Nat.testBit_lt_two_pow (a[i].toNat_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (b[i].toNat_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))])
/-- Under Few, any columns name at most 2^21 states that a seal holds. -/
theorem holds_few (f : Few V) (z : Seal) (U) : {a | z.Holds V U a}.encard ≤ 2 ^ 21 := by
  have k : ∀ a : {a | z.Holds V U a}, ∃ x : Fin (2 ^ 17) × Fin 16, ∃ φ, Table V z.trees U φ ∧ ∃ t ∈ z.trees.head?, let k := 2 ^ t.lm * t.H; let hp := k / 2 ^ z.g
      ∀ n < 1600, let m := 200 * (x.1.1 / hp) + n / 8
      a.1.bit n = (φ (k * (m / 2 ^ z.g) + (2 ^ z.g * (x.1.1 % hp) + m % 2 ^ z.g))).testBit (8 * x.2.1 + n % 8) :=
    fun ⟨_, _, φ, t, y, m, h, a, u, b, e⟩ => ⟨(⟨h, a⟩, ⟨u, b⟩), φ, t, y, m, e⟩
  choose x hx using k
  have : x.Injective := fun a b e => Subtype.ext (st_ext fun n l => by
    obtain ⟨φ, t, y, m, p⟩ := hx a
    obtain ⟨ψ, t', y', m', q⟩ := hx b
    cases f.1 _ _ t t'; cases Option.mem_unique m m'
    rw [p n l, q n l, e])
  refine (ENat.card_le_card_of_injective this).trans ?_
  simp; norm_num
def Cov (c : Cfg) (bs : List Str) : Prop := ∃ ch ∈ parse c bs, ∃ u ∈ ch.purse,
  u + (ch.pool c + (((ch.mints.filter (ch.len ≤ ·.t + c.delay)).map (·.v)).sum : ℕ)) ≤ (∑ t ∈ range ch.len, (c.br t).sub : ℕ)
theorem cov (a : Always V) {c f r g bs} (h : V.run c f r g bs ≠ none) : Cov c bs :=
  let ⟨R, e⟩ := Option.ne_none_iff_exists'.mp h; let ⟨_, ch, m, ⟨_, _, u, x, _, _, q, _⟩, _⟩ := a c f r g bs R e; ⟨ch, m, u, x, q⟩
def coin (v : ℕ) : Str := le 8 v ++ zero 44
def dep (v : ℕ) (tp : Str) : Str := blkOf [[0, 0], le 9 (2 ^ 15 + 2 ^ 69 + 2 ^ 70) ++ le 7 (2 ^ 56 - v) ++ [1, 0, 0], zero 32, zero 124, zero 64, [], [], tp]
def mint (v : ℕ) : Str := blkOf [[0, 1] ++ zero 76 ++ le 7 v]
def cb (v : ℕ) : Str := blkOf [1 :: coin v ++ [0]]
def c1 : Cfg := {c0 with delay := 3, brs := [{c0.b0 with t0 := 1, sub := 4}, {c0.b0 with t0 := 4, sub := 99}]}
attribute [local instance] Option.decidableExistsMem
/-- Junk, and blocks that pay over the subsidy, or over the lower subsidy of a later branch; a branch not yet begun pays nothing. -/
theorem overs : ¬ Cov c0 [[]] ∧ ¬ Cov c0 [mint 11] ∧ ¬ Cov c0 [cb 11] ∧ ¬ Cov c0 [dep 12 [0, 0, 0]] ∧ ¬ Cov c0 [dep 1 ([0, 0, 1] ++ coin 11)] ∧
    Cov c0 [mint 10] ∧ Cov c1 [mint 10, cb 4] ∧ ¬ Cov c1 [mint 10, cb 5] ∧ ¬ Cov c1 [mint 10, mint 4, mint 5] := by
  delta Cov; fast_decide
def tk : Str := dep 5 (le 2 256 ++ (Move.coins ⟨[frame 31 (2 * 2 ^ 48 + 3 * 2 ^ 40 + 52) (coin 5)], [], [coin 5]⟩ 0)[0]!.1 ++ zero 65)
fast tk cb
/-- A coin taken once is covered; taken twice, or before it is made, it is not. -/
theorem takes : Cov c0 [cb 5, tk] ∧ ¬ Cov c0 [cb 5, tk, tk] ∧ ¬ Cov c0 [tk, cb 5] := by delta Cov; fast_decide
/-- Tries is monotone in M; every first part has some M; one call of letter 3 needs M ≥ 1. -/
theorem tries_mono {α} : ∀ (t : Pg 0 α) {M N}, M ≤ N → t.Tries M → t.Tries N
  | .out _, _, _, _, _ => trivial
  | .press .., _, _, _, _ => trivial
  | .ask .., _, _, l, ⟨m, a, b⟩ => ⟨m, a.trans l, b⟩
theorem tries_ex {α} : ∀ t : Pg 0 α, ∃ M, t.Tries M
  | .out _ => ⟨0, trivial⟩
  | .press .. => ⟨0, trivial⟩
  | .ask _ k => by
    choose m h using fun a => tries_ex (k a)
    exact ⟨univ.sup m + 1, univ.sup m, by split <;> omega, fun a => tries_mono _ (le_sup (mem_univ a)) (h a)⟩
theorem tries_pos {α} {p k M} (h : (Pg.ask (3 :: p) k : Pg 0 α).Tries M) : 1 ≤ M := let ⟨_, a, _⟩ := h; le_trans (by simp) a
/-- Pg.Calls omits no call: every string of 128 bytes can be asked. -/
theorem calls_all {s : Str} (l : s.length = 128) : ∃ p, ∃ j : Fin 512, (j.1 < blocks p ∨ p.length = 128 ∧ j = 0 ∧ ∀ q, ∀ i < blocks q, call q i ≠ p) ∧ call p j = s := by
  by_cases h : ∃ q, ∃ i < blocks q, call q i = s
  · obtain ⟨q, i, b, e⟩ := h
    exact ⟨q, ⟨i, b.trans_le (by unfold blocks; split_ifs <;> omega)⟩, .inl b, e⟩
  · exact ⟨s, 0, .inr ⟨l, rfl, fun q i b e => h ⟨q, i, b, e⟩⟩, rfl⟩
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.table_nil
#print axioms ByteValidator.PlantedCases.holds_few
#print axioms ByteValidator.PlantedCases.overs
#print axioms ByteValidator.PlantedCases.tries_ex
