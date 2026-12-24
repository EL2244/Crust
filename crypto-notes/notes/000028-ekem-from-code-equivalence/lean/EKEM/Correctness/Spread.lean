import EKEM.Correctness.Rows
import EKEM.Background.Echelon

/-! # Small subcodes have few zeros

Two halves cut the positions into four quarters, and the first block is a fifth part. A codeword has about `half` zeros
to spend, so a subcode of dimension `d` cannot vanish on parts whose sizes add up to much more than `d * half`. This one
event contains all the unlikely events of Steps 1 and 4 in the proof of Proposition 10.3. -/

noncomputable section
namespace EKEM
open Matrix Module Finset

variable (A A' : Finset (Fin n))

/-- The quarter that contains the position `i`. -/
def quarterOf (i : Fin n) : Finset (Fin n) := {j | (j ∈ A ↔ i ∈ A) ∧ (j ∈ A' ↔ i ∈ A')}

/-- The sum, over the quarters, of the size of the quarter times the dimension of the part of `U` that vanishes on
it. -/
def zeroCount (U : Submodule F Word) : ℕ := ∑ i, finrank F ↥(U ⊓ vanishing (quarterOf A A' i))

/-- No small subcode has too many zeros. -/
def Spread (C : Submodule F Word) : Prop :=
  ∀ U ≤ C, U ≤ messageWords → finrank F U ≤ 6 →
    zeroCount A A' U + G * finrank F ↥(U ⊓ LinearMap.ker firstBlock) ≤ (half + κ) * finrank F U + 400

/-! ## The union bound

We count the bases of a subcode by their columns. -/

/-- For each quarter, and for the first block, the space in which the columns of `d` words lie. -/
abbrev Pattern (d : ℕ) : Type := (Bool × Bool → Code d) × Code d

namespace Pattern
variable {d : ℕ} (Q : Pattern d)

/-- The columns and the messages of `d` words with this pattern. -/
abbrev Columns : Type := (∀ i, Q.1 (i ∈ A, i ∈ A')) × ((Fin w → Q.2) × (Fin w → Q.2)) × (Fin d → Message)

def size : ℕ := ∑ i, finrank F (Q.1 (i ∈ A, i ∈ A')) + (G * finrank F Q.2 + κ * d)

theorem card_columns : Nat.card (Q.Columns A A') = 37 ^ Q.size A A' := by
  have sub (C : Code d) : Nat.card C = 37 ^ finrank F C := natCard_eq C
  simp only [Nat.card_prod, Nat.card_pi, sub, Nat.card_zmod, prod_pow_eq_pow_sum, size, G]
  simp only [sum_const, prod_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

variable {A A' Q}

def Columns.span (x : Q.Columns A A') : Submodule F Word :=
  .span F <| .range fun k : Fin d =>
    (fun i => (x.1 i).1 k, (fun i => (x.2.1.1 i).1 k, fun i => (x.2.1.2 i).1 k), messageVector (x.2.2 k))

theorem card_le (hd : d ≤ 6) : Nat.card (Pattern d) ≤ 37 ^ 180 := by
  have codes : Nat.card (Code d) ≤ 37 ^ 36 :=
    calc _ ≤ Nat.card (Fin d → Fin d → F) :=
          Nat.card_le_card_of_injective echelonRow fun C D h => by rw [← span_echelonRow C, h, span_echelonRow]
      _ = 37 ^ (d * d) := by simp [pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hd hd)
  calc _ = Nat.card (Code d) ^ 5 := by
        rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool × Bool)]; rfl
    _ ≤ (37 ^ 36) ^ 5 := Nat.pow_le_pow_left codes 5

/-- The zeros of a subspace confine the columns of its basis. -/
theorem exists_columns {U : Submodule F Word} (hU : U ≤ messageWords) (dim : finrank F U = d) :
    ∃ (Q : Pattern d) (x : Q.Columns A A'), x.span = U ∧
      Q.size A A' + zeroCount A A' U + G * finrank F ↥(U ⊓ LinearMap.ker firstBlock) ≤ (n + G + κ) * d := by
  obtain ⟨b, -, spans⟩ := U.exists_linearIndependent_span_eq dim
  choose K hK using fun k => mem_messageWords.1 (hU (spans ▸ Submodule.subset_span ⟨k, rfl⟩ : b k ∈ U))
  let columns (Z : Submodule F Word) : Code d := (Z.comap (Fintype.linearCombination F b)).perp
  have small (Z) : finrank F (columns Z) + finrank F ↥(U ⊓ Z) ≤ d := by
    have := Submodule.finrank_add_finrank_perp (Z.comap (Fintype.linearCombination F b))
    rw [Submodule.finrank_comap, Fintype.range_linearCombination, spans, Fintype.card_fin] at this
    change _ + finrank F (columns Z) = _ at this
    omega
  have mem (Z) (f : Word →ₗ[F] F) (zero : ∀ c ∈ Z, f c = 0) : (fun k => f (b k)) ∈ columns Z :=
    Submodule.mem_perp.2 fun x hx => by simpa [Fintype.linearCombination_apply, dotProduct] using zero _ hx
  let Z (q : Bool × Bool) := vanishing {j | (j ∈ A ↔ q.1) ∧ (j ∈ A' ↔ q.2)}
  have hZ (i) : Z (i ∈ A, i ∈ A') = vanishing (quarterOf A A' i) := by simp [Z, quarterOf]
  refine ⟨(fun q => columns (Z q), columns (LinearMap.ker firstBlock)),
    (fun i => ⟨_, mem (Z _) (LinearMap.proj i ∘ₗ .fst F _ _) fun c hc => by exact hc i (by simp)⟩,
      (fun i => ⟨_, mem _ (.proj i ∘ₗ .fst F _ _ ∘ₗ firstBlock) fun c hc => congrArg (·.1 i) hc⟩,
        fun i => ⟨_, mem _ (.proj i ∘ₗ .snd F _ _ ∘ₗ firstBlock) fun c hc => congrArg (·.2 i) hc⟩), K), ?_, ?_⟩
  · simp only [Columns.span, hK]
    exact spans
  · have total := sum_le_sum (s := univ) fun i _ => small (Z (i ∈ A, i ∈ A'))
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at total
    have count : zeroCount A A' U = ∑ i, finrank F ↥(U ⊓ Z (i ∈ A, i ∈ A')) := sum_congr rfl fun i _ => by rw [hZ]
    have := Nat.mul_le_mul_left G (small (LinearMap.ker firstBlock))
    rw [count, size]
    dsimp only
    linarith

end Pattern

theorem pr_not_spread : (uniformMatrix.pr fun T => ¬ Spread A A' (matrixCode T)) ≤ 7 / 37 ^ 200 := by
  let Event {d} (Q : Pattern d) (T) := Q.size A A' + 401 ≤ d * R ∧
    ∃ x : Q.Columns A A', (x.span ≤ messageWords ∧ finrank F x.span = d) ∧ x.span ≤ matrixCode T
  have one {d} (hd : d ≤ 6) (Q : Pattern d) : uniformMatrix.pr (Event Q) ≤ 1 / (37 ^ 180 * 37 ^ 200) := by
    by_cases few : Q.size A A' + 401 ≤ d * R
    swap
    · exact (Law.pr_eq_zero _ fun T h => few h.1).trans_le (by positivity)
    refine (Law.pr_mono _ fun T h => h.2).trans ((pr_exists_le_natCard (p := 1 / 37 ^ (Q.size A A' + 180 + 200)) _
      fun x => ?_).trans (le_of_eq ?_))
    · by_cases hx : x.span ≤ messageWords ∧ finrank F x.span = d
      swap
      · exact (Law.pr_eq_zero _ fun T h => hx h.1).trans_le (by positivity)
      refine (Law.pr_mono _ fun T h => h.2).trans
        ((pr_le_matrixCode (fun u hu => x_eq_zero_of_mem_messageWords (hx.1 hu)) hx.2).trans ?_)
      have : (d + 1).choose 2 ≤ 21 := Nat.choose_le_choose 2 (Nat.succ_le_succ hd)
      rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
      exact pow_le_pow_right₀ (by norm_num) (by linarith)
    · rw [Q.card_columns, Nat.cast_pow, Nat.cast_ofNat, pow_add, pow_add, mul_assoc, mul_one_div,
        div_mul_cancel_left₀ (by positivity), one_div]
  refine (Law.pr_mono _ (E' := fun T => ∃ (d : Fin 7) (Q : Pattern d), Event Q T) fun T h => ?_).trans
    ((Law.pr_exists_le_card_mul_const _ (p := 1 / 37 ^ 200) fun d => ?_).trans (by norm_num))
  · simp only [Spread, not_forall, not_le] at h
    obtain ⟨U, le, hU, small, many⟩ := h
    obtain ⟨Q, x, spans, size⟩ := Pattern.exists_columns (A := A) (A' := A') hU rfl
    refine ⟨⟨finrank F U, by omega⟩, Q, ?_, x, by rw [spans]; exact ⟨⟨hU, rfl⟩, le⟩⟩
    have : (n + G + κ) * finrank F U = (half + κ) * finrank F U + finrank F U * R := by simp only [n, G, R]; ring
    change Q.size A A' + 401 ≤ finrank F U * R
    omega
  · have card : (Nat.card (Pattern d) : ℝ) ≤ 37 ^ 180 := by exact_mod_cast Pattern.card_le d.is_le
    exact (pr_exists_le_natCard _ (one d.is_le)).trans
      ((mul_le_mul_of_nonneg_right card (by positivity)).trans (by norm_num))

end EKEM
