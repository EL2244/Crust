import ShallowCiphers.Background.Depth
import ShallowCiphers.Imported.Programs
import ShallowCiphers.Statements.BranchingPrograms

/-! # Three kinds of verifiers

An assignment for a 3-CNF formula is checked in logarithmic depth, and a function of logarithmic depth has a branching
program of polynomial size. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

/-! ## From depth to branching programs (Lemma 9.6) -/

variable {α : Type} [Bits α] {f : α → F2} {B d : ℕ}

private theorem hasProgram_unary (h : HasProgram f B) (g : F2 → F2) : HasProgram (fun x => g (f x)) (B + 1) := by
  rcases F2.eq_zero_or_one (g 0 + g 1) with slope | slope
  · exact ((HasProgram.of_proj (.const (g 0))).mono (by omega)).congr fun x => by rw [F2.apply_eq g (f x), slope]; ring
  · exact (h.add_const (g 0)).congr fun x => by rw [F2.apply_eq g (f x), slope]; ring

theorem HasDepth.hasProgram (h : HasDepth f d) : HasProgram f (8 ^ d) := by
  induction h with
  | leaf wire => exact (HasProgram.of_proj fun _ => wire).mono (Nat.pow_pos (by omega))
  | @gate op f g d _ _ left right =>
    have pos : 0 < 8 ^ d := by positivity
    exact (((hasProgram_unary right (op 0)).add ((hasProgram_unary right fun b => op 0 b + op 1 b).mul left)).mono
      (by omega)).congr fun x => F2.apply_eq (op · (g x)) (f x)

theorem HasDepth.hasProgram_of_log {c n : ℕ} (h : HasDepth f (c * n.log2)) (pos : n ≠ 0) : HasProgram f (n ^ (3 * c)) :=
  h.hasProgram.mono <| le_of_eq_of_le (by rw [mul_assoc, pow_mul 2]; rfl) (two_pow_mul_log2_le pos (3 * c))

theorem shallow_verifiers_are_programs : Statements.ShallowVerifiersArePrograms := by
  rintro σ ⟨c, hard⟩
  refine ⟨3 * c, ?_⟩
  filter_upwards [hard, eventually_gt_atTop 0] with v ⟨p, short, Ver, shallow, hard⟩ pos
  exact ⟨p, short.trans (Nat.pow_le_pow_right pos (by omega)), Ver, shallow.hasProgram_of_log pos.ne', hard⟩

/-! ## 3-SAT -/

variable {v : ℕ}

/-- Whether the assignment satisfies the formula: a product with one factor for each possible clause. -/
def satisfies (z : (Literal v × Literal v × Literal v → F2) × Str v) : F2 :=
  ∏ C, if z.1 C = 1 → z.2 C.1.1 = C.1.2 ∨ z.2 C.2.1.1 = C.2.1.2 ∨ z.2 C.2.2.1 = C.2.2.2 then 1 else 0

theorem satisfiable_iff (clauses : Literal v × Literal v × Literal v → F2) :
    Satisfiable v clauses ↔ ∃ x, satisfies (clauses, x) = 1 := by
  simp only [satisfies, Fintype.prod_boole, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  exact exists_congr fun x => ⟨fun all C => all C.1 C.2.1 C.2.2, fun all p q r => all (p, q, r)⟩

theorem hasDepth_satisfies : HasDepth (satisfies (v := v)) (3 + (v.log2 + 2) * 3) := by
  refine .prod ?_ fun ⟨p, q, r⟩ => ?_
  · have literals : v * 2 ≤ 2 ^ (v.log2 + 2) := Nat.mul_le_mul_right 2 Nat.lt_log2_self.le
    rw [pow_mul]
    exact le_trans (le_of_eq (by simp; ring)) (Nat.pow_le_pow_left literals 3)
  · let Input := (Literal v × Literal v × Literal v → F2) × Str v
    have value (i d) : HasDepth (fun z : Input => z.2 i) d := .of_proj ((IsProj.apply i).comp IsProj.id.snd)
    have present : HasDepth (fun z : Input => z.1 (p, q, r)) 2 := .of_proj ((IsProj.apply _).comp IsProj.id.fst)
    refine (HasDepth.gate (fun a b => if a = 1 → b = 1 then 1 else 0) present
      (.gate (fun a b => if a = p.2 ∨ b = 1 then 1 else 0) (value p.1 1)
        (.gate (fun a b => if a = q.2 ∨ b = r.2 then 1 else 0) (value q.1 0) (value r.1 0)))).congr fun z => ?_
    by_cases z.2 p.1 = p.2 <;> by_cases z.2 q.1 = q.2 <;> by_cases z.2 r.1 = r.2 <;> simp [*]

theorem short_witnesses_of_three_sat {σ : ℝ} (hard : ThreeSatIsHard σ) : ShortWitnessesAreHard σ := by
  refine ⟨12, ?_⟩
  filter_upwards [hard, eventually_ge_atTop 8, tendsto_log2.eventually_ge_atTop 1] with v hard large log_pos
  obtain ⟨write, free⟩ := exists_isRenaming (Literal v × Literal v × Literal v → F2)
  have shallow := hasDepth_satisfies.comp_proj (free.proj_symm.prodMap .id)
  refine ⟨_, ?_, _, shallow.mono (by omega),
    fun ⟨A, size, decides⟩ => hard ⟨_, size.comp_proj free.proj, fun clauses => ?_⟩⟩
  · simp only [len_fun, len_F2, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    monomial_bound large
  · simp only [decides, Prod.map_apply, Equiv.symm_apply_apply, satisfiable_iff]

end ShallowCiphers
