import ShallowCiphers.CircularSecurity.Generators
import ShallowCiphers.Imported.Hints
import BlockCiphers.SchemeSecurity.Background.Translation.SumsOfArithmeticCircuits
import CircuitMinimization.Sums

/-! # A solver computes sums (Theorem 9.18)

The reduction of Section 11 is formalized in `CircuitMinimization.Sums`, in the more general form that the paper on circuit
minimization (note 000075) needs: the public string need not be pseudorandom, and the summand is any arithmetic circuit of low degree.
Here it is specialized. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography

namespace Generator
variable {l N t B L : ℕ}

/-- An output can be computed from a list of the t public bits that it reads. -/
theorem exists_view (G : Generator l N t B L) (i : Fin N) :
    ∃ (view : Str G.publicLength → Str t) (fill : Str t → Str G.publicLength),
      IsProj view ∧ IsProj fill ∧ ∀ z, G.output i (z.1, fill (view z.2)) = G.output i z := by
  obtain ⟨read, few, depends⟩ := G.reads_few i
  obtain ⟨place⟩ : Nonempty (read ↪ Fin t) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  refine ⟨fun χ => Function.extend place (fun j => χ j) 0, fun y j => if h : j ∈ read then y (place ⟨j, h⟩) else 0,
    by fun_prop, by fun_prop, fun z => depends z.1 fun j (mem : j ∈ read) => ?_⟩
  simp only [dite_eq_left mem, place.injective.extend_apply]

/-- If the outputs and the public string look uniform together, then the outputs look uniform given the public string. This
costs one level, and drawing the seed from uniform coins costs another. -/
theorem givenPublicString (G : Generator l (2 ^ L) t t (L + 2)) : Nonempty (CircuitMinimization.Generator l t L) := by
  choose view fill view_free fill_free same using G.exists_view
  obtain ⟨r, seed, -, close⟩ := exists_uniform_coins G.seed (ε := 1 / 2 ^ (L + 2)) (by positivity)
  have together := (close.map _).indist.trans G.pseudorandom
  rw [← unif_prod_unif] at together
  have given := (together.prod_map_fst.map_proj (f := fun x => (fun i => view i x.1, x.2))
    ((IsProj.pi view_free).prodMap .id)).mono (δ := 1 / 2 ^ L) (Nat.pow_le_pow_right two_pos (L.le_add_right 2))
    (le_of_eq (by ring))
  refine ⟨{
    Ω := .of (Fin (r + 1))
    key ω := (seed ω).1
    seed ω i := view i (seed ω).2
    output i z := G.output i (z.1, fill i z.2)
    circuit i := BlockCiphers.Standard.hasCirc_iff.2 ((G.size i).comp_proj (IsProj.id.prodMap (fill_free i)))
    program i first := hasProgram_iff.1 ((G.program i first).comp_proj (IsProj.id.prodMap (fill_free i)))
    random := ?_ }⟩
  simp only [CircuitMinimization.PseudorandomGiven, same, ← Law.toPke_law]
  rw [BlockCiphers.Standard.indist_iff, law_prod]
  exact given

end Generator

theorem solvers_compute_sums : Statements.SolversComputeSums := by
  obtain ⟨C, C_pos, reduction⟩ := CircuitMinimization.hints_compute_sums
  refine ⟨16 * C, fun u L Δ v l p M u_pos u_le Δ_pos square ⟨G⟩ long short p_le program hard => ?_⟩
  have room : C * (L + 1) + 2 ≤ 16 * C * L := by linarith [Nat.le_mul_of_pos_right C (u_pos.trans u_le)]
  have smaller : 2 ^ (C * (L + 1)) ≤ 2 ^ (16 * C * L) := Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨G⟩ := (G.weaken smaller le_rfl le_rfl room).givenPublicString
  -- The condition on u² implies that v and Δ are small.
  have linear : 16 * C * (u + v) * Δ ≤ u ^ 2 := (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) Δ)).trans square
  have Δ_le : C * (Δ * 16) ≤ u := Nat.le_of_mul_le_mul_right (by linarith [Nat.zero_le (C * v * Δ)]) u_pos
  have v_le : v ≤ (2 ^ Δ) ^ 2 := by
    refine le_trans (le_trans ?_ linear) (Nat.pow_le_pow_left (by linarith [Nat.le_mul_of_pos_left L C_pos]) 2)
    linarith [Nat.le_mul_of_pos_left v (Nat.mul_pos C_pos Δ_pos), Nat.zero_le (C * u * Δ)]
  refine .of_strings (by_contra fun solver => ?_)
  have easy := reduction (v := v) (Δ₂ := Δ * 16) G u_pos (by omega) Δ_pos le_rfl Δ_le
    (by linarith [Nat.zero_le (C * (u + v) * Δ ^ 3)]) (by linarith) short solver
  -- A branching program is an arithmetic circuit of polynomial size and degree.
  refine hard (HasCirc.mono (BlockCiphers.Standard.hasCirc_iff.1 <|
    Pke.Kdm.hasCirc_sum_of_sumsEasy easy (hasProgram_iff.1 program).hasArith fun T le => le.trans ?_) smaller)
  have large : 2 ≤ 2 ^ Δ := Nat.pow_le_pow_right two_pos Δ_pos
  simp only [Pke.len_prod, Pke.len_fun, Pke.len_F2, Fintype.card_fin, pow_mul]
  generalize 2 ^ Δ = B at *
  monomial_bound large

end ShallowCiphers
