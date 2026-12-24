import ShallowCiphers.CircularSecurity.Verifiers
import ShallowCiphers.Formulas.Universal
import ShallowCiphers.Statements.Generators

/-! # Generators from pseudorandom formulas

The description of a pseudorandom formula is a short key for its table. The distribution of the key is arbitrary, which
does no harm, since the reductions are non-uniform and have their random choices built in. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

/-- One may drop outputs, lower the level, and allow larger sizes. -/
def Generator.weaken {l N N' t t' B B' L L' : ℕ} (G : Generator l N t B L) (fewer : N' ≤ N) (size : t ≤ t')
    (program : B ≤ B') (level : L' ≤ L) : Generator l N' t' B' L' where
  publicLength := G.publicLength
  seed := G.seed
  output i := G.output (i.castLE fewer)
  size _ := (G.size _).mono size
  reads_few _ := (G.reads_few _).imp fun _ h => ⟨h.1.trans size, h.2⟩
  program i first := (G.program (i.castLE fewer) first).mono program
  pseudorandom := by
    have kept := G.pseudorandom.map_proj (f := fun x => (x.1, fun i : Fin N' => x.2 (i.castLE fewer))) (by fun_prop)
      (law_pair_unif law_id fun _ => law_restrict (Fin.castLE_injective fewer))
    exact Indist.mono kept (Nat.pow_le_pow_right two_pos level) (one_div_pow_le_one_div_pow_of_le one_le_two level)

/-- The generator outputs the table of a formula on u^c variables, and needs no public string. -/
theorem formulas_give_generators : Statements.FormulasGiveGenerators := by
  intro formulas η η_pos c c_pos
  obtain ⟨d, keyed⟩ := formulas_have_short_keys formulas 1
  have small : ∀ᶠ u : ℕ in atTop, (u ^ c) ^ (3 * (d + 1)) ≤ expSize η u := by growth
  filter_upwards [(tendsto_pow_atTop (α := ℕ) (n := c) (by omega)).eventually (keyed.and (eventually_gt_atTop 0)), small]
    with u keyed small
  generalize u ^ c = n at *
  obtain ⟨⟨l, short, Φ, shallow, keys, table⟩, pos⟩ := keyed
  have room : n ^ d ≤ n ^ (3 * (d + 1)) := Nat.pow_le_pow_right pos (by omega)
  have point : Fin (2 ^ n) ≃ Str n := Fintype.equivOfCardEq (by simp)
  have entry (i) : HasDepth (fun z : Str (n ^ (3 * (d + 1))) × Str 0 => Φ (resize _ l z.1, point i)) (d * n.log2) :=
    shallow.comp_proj (by fun_prop)
  have outputs := (table.map_proj (by fun_prop) (law_restrict point.injective)).map_proj
    (f := fun y => ((0 : Str 0), y)) (by fun_prop)
    (law_bijective ⟨Prod.mk_right_injective _, fun y => ⟨y.2, Prod.ext (Subsingleton.elim ..) rfl⟩⟩)
  exact ⟨_, _, Nat.le_self_pow (by omega) n, le_rfl, small, ⟨{
    publicLength := 0
    seed := keys.map fun k => (resize l _ k, 0)
    output i z := Φ (resize _ l z.1, point i)
    size i := (entry i).hasCirc.mono (by have := two_pow_mul_log2_le pos.ne' d; omega)
    reads_few _ := ⟨∅, by simp, fun _ _ _ _ => rfl⟩
    program i _ := ((entry i).mono (Nat.mul_le_mul_right _ d.le_succ)).hasProgram_of_log pos.ne'
    pseudorandom := by simpa only [Law.map_map, resize_resize (short.trans room), pow_one] using outputs }⟩⟩

end ShallowCiphers
