import EarlyWarning.Hybrid.Finders
import EarlyWarning.Security.Simulators

/-!
# From an attack on one attempt to an algorithm that lists the secret

In the *ideal game* an attacker is shown `pk` and `ct₀`, with a uniform tag and key that are independent of `F`. The algorithm
`B` of Section 9.3 runs the attacker in this way, and lists the polynomials in its queries. It also lists one guess, which it
reads from the attacker's output, so that it serves in Section 9.4 as well. The best seed is built into it.
-/

noncomputable section
namespace EarlyWarning
open scoped Classical

/-- The two messages of an attempt, and a key. -/
abbrev Shown := PublicKey × Ciphertext × Key

/-- What is shown of the point `(pk, ct₀, P)`, with a given tag and key. -/
def shown (p : HashInput) (hash : Tag × Key) : Shown := (p.1, (p.2.1, hash.1), hash.2)

theorem Hashes.withMatrix_G (O : Hashes) (seed : Seed) (B : Square) : (O.withMatrix seed B).G seed = B :=
  funext₂ fun _ _ => ite_eq_left rfl

theorem isPart_matrix (seed : Seed) : IsPart (fun O : Hashes => O.G seed) fun O => O.withMatrix seed := by
  refine ⟨fun O => O.withMatrix_G seed, fun O => ?_, fun O B B' => ?_⟩ <;>
    refine Prod.ext (funext fun ⟨seed', i, j⟩ => ?_) rfl <;> by_cases h : seed' = seed <;> simp [Hashes.withMatrix, Hashes.G, h]

/-- The matrix of an attempt can be drawn after the rest of the hash functions. -/
theorem AttemptCoins.ex_matrix_last (c : AttemptCoins) (φ : Hashes → HashInput → ℝ) :
    ((unif Hashes).ex fun O => φ O (c.point O)) =
      (unif Hashes).ex fun O => (unif Square).ex fun B => φ (O.withMatrix c.seed B) (c.pointAt B) := by
  conv_lhs => rw [← law_id, (isPart_matrix c.seed).law_eq]
  simp only [Law.ex_bind, ex_law, point, Hashes.withMatrix_G]

/-- Draw a uniform value, run a routine, and accept if it raises its flag or its guess is the secret. -/
theorem Samples.draw_and_compare {ops} {Z H X β P : Type} [Words Z] [Words H] [Words X] [Words β] [Words P]
    [Residues H] [Finite H] [Nonempty H] [Residues P] [DecidableEq P] {run : X → Law (β × Bool)} {T : ℝ}
    (time : Samples ops run T) {input : Z × H → X} {guess : β → P} {secret : Z → P}
    (hinput : IsWiring input) (hguess : IsWiring guess) (hsecret : IsWiring secret) :
    Samples ops (fun z => (unif H).bind fun h => (run (input (z, h))).map fun r => decide (guess r.1 = secret z) || r.2)
      (T + 2 * size H + 4 * size P + 26) := by
  have verdict := Computes.ite (c := fun y : Z × β × Bool => guess y.2.1 = secret y.1)
    (.decideEq (hguess.comp IsWiring.id.snd.fst).computes (hsecret.comp IsWiring.id.fst).computes) (IsWiring.const true).computes
    IsWiring.id.snd.snd.computes
  refine ((((Samples.unif H).bind (g := fun z h => run (input (z, h))) (time.comp_wiring input hinput)).map
    (g := fun z r => if guess r.1 = secret z then true else r.2) verdict).mono ?_).congr fun z => by simp
  rw [size_bool, Nat.cast_one]
  linarith

namespace Simulator

variable {ops : Set (ℕ → ℕ → ℕ)} {β : Type} [Words β] {A : Hashes → Shown → Law β} {Q T : ℝ} (S : Simulator ops A Q T)
  (guess : β → Secret)

/-- The probability, in the ideal game, that the attacker guesses the secret of the point `p` or asks for `F` at `p`. -/
def lists (O : Hashes) (p : HashInput) : ℝ :=
  (unif (Tag × Key)).ex fun hash => (S.logged O (shown p hash)).pr fun r => guess r.1 = p.2.2 ∨ p ∈ r.2

/-- The attacker is not shown the polynomial, so it has one list for all of them. -/
theorem sum_lists_le (O : Hashes) (pk : PublicKey) (body : Body) : ∑ P, S.lists guess O (pk, body, P) ≤ Q + 1 := by
  simp only [lists, shown]
  rw [← Law.ex_sum]
  refine Law.ex_le_const _ fun hash => ?_
  generalize (Finset.univ : Finset Secret) = all
  rw [← Law.ex_card_filter]
  refine Law.ex_le_const_support _ fun r hr => le_trans ?_ (add_le_add (S.few _ _ r hr) le_rfl)
  rw [← Nat.cast_succ]
  refine Nat.cast_le.2 ((Finset.card_le_card (t := insert (guess r.1) (r.2.image (·.2.2))) fun P hP => ?_).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)))
  exact Finset.mem_insert.2 ((Finset.mem_filter.1 hP).2.imp Eq.symm fun h => Finset.mem_image.2 ⟨_, h, rfl⟩)

/-- The algorithm `B`, for a fixed seed. -/
def finder (seed : Seed) : Finder := fun z =>
  let p : HashInput := ((seed, z.2.1), z.2.2)
  (unif (Tag × Key)).bind fun hash =>
    (runAndWatch S.logged seed (shown p hash, z.1, p)).map fun r => decide (guess r.1 = z.2.2.2) || r.2

theorem pr_finder (seed : Seed) (B : Square) (b : Vectors) (body : Body) (P : Secret) :
    (S.finder guess seed (B, b, body, P)).pr (· = true) =
      (unif Hashes).ex fun O => S.lists guess (O.withMatrix seed B) ((seed, b), body, P) := by
  simp only [finder, runAndWatch, lists, Law.pr_bind, Law.pr_map, Bool.or_eq_true, decide_eq_true_eq]
  exact Law.ex_comm _ _ _

theorem finder_listsAtMost (seed : Seed) : (S.finder guess seed).ListsAtMost (Q + 1) := fun B b body => by
  simp only [pr_finder]
  rw [← Law.ex_sum]
  exact Law.ex_le_const _ fun O => S.sum_lists_le guess _ _ _

theorem ex_finder_finds (v : ℕ) : ((unif Seed).ex fun seed => (S.finder guess seed).finds v) =
    (attemptCoins v).ex fun c => (unif Hashes).ex fun O => S.lists guess O (c.point O) := by
  simp only [AttemptCoins.ex_matrix_last _ (S.lists guess)]
  simp only [Finder.finds, pr_finder, Law.ex_comm (unif Square), attemptCoins, Law.ex_bind, Law.ex_map, AttemptCoins.pointAt]

variable {guess}

/-- Beyond the simulation, `B` draws a tag and a key, and compares two polynomials. -/
theorem samples_finder (wiring : IsWiring guess) (seed : Seed) : Samples ops (S.finder guess seed) (T + 2 ^ 8) := by
  have z : IsWiring fun z : (Square × Vectors × Body × Secret) × Tag × Key => z := .id
  have pk := (IsWiring.const seed).prodMk z.fst.snd.fst
  have ct := z.fst.snd.snd.fst.prodMk z.snd.fst
  have key := z.snd.snd
  have matrix := z.fst.fst
  have point := pk.prodMk z.fst.snd.snd
  have input := (pk.prodMk (ct.prodMk key)).prodMk (matrix.prodMk point)
  refine ((S.samples seed).draw_and_compare input wiring IsWiring.id.snd.snd.snd).mono ?_
  rw [size_secret]
  simp only [size_prod, size_fun, size_fin, Fintype.card_fin]
  push_cast
  linarith

/-- Some finder does as well as the attacker does in the ideal game. -/
theorem exists_finder (wiring : IsWiring guess) (v : ℕ) : ∃ B : Finder, Samples ops B (T + 2 ^ 8) ∧ B.ListsAtMost (Q + 1) ∧
    ((attemptCoins v).ex fun c => (unif Hashes).ex fun O => S.lists guess O (c.point O)) ≤ B.finds v := by
  obtain ⟨seed, best⟩ := (unif Seed).exists_ex_le fun seed => (S.finder guess seed).finds v
  exact ⟨_, S.samples_finder wiring seed, S.finder_listsAtMost guess seed, (S.ex_finder_finds guess v).ge.trans best⟩

end Simulator
end EarlyWarning
