import OneWayHelp.Definitions.Helper
import Shared.Probability.Uniform

/-!
# Two inversions break the helper

The attack of Section 3.2, against any implementation. Eve first finds keys with Bob's public key, one for each column,
and reads off the table. That opens the safe blocks. She then finds a key of Bob that fits all that she has seen.

The paper samples almost uniform preimages. Any preimages will do: every key with the right public key shows a true
column, and Bob's key is almost always the only one that gives his reply.
-/

noncomputable section
namespace OneWayHelp

/-- The probability that `ν`, given the public string of a puzzle, outputs an impossible solution. -/
def failureRate {Y K : Type} (μ : Law (Y × K)) (ν : Y → Law K) : ℝ :=
  μ.ex fun p => (ν p.1).pr fun k => (p.1, k) ∉ μ.support

/-- All that the challenger sends. -/
abbrev GameView (κ : Param) : Type := (Session κ × Reply κ) × (Index κ → Option (Block κ))

namespace Helper
variable {κ : Param} (Z : Helper κ) {θ : Session κ → Table κ}

/-! ## The first inversion -/

/-- Find a secret key of Bob, given its public key and column index. -/
def keyPuzzle : Law ((PublicKey κ × Line κ) × KeyB κ) := law fun b => (Z.genB b, b)

/-- Solve that puzzle for each column, and put the columns together. -/
def readTable (ν : PublicKey κ × Line κ → Law (KeyB κ)) (σ : Session κ) : Law (Table κ) :=
  (Law.pi fun c => ν (σ.2, c)).map fun keys j => Z.col (keys j.2, σ.1) j.1

variable {Z} in
theorem HasTables.pr_readTable_ne (h : Z.HasTables θ) (ν : PublicKey κ × Line κ → Law (KeyB κ)) :
    ((unif (KeyA κ × KeyB κ)).ex fun k => (Z.readTable ν (Z.session k.1 k.2)).pr (· ≠ θ (Z.session k.1 k.2))) ≤
      (κ.val ^ 4 : ℕ) * failureRate Z.keyPuzzle ν := by
  let miss (y : PublicKey κ × Line κ) : ℝ := (ν y).pr fun b => (y, b) ∉ Z.keyPuzzle.support
  have union (a : KeyA κ) (b : KeyB κ) :
      (Z.readTable ν (Z.session a b)).pr (· ≠ θ (Z.session a b)) ≤ ∑ c, miss (Z.pkB b, c) := by
    refine (Law.pr_map ..).trans_le (le_trans (Law.pr_mono _ fun keys wrong => ?_)
      ((Law.pr_exists_le _ fun c (keys : Line κ → KeyB κ) => ((Z.pkB b, c), keys c) ∉ Z.keyPuzzle.support).trans_eq
        (Finset.sum_congr rfl fun c _ =>
          Law.pr_pi_apply (fun c => ν (Z.pkB b, c)) c fun b' => ((Z.pkB b, c), b') ∉ Z.keyPuzzle.support)))
    refine not_forall.1 fun found => wrong (funext fun j => ?_)
    obtain ⟨_, same⟩ := mem_support_law.1 (found j.2)
    obtain ⟨generates, rfl⟩ := Prod.mk.inj same
    simpa only [session, pkB, generates] using h.col a (keys j.2) j.1
  -- The column index is uniform given the session.
  have uniform := congrArg (·.ex fun p => miss (p.1.2, p.2.2)) h.uniformIndex
  refine (Law.ex_mono _ fun k : KeyA κ × KeyB κ => union k.1 k.2).trans_eq ?_
  simp only [sum_eq_card_mul_ex_unif, Fintype.card_fin, Law.ex_const_mul]
  simp only [Law.ex_prod, ex_law, ex_unif_pair, session, cell, Law.ex_const] at uniform
  simp only [ex_unif_pair, Law.ex_const]
  exact congrArg _ uniform.symm

/-! ## The second inversion -/

/-- Find Bob's secret key, given the view of an adversary who guesses the passwords in the way `guess`. -/
def viewPuzzle (guess : Session κ → Law (Table κ)) : Law (GameView κ × KeyB κ) :=
  (unif (KeyA κ × KeyB κ)).bind fun k =>
    (guess (Z.session k.1 k.2)).map fun θ' => ((Z.challenge k.1 k.2, Z.opened k.1 k.2 θ'), k.2)

/-- Another key of Bob has the same public key and gives the same reply. -/
def Ambiguous (a : KeyA κ) (b : KeyB κ) : Prop := ∃ b' ≠ b, Z.pkB b' = Z.pkB b ∧ Z.message a b' = Z.message a b

variable {Z}

/-- Of two such keys, Alice recovers at most one. -/
theorem HasTables.pr_ambiguous (h : Z.HasTables θ) :
    (unif (KeyA κ × KeyB κ)).pr (fun k => Z.Ambiguous k.1 k.2) ≤ 2 * (1 / 2 ^ (κ.val / 2)) := by
  classical
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.correct zero_le_two)
  rw [pr_unif_prod, pr_unif_prod, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun a => ?_
  let Right (b : KeyB κ) : Prop := Z.dec (a, Z.pkB b, Z.message a b) = some b
  have twins : (unif (KeyB κ)).pr (fun b => Z.Ambiguous a b ∧ Right b) ≤ (unif (KeyB κ)).pr (¬Right ·) := by
    rw [pr_unif, pr_unif]
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card_of_surjOn
      (fun b' => (Z.dec (a, Z.pkB b', Z.message a b')).getD b') fun b hb => ?_)) (Nat.cast_nonneg _)
    obtain ⟨⟨b', ne, key, reply⟩, right⟩ := (Finset.mem_filter.1 hb).2
    have decodes : Z.dec (a, Z.pkB b', Z.message a b') = some b := by rwa [key, reply]
    exact ⟨b', by simp [Right, decodes, ne.symm]⟩
  rw [two_mul]
  exact (Law.pr_le_add _ fun b ambiguous => (em (Right b)).imp_left (And.intro ambiguous)).trans
    (add_le_add twins le_rfl)

/-- A key of Bob that fits a view with all the safe blocks gives the reply of that view, since it requires no others. -/
theorem HasTables.ambiguous_of_view (h : Z.HasTables θ) {a a' : KeyA κ} {b b' : KeyB κ} {θ' : Table κ} (ne : b' ≠ b)
    (challenge : Z.challenge a' b' = Z.challenge a b) (opened : Z.opened a' b' θ' = Z.opened a b (θ (Z.session a b))) :
    Z.Ambiguous a b := by
  obtain ⟨sameSession, reply⟩ := Prod.mk.inj challenge
  obtain ⟨keyA, keyB⟩ := Prod.mk.inj sameSession
  refine ⟨b', ne, keyB, Eq.trans ?_ reply⟩
  rw [message, message, ← keyA]
  refine congrArg (fun x => Z.reply (b', Z.pkA a', x)) (funext fun j => Option.map_congr fun p required => ?_)
  have safe := sameSession ▸ h.required a' b' j p required
  have shown : Z.opened a' b' θ' j = some (Z.block a b j) := by
    rw [opened, Helper.opened, ite_eq_left (by rw [safe, h.safe a b j p safe])]
  rw [Option.some.inj (Option.ite_none_right_eq_some.1 shown).2, block, block, keyB]

/-- **The attack.** Eve loses only if she misreads the table, or the second inversion fails, or Bob's key is
ambiguous. -/
theorem HasTables.le_pr_finds (h : Z.HasTables θ) (first : PublicKey κ × Line κ → Law (KeyB κ))
    (second : GameView κ → Law (KeyB κ)) :
    1 - (κ.val ^ 4 : ℕ) * failureRate Z.keyPuzzle first - failureRate (Z.viewPuzzle (Z.readTable first)) second -
        2 * (1 / 2 ^ (κ.val / 2)) ≤
      (Z.viewPuzzle (Z.readTable first)).ex fun p => (second p.1).pr (· = p.2) := by
  classical
  let μ := Z.viewPuzzle (Z.readTable first)
  have each (k : KeyA κ × KeyB κ) (θ' : Table κ) : 1 ≤ (if θ' ≠ θ (Z.session k.1 k.2) then 1 else 0) +
      (if Z.Ambiguous k.1 k.2 then 1 else 0) +
      ((second (Z.challenge k.1 k.2, Z.opened k.1 k.2 θ')).pr
          (fun b' => ((Z.challenge k.1 k.2, Z.opened k.1 k.2 θ'), b') ∉ μ.support) +
        (second (Z.challenge k.1 k.2, Z.opened k.1 k.2 θ')).pr (· = k.2)) := by
    by_cases lucky : θ' = θ (Z.session k.1 k.2) ∧ ¬Z.Ambiguous k.1 k.2
    · obtain ⟨rfl, unique⟩ := lucky
      refine le_add_of_nonneg_of_le (by simp [unique]) ((Law.pr_true _).ge.trans (Law.pr_le_add _ fun b' _ => ?_))
      refine imp_iff_not_or.1 fun possible => not_not.1 fun ne => unique ?_
      obtain ⟨k', -, possible⟩ := Law.mem_support_bind.1 possible
      obtain ⟨θ', -, same⟩ := Law.mem_support_map.1 possible
      obtain ⟨view, rfl⟩ := Prod.mk.inj same
      exact h.ambiguous_of_view ne (Prod.mk.inj view).1 (Prod.mk.inj view).2
    · refine le_add_of_le_of_nonneg ?_ (add_nonneg (Law.pr_nonneg _ _) (Law.pr_nonneg _ _))
      split_ifs with table _ unique <;> first | exact (lucky ⟨not_not.1 table, unique⟩).elim | norm_num
  have mean := (unif (KeyA κ × KeyB κ)).const_le_ex fun k =>
    (Z.readTable first (Z.session k.1 k.2)).const_le_ex (each k)
  simp only [Law.ex_add, Law.ex_const, ← Law.pr_eq] at mean
  change 1 ≤ _ + _ + (failureRate μ second + μ.ex fun p => (second p.1).pr (· = p.2)) at mean
  linarith [h.pr_readTable_ne first, h.pr_ambiguous]

end Helper
end OneWayHelp
