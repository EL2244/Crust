import OneWayHelp.Protocol.Basic

/-!
# Making Eve supply the passwords

Lemma 8.6 of the paper. Suppose that Eve almost always finds the shared key of the basic protocol. If we pass off the
challenger's session as a side session, once for each cell, she tells us its whole table. With these passwords we
collect the safe blocks, encrypt them, fill the other places with random strings, and ask her for Bob's key. Either she
still finds it, or she has told the random strings from outputs of the generator.
-/

noncomputable section
namespace OneWayHelp.Basic
open Complexity Cryptography

set_option synthInstance.maxSize 1024

variable {κ : Param} (Z : Helper κ) (G : Password κ → Block κ) (Eve : View κ → Law (SharedKey κ))

/-- The probability that Eve finds Bob's output. -/
def success : ℝ := (law (protocol Z G).run).ex fun s => (Eve s.1).pr (· = s.2)

/-! ## The two adversaries -/

/-- Eve's guess at one cell of a table, beside a fresh main session. -/
def findCell (s : Session κ × Index κ) : Law (Option (Password κ)) :=
  (unif (Keys κ)).bind fun k => (Eve (view s (mainPart Z G k))).map fun key => key.1

/-- The paper's `Tab(σ)`. -/
def findTable (σ : Session κ) : Law (Table κ) := Law.pi fun j => findCell Z G Eve (σ, j)

/-- Eve's guess at Bob's secret key, beside a fresh side session. -/
def findKey (w : MainPart κ) : Law (KeyB κ) :=
  (unif (Keys κ)).bind fun k' => (Eve (view (sidePart Z k') w)).map fun key => key.2

/-- The last move of the adversary in the helper's game, after its guess at the table has opened some blocks. -/
def lastMove (c : Session κ × Reply κ) (guess : Table κ) (opened : Index κ → Option (Block κ)) : Law (KeyB κ) :=
  (unif (Index κ → Block κ)).bind fun y =>
    findKey Z Eve (c.1, fun j => (opened j).elim (y j) fun x => x + G ((guess j).getD 0), c.2)

/-- The probability that this adversary wins. -/
def winRate : ℝ :=
  (unif (Keys κ)).ex fun k => (findTable Z G Eve (Z.session k.1 k.2)).ex fun guess =>
    (lastMove Z G Eve (Z.challenge k.1 k.2) guess (Z.opened k.1 k.2 guess)).pr (· = k.2)

/-- The main part of a transcript in which the blocks that `guess` does not open are padded with the strings `y`. -/
def padded (k : Keys κ) (guess : Table κ) (y : Index κ → Block κ) : MainPart κ :=
  (Z.session k.1 k.2,
    fun j => Z.block k.1 k.2 j + if guess j = some (Z.password k.1 k.2 j) then G (Z.password k.1 k.2 j) else y j,
    Z.message k.1 k.2)

/-- The distinguisher plays the whole game, with its input as the pads, and accepts if the adversary wins. -/
def distinguisher (y : Index κ → Block κ) : Law Bool :=
  (unif (Keys κ)).bind fun k => (findTable Z G Eve (Z.session k.1 k.2)).bind fun guess =>
    (findKey Z Eve (padded Z G k guess y)).map fun b => decide (b = k.2)

/-! ## The analysis -/

theorem ex_distinguisher (ν : Law (Index κ → Block κ)) : (ν.ex fun y => (distinguisher Z G Eve y).pr (· = true)) =
    (unif (Keys κ)).ex fun k => (findTable Z G Eve (Z.session k.1 k.2)).ex fun guess =>
      ν.ex fun y => (findKey Z Eve (padded Z G k guess y)).pr (· = k.2) := by
  simp only [distinguisher, Law.pr_bind, Law.pr_map, decide_eq_true_eq]
  exact (Law.ex_comm ..).trans (Law.ex_congr _ fun _ => Law.ex_comm ..)

/-- With uniform pads, the distinguisher sees the game as the adversary plays it. -/
theorem distinguisher_uniform :
    ((unif (Index κ → Block κ)).ex fun y => (distinguisher Z G Eve y).pr (· = true)) = winRate Z G Eve := by
  refine (ex_distinguisher ..).trans (Law.ex_congr _ fun k => Law.ex_congr _ fun guess => ?_)
  rw [lastMove, Law.pr_bind]
  refine (Law.ex_congr _ fun y => ?_).trans (ex_unif_comp (law_add_left (Z.block k.1 k.2)) _)
  refine congrArg (fun c => (findKey Z Eve (Z.session k.1 k.2, c, Z.message k.1 k.2)).pr (· = k.2)) (funext fun j => ?_)
  by_cases h : guess j = some (Z.password k.1 k.2 j) <;> simp [Helper.opened, h]

variable {Z} {θ : Session κ → Table κ} (h : Z.HasTables θ)
include h

theorem success_eq : success Z G Eve = (unif (Keys κ)).ex fun k' => (unif (Keys κ)).ex fun k =>
    (Eve (view (sidePart Z k') (mainPart Z G k))).pr (· = (θ (sidePart Z k').1 (sidePart Z k').2, k.2)) := by
  rw [success, ex_law, ex_secrets]
  exact Law.ex_congr _ fun k' => Law.ex_congr _ fun k => by rw [run_eq G h]

/-- The cell of a side session is uniform, so a union bound shows that Eve gets the whole table right. -/
theorem findTable_wrong_le :
    ((unif (Keys κ)).ex fun k => (findTable Z G Eve (Z.session k.1 k.2)).pr (· ≠ θ (Z.session k.1 k.2))) ≤
      (κ.val : ℝ) ^ 8 * (1 - success Z G Eve) := by
  let miss (s : Session κ × Index κ) : ℝ := (findCell Z G Eve s).pr (· ≠ θ s.1 s.2)
  have cells (σ : Session κ) :
      (findTable Z G Eve σ).pr (· ≠ θ σ) ≤ (κ.val : ℝ) ^ 8 * (unif (Index κ)).ex fun j => miss (σ, j) := by
    have card : (κ.val : ℝ) ^ 8 = Fintype.card (Index κ) := by
      rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [card, ← sum_eq_card_mul_ex_unif]
    refine (Law.pr_mono _ fun _ => Function.ne_iff.1).trans ((Law.pr_exists_le ..).trans_eq ?_)
    exact Finset.sum_congr rfl fun j _ => Law.pr_pi_apply (fun j => findCell Z G Eve (σ, j)) j (· ≠ θ σ j)
  have uniform : ((unif (Keys κ)).ex fun k => miss (sidePart Z k)) =
      (unif (Keys κ)).ex fun k => (unif (Index κ)).ex fun j => miss (Z.session k.1 k.2, j) :=
    congrArg (·.ex miss) h.uniformIndex
  refine (Law.ex_mono _ fun k => cells _).trans ?_
  rw [Law.ex_const_mul, ← uniform, success_eq G Eve h, ← (unif (Keys κ)).ex_const 1, ← Law.ex_sub]
  refine mul_le_mul_of_nonneg_left (Law.ex_mono _ fun k' => (Law.pr_not _ _).trans_le (sub_le_sub_left ?_ 1))
    (by positivity)
  simp only [findCell, Law.pr_bind, Law.pr_map]
  exact Law.ex_mono _ fun k => Law.pr_mono _ fun _ eq => congrArg Prod.fst eq

/-- With the true table and pseudorandom pads, Eve sees a real transcript, because the unsafe passwords are uniform. -/
theorem success_le_padded : success Z G Eve ≤ (unif (Keys κ)).ex fun k => (unif (Index κ → Password κ)).ex fun fresh =>
    (findKey Z Eve (padded Z G k (θ (Z.session k.1 k.2)) fun j => G (fresh j))).pr (· = k.2) := by
  let found : Session κ × KeyB κ × (Index κ → Block κ) × (Index κ → Password κ) → ℝ := fun (σ, b, x, p) =>
    (findKey Z Eve (σ, fun j => x j + G (p j),
      Z.reply (b, σ.1, fun j => (Z.req (b, σ.1) j).map fun _ => x j))).pr (· = b)
  calc success Z G Eve ≤ (unif (Keys κ)).ex fun k => (findKey Z Eve (mainPart Z G k)).pr (· = k.2) := by
        rw [success_eq G Eve h, Law.ex_comm]
        simp only [findKey, Law.pr_bind, Law.pr_map]
        exact Law.ex_mono _ fun _ => Law.ex_mono _ fun _ => Law.pr_mono _ fun _ eq => congrArg Prod.snd eq
    _ = (unif (Keys κ)).ex fun k => (unif (Index κ → Password κ)).ex fun fresh =>
        found (Z.session k.1 k.2, k.2, Z.block k.1 k.2, fun j => (θ (Z.session k.1 k.2) j).getD (fresh j)) :=
      congrArg (·.ex found) h.uniformPasswords
    _ = _ := Law.ex_congr _ fun k => Law.ex_congr _ fun fresh => by
      refine congrArg (fun c => (findKey Z Eve (Z.session k.1 k.2, c, Z.message k.1 k.2)).pr (· = k.2))
        (funext fun j => ?_)
      cases safe : θ (Z.session k.1 k.2) j with
      | none => simp [safe]
      | some p => simp [safe, h.safe k.1 k.2 j p safe]

/-- **Lemma 8.6.** The adversary's chance of winning and the distinguisher's advantage add up to at least `3 / 4`. -/
theorem wins_or_distinguishes (strong : 1 - 1 / (10 * (κ.val : ℝ) ^ 8) ≤ success Z G Eve) :
    3 / 4 ≤ winRate Z G Eve + ((((law G).iid (Index κ)).ex fun y => (distinguisher Z G Eve y).pr (· = true)) -
      (unif (Index κ → Block κ)).ex fun y => (distinguisher Z G Eve y).pr (· = true)) := by
  have mostly {X : Type} (ν : Law X) (x : X) {φ : X → ℝ} (h0 : ∀ y, 0 ≤ φ y) (h1 : φ x ≤ 1) :
      φ x ≤ ν.ex φ + ν.pr (· ≠ x) := by
    have miss : ν.pr (· ≠ x) = 1 - ν.mass x := ν.pr_not _
    linarith [ν.mass_mul_le_ex h0 x, mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (ν.mass_le_one x))]
  have accepts : success Z G Eve ≤ (((law G).iid (Index κ)).ex fun y => (distinguisher Z G Eve y).pr (· = true)) +
      (unif (Keys κ)).ex fun k => (findTable Z G Eve (Z.session k.1 k.2)).pr (· ≠ θ (Z.session k.1 k.2)) := by
    rw [ex_distinguisher, ← Law.ex_add, Law.iid, ← law_pi_eq_pi fun _ : Index κ => G]
    exact (success_le_padded G Eve h).trans <| Law.ex_mono _ fun k => mostly _ (θ (Z.session k.1 k.2))
      (φ := fun guess => (unif (Index κ → Password κ)).ex fun fresh =>
        (findKey Z Eve (padded Z G k guess fun j => G (fresh j))).pr (· = k.2))
      (fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..) (Law.ex_le_const _ fun _ => Law.pr_le_one ..)
  have cells := κ.one_le_cells
  have rare : (1 - success Z G Eve) * (10 * (κ.val : ℝ) ^ 8) ≤ 1 := (le_div_iff₀ (by linarith)).1 (by linarith)
  have tenth : 1 / (10 * (κ.val : ℝ) ^ 8) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [distinguisher_uniform]
  linarith [findTable_wrong_le G Eve h]

end OneWayHelp.Basic
