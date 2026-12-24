import Vrf.Lattice.Main
import Vrf.Lattice.Witness.Broken
import Vrf.Lattice.Witness.Pins
/-! # Witnesses at the four sets: honest runs pass the whole guard and verify -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common Quantum Vrf.Core
variable (P : Params)

/-- An honest run. Its last attempt ends in a state within the bound that passes the whole guard, the proof is the state's body with the claim,
and Verify accepts it with the output of Evaluate. -/
def passes (rule : Rule) (x : Input) (rnd : Seed) : Hashing P Prop := do
  let k ← keygen P; let s ← hash P k.1 x 0 []; let r ← prove rule k.2 x rnd
  let o ← evaluate P k.2 x; let v ← verify P k.1 x (r.1.getD [])
  pure (v = some o ∧ ∃ y body claim, r.2.2.2.getLast? = some (.passed y (some body)) ∧ r.1 = some (body ++ claim) ∧
    Bounded y ∧ Guard y k.2.K k.2.K7 (inputVec P s) claim)
def Passes (e : ℕ) : Prop := ∀ rule, Precise P rule → ∀ x rnd, 1 - 1 / 2 ^ e ≤ (rom P).Pr (passes P rule x rnd)
/-- The event of `rate` occurs: for any secrets, under some matrices and b, each admissible claim has a state with a body. -/
def Met : Prop := ∀ S : Secrets P, ∃ A A7 b, ∀ claim, ClaimOk P claim → ∃ y : State P,
  Bounded y ∧ Guard y (.make A S) (.make A7 S) b claim ∧ (encode P.tables (.make A S) y.1 y.2.1 y.2.2.1 y.2.2.2).isSome
/-- Proofs with a free byte are altered by one request. -/
def Mauled (e : ℕ) : Prop := ∀ rule, Precise P rule → ∀ x rnd,
  1 - 1 / 2 ^ e ≤ (one (padded (scheme P rule))).chance (rom P) (Scheme.mauls _) (flip (scheme P rule) x rnd [])
def RunsClaim : Prop := Each (fun P e => Passes P e ∧ Met P ∧ Mauled P e) 132 128 130 134

variable {P}
theorem judge_passed {K : Head P} {K7 b claim e y body} (h : judge K K7 b claim e = .passed y body) :
    Bounded y ∧ Guard y K K7 b claim ∧ body = encode P.tables K y.1 y.2.1 y.2.2.1 y.2.2.2 := by
  rcases e with _ | y'
  · cases h
  simp only [judge] at h
  split_ifs at h with a c
  cases h
  exact ⟨a, c, rfl⟩
theorem last_body {f : ℕ → Hashing P (Verdict P)} {E : Verdict P → Prop} (h : ∀ a, Leaves E (f a)) (l : List ℕ) :
    Leaves (fun r => ∀ b ∈ r.1, ∃ y, r.2.getLast? = some (.passed y (some b)) ∧ E (.passed y (some b))) (untilBody f l) := by
  induction l with
  | nil => exact fun _ m => by cases m
  | cons a l ih =>
    refine Hop.leaves_bind (h a) fun v hv => ?_
    split_ifs with b
    · intro c m
      cases v <;> cases m
      exact ⟨_, rfl, hv⟩
    · refine Hop.leaves_bind ih fun r hr c m => ?_
      obtain ⟨y, e, w⟩ := hr c m
      exact ⟨y, by rw [List.getLast?_cons, e]; rfl, w⟩
theorem proved (g : Bytes → P.Stream) (rule) (k : SecretKey P) (x rnd) : ∀ r ∈ (fixed g (prove rule k x rnd)).support,
    ∀ π ∈ r.1, ∃ y body claim, r.2.2.2.getLast? = some (.passed y (some body)) ∧ r.1 = some (body ++ claim) ∧
      Bounded y ∧ Guard y k.K k.K7 (inputVec P (g (hashIn P k.pk x 0 []))) claim := by
  unfold prove
  generalize List.range 4096 = l
  show ∀ r ∈ (fixed g (match claimOf P (dot P (inputVec P (g (hashIn P k.pk x 0 []))) k.S.k) with | none => _ | some c => _)).support, _
  generalize inputVec P (g (hashIn P k.pk x 0 [])) = b
  cases claimOf P (dot P b k.S.k) with
  | none => exact mem_fixed fun _ m => by cases m
  | some c =>
    refine mem_fixed (Hop.leaves_bind (last_body (E := fun v => ∀ y body, v = .passed y body → Bounded y ∧ Guard y k.K k.K7 b c)
      (fun a => ?_) l) fun r h π m => ?_)
    · exact fun _ _ _ _ e => ⟨(judge_passed e).1, (judge_passed e).2.1⟩
    obtain ⟨body, e, -⟩ := Option.mem_map.1 m
    obtain ⟨y, a, w⟩ := h body e
    exact ⟨y, body, c, a, congrArg (Option.map _) e, w y _ rfl⟩
theorem passes_of {e : ℕ} (h : Complete P e) : Passes P e := fun rule hr x rnd => by
  have tab : Tabled (rom P) fun _ => true := Proof.whole_tabled (Proof.whole_random _) _
  have := Proof.pr_le_sum tab (pure True) ![passes P rule x rnd,
    do let k ← keygen P; (scheme P rule).fails true k.1 (k.2, k.2) x rnd] fun g => ?_
  · rw [pr_one tab fun _ => rfl, Fin.sum_univ_two] at this
    exact (sub_le_sub_left (h rule hr x rnd) 1).trans (sub_le_iff_le_add.2 this)
  rw [Fin.sum_univ_two]
  refine le_trans (PMF.coe_le_one _ _) ?_
  show 1 ≤ fixed g (keygen P >>= _) True + fixed g (keygen P >>= _) True
  simp only [keygen, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Hop.fixed_bind g (sample _), Hop.fixed_bind g (expandSeed _ _)]
  refine one_le_bind _ fun seed => one_le_bind _ fun k => ?_
  have p := Hop.fixed_eval g (prove_noDraw P x k rnd rule)
  have v (π) := Hop.fixed_eval g (verify_noDraw P k.pk x π)
  have w := proved g rule k x rnd _ (p ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  simp only [Scheme.fails, Hop.fixed_bind, Hop.fixed_map, p, v, Hop.fixed_eval g (evaluate_noDraw P x k),
    show fixed g (hash P k.pk x 0 []) = .pure (g (hashIn P k.pk x 0 [])) from rfl, PMF.pure_map, PMF.pure_bind]
  generalize Hop.eval g (prove rule k x rnd) = r at w
  cases e : r.1 with
  | none => exact le_add_left (by simp [fixed, Pure.pure])
  | some π =>
    simp only [Option.elim, Option.getD, Hop.fixed_map, v, PMF.pure_map]
    by_cases v : Hop.eval g (verify P k.pk x π) = some (Hop.eval g (evaluate P k x))
    · refine le_add_right (ge_of_eq ?_)
      exact (congrArg (fun a => PMF.pure a True) (eq_true ⟨v, e ▸ w π e⟩)).trans (by simp)
    · exact le_add_left (by simp [v])
theorem met_of {r : ℝ} (r0 : 0 < r) (h : Succeeds P r) : Met P := fun S => by
  by_contra n
  push Not at n
  refine absurd (h S) (not_le.2 ?_)
  rw [Set.eq_univ_of_forall (s := {u | _}) fun u => ?_]
  · rw [Core.mass, (PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _)]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨claim, ok, no⟩ := n u.1 u.2.1 u.2.2
  refine ⟨claim, ok, lt_of_eq_of_lt ?_ r0⟩
  rw [rate, Core.mass, PMF.toOuterMeasure_map_apply, Set.eq_empty_of_forall_notMem (s := _ ⁻¹' _) fun e m => ?_]
  · simp
  cases v : judge (.make u.1 S) (.make u.2.1 S) u.2.2 claim e <;> simp only [Set.mem_preimage, v, Set.mem_ofPred_eq, Verdict.body] at m
  iterate 3 cases m
  obtain ⟨a, b, rfl⟩ := judge_passed v
  exact no _ a b m
theorem runs_of {e : ℕ} {r : ℝ} (r0 : 0 < r) (s : Succeeds P r) (c : Complete P e) : Passes P e ∧ Met P ∧ Mauled P e :=
  ⟨passes_of c, met_of r0 s, fun rule hr x rnd => (mauls P rule x rnd).2.2.2 e c hr⟩
theorem runsClaim : RunsClaim :=
  let ⟨_, ⟨_, _, a, b, c, d⟩, _, a', b', c', d'⟩ := theorem3
  ⟨runs_of (by norm_num) a a'.1, runs_of (by norm_num) b b'.1, runs_of (by norm_num) c c'.1, runs_of (by norm_num) d d'.1⟩
end Vrf.Lattice.Witness
