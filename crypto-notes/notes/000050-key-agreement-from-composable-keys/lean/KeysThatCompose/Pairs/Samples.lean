import KeysThatCompose.Background.PublicInput
import KeysThatCompose.Pairs.Staircase
import Shared.Probability.LeftoverHash

/-!
# A cipher that is pseudorandom on two plaintexts (Section 6.3)

For such a cipher nobody can compare keys on the orbit of a random block, even knowing that block. One sample at a time,
encryptions of the block can be replaced by fresh plaintexts, and on fresh plaintexts the assumption applies as it
stands. Moreover two random encryptions of the block are almost never equal.
-/

noncomputable section
namespace KeysThatCompose.Pairs
open Complexity Cryptography Filter

theorem iid_two {Ω : Type} (ν : Law Ω) : ((ν.iid (Fin 2)).map fun s => (s 0, s 1)) = ν.prod ν := by
  rw [Law.iid, Law.pi_finCons, Law.bind_map]
  exact ν.bind_congr fun a => congrArg (Law.map · (a, ·)) (Law.pi_map_apply (fun _ : Fin 1 => ν) 0)

section
variable {G X : Type} [Group G] [Finite G] [MulAction G X] {μ : Law X} {S : ℕ} {ε : ℝ}

variable (G μ) in
/-- An encryption of `x` if `a = 1`, and a fresh plaintext if `a = 0`. -/
def companion (x : X) (a : F2) : Law X := if a = 1 then randomEncryption G x else μ

theorem randomPair_eq (x : X) : randomPair G x = (companion G μ x 1).prod (companion G μ x 1) := encryptPair_zero G _

theorem challenge_zero (x : X) : challenge G x 0 = (randomPair G x).prod (randomPair G x) :=
  (unif (G × G)).bind_congr fun γ => congrArg (Law.map · _) (encryptPair_zero_smul γ.1 γ.2 x)

/-- An equal pair of blocks is followed by an unequal pair. -/
def Parted (c : (X × X) × (X × X)) : Prop := c.1.1 = c.1.2 ∧ ¬c.2.1 = c.2.2

/-- Equal plaintexts never have different ciphertexts, but they may well be followed by different fresh plaintexts. -/
theorem pr_parted : ((μ.prod μ).prod (μ.prod μ)).pr Parted - (withInput (μ.prod μ) (encryptPair G 1)).pr Parted =
    μ.collision * (1 - μ.collision) := by
  unfold Parted
  rw [Law.pr_prod_and _ _ (fun p : X × X => p.1 = p.2) fun p : X × X => ¬p.1 = p.2, Law.pr_not, ← μ.collision_eq_pr]
  simp [encryptPair_one]

/-- The assumption, with the two plaintexts written first and the two ciphertexts after them. -/
theorem pair_is_pseudorandom [Bits X] (h : PseudorandomOn G μ 2 S ε) :
    withInput (μ.prod μ) (encryptPair G 1) ≈[S, ε] (μ.prod μ).prod (μ.prod μ) := by
  have pairs := Indist.map_proj h (f := fun s => (s 0, s 1)) (by fun_prop)
  simp only [Law.bind_map, knownPairs, iid_two] at pairs
  convert pairs.map_proj (f := fun s => ((s.1.1, s.2.1), (s.1.2, s.2.2))) (by fun_prop) using 1
  · exact (μ.prod μ).bind_comm (unif G) fun p g => Law.pure (p, (g • p.1, g • p.2))
  · exact μ.bind_congr fun y => μ.bind_comm μ fun y' z => μ.map fun z' => ((y, y'), (z, z'))

theorem companion_is_hidden [Bits X] (h : PseudorandomOn G μ 2 S ε) : Hides μ (companion G μ) S ε := by
  unfold Hides
  convert (pair_is_pseudorandom h).map_proj (f := fun c => (c.1.1, c.2.1)) (by fun_prop) using 1 <;>
    exact Law.ext' fun φ => by simp [Law.ex_prod, companion, encryptPair_one, randomEncryption]

end

variable {L : Level} [Robust L] {X Y : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Coded (X n)] [∀ n, Coded (Idx (X n))]
  [∀ n, Bits (Y n)] [∀ n, Coded (Y n)] [∀ n, Coded (Idx (Y n))] {μ : ∀ n, Law (X n)}

/-- A bit that one sample hides is hidden by two. -/
theorem hides_twice {ν : ∀ n, X n → F2 → Law (Y n)} (h : L fun n => Hides (μ n) (ν n))
    (hν : PApprox (ext enc fun n => X n × F2) fun p => ν p.1 p.2.1 p.2.2) (hX : PSpace enc X) (hY : PSpace enc Y) :
    L fun n => Hides (μ n) fun x a => (ν n x a).prod (ν n x a) :=
  have first : L fun n => Hides (μ n) fun x a => (ν n x a).prod (ν n x 1) :=
    Hides.process (f := fun n x y => (ν n x 1).map fun y' => (y, y')) h (by ptime) (.of_forall fun _ _ _ => rfl)
  have second : L fun n => Hides (μ n) fun x a => (ν n x 0).prod (ν n x a) :=
    Hides.process (f := fun n x y' => (ν n x 0).map fun y => (y, y')) h (by ptime)
      (.of_forall fun _ _ _ => Law.bind_comm ..)
  indistinguishable_trans (L := L) first second

/-- An event that is easy to recognize is about equally likely in two experiments that look alike. -/
theorem pr_sub_negligible {ν ν' : ∀ n, Law (Y n)} (h : Indistinguishable ν ν' L) (E : ∀ n, Y n → Prop)
    (hE : PDec (ext enc Y) fun p => E p.1 p.2 := by ptime) (hY : PSpace enc Y := by ptime) :
    L fun n _ ε => (ν n).pr (E n) - (ν' n).pr (E n) ≤ ε := by
  classical
  obtain ⟨gates, few, test⟩ := PTime.hasCirc (e := enc) (f := fun n (y : Y n) => if E n y then (1 : F2) else 0)
    (by ptime) hY (.const F2)
  refine reduce_with_loss (L := L) h (monotonic_indist ν ν') (by monotonic) few (fun _ => 1) (.const 1)
    (.of_forall fun n S ε _ _ h => ?_)
  simpa using (abs_le.1 (h _ ((test n).mono (Nat.le_add_left ..)))).2

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Finite (G n)] [∀ n, Coded (G n)] [∀ n, MulAction (G n) (X n)]

theorem random_pair_looks_fresh (h : L fun n => PseudorandomOn (G n) (μ n) 2) (hμ : PApprox enc μ)
    (draw : PUniform enc G) (action : PAction enc G X) (hX : PSpace enc X) :
    L fun n => Hides (μ n) fun x a => (companion (G n) (μ n) x a).prod (companion (G n) (μ n) x a) :=
  hides_twice (Robust.imp h (monotonic_indist _ _) (.of_forall fun _ _ _ => companion_is_hidden))
    (by unfold companion randomEncryption; ptime) hX hX

/-- **Keys cannot be compared** on the orbit of a random block. -/
theorem challenge_is_hidden (h : L fun n => PseudorandomOn (G n) (μ n) 2) (hμ : PApprox enc μ) (draw : PUniform enc G)
    (action : PAction enc G X) (hX : PSpace enc X) : L fun n => Hides (μ n) (challenge (G n)) := by
  have fresh := random_pair_looks_fresh h hμ draw action hX
  -- Under one key, replace the pair by fresh plaintexts, and then replace their ciphertexts.
  have plaintexts := Hides.process (f := fun n _ p => (encryptPair (G n) 1 p).map fun p' => (p, p')) fresh
    (by unfold encryptPair twoKeys; ptime) (.of_forall fun _ _ _ => rfl)
  have ciphertexts : Indistinguishable (fun n => (μ n).prod (withInput ((μ n).prod (μ n)) (encryptPair (G n) 1)))
      (fun n => (μ n).prod (((μ n).prod (μ n)).prod ((μ n).prod (μ n)))) L :=
    Robust.imp (L := L) h (monotonic_indist _ _) (.of_forall fun n _ _ h => (pair_is_pseudorandom h).prod_right (μ n))
  -- Under two keys, all four blocks are independent encryptions.
  have independent := hides_twice fresh (by unfold companion randomEncryption; ptime) hX (hX.prod hX)
  have chain := indistinguishable_trans (indistinguishable_trans (L := L) plaintexts ciphertexts)
    (indistinguishable_symm (L := L) independent)
  refine Robust.imp (L := L) chain (monotonic_indist _ _) (.of_forall fun n S ε alike => ?_)
  simp only [Hides, challenge_zero]
  simp only [challenge, randomPair_eq (μ := μ n)]
  exact alike

/-- **A random pair is almost never equal.** It looks like two fresh plaintexts. These are almost never equal either,
since equal plaintexts would have equal ciphertexts. -/
theorem equal_pairs_are_rare (h : L fun n => PseudorandomOn (G n) (μ n) 2)
    (spread : L fun n _ _ => (μ n).collision ≤ 1 / 2) (hμ : PApprox enc μ) (draw : PUniform enc G)
    (action : PAction enc G X) (hX : PSpace enc X) :
    L fun n _ ε => ((μ n).ex fun x => (randomPair (G n) x).pr fun p => p.1 = p.2) ≤ ε := by
  have pairs : Indistinguishable (fun n => ((μ n).prod (μ n)).prod ((μ n).prod (μ n)))
      (fun n => withInput ((μ n).prod (μ n)) (encryptPair (G n) 1)) L :=
    Robust.imp (L := L) h (monotonic_indist _ _) (.of_forall fun _ _ _ h => (pair_is_pseudorandom h).symm)
  have parted := pr_sub_negligible pairs (fun _ => Parted) (by unfold Parted; ptime)
  have fresh : L fun n _ ε => (μ n).collision ≤ ε := by
    refine reduce_with_loss (Robust.and parted spread (by monotonic) (by monotonic)) (by monotonic) (by monotonic)
      (.const 0) (fun _ => 2) (.const 2) (.of_forall fun n _ ε _ _ ⟨parted, half⟩ => ?_)
    rw [pr_parted] at parted
    push_cast
    linarith [mul_le_mul_of_nonneg_left half (μ n).collision_nonneg]
  have alike := pr_sub_negligible (L := L) (random_pair_looks_fresh h hμ draw action hX) fun _ c => c.2.1 = c.2.2
  refine Robust.error_le (Robust.error_add alike fresh) (.of_forall fun n => ?_)
  simp [randomPair_eq (μ := μ n), companion, ← Law.collision_eq_pr]

end KeysThatCompose.Pairs
