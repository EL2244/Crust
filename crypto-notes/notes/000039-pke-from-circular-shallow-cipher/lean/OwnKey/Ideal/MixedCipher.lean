import OwnKey.Background.Blocks
import OwnKey.Ideal.Permutations
import OwnKey.Statements.Assumptions

/-! # The mixed cipher with an ideal permutation

Proposition 10.2, by the H-coefficient technique. The key is appended to the transcript, and in the ideal world it is an
independent one. Bad transcripts are rare in the ideal world, and a good one is at least as likely in the real world. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Equiv

variable {n : ℕ}

/-- The mixed cipher as a permutation. -/
def mixedCipherPerm (P : Perm (Str n)) (key : Str n × Str n) : Perm (Str n) where
  toFun := mixedCipher P key
  invFun y := mixedCipherOracle P key (false, y)
  left_inv x := by simp [mixedCipherOracle, mixedCipher, LinearBits.add_add_cancel_right]
  right_inv y := by simp [mixedCipherOracle, mixedCipher, LinearBits.add_add_cancel_right]

/-- The two directions of the oracle in the statement are inverse to each other. -/
theorem mixedCipherOracle_eq (P : Perm (Str n)) (key : Str n × Str n) :
    mixedCipherOracle P key = bothWays (mixedCipherPerm P key) := by
  funext ⟨forward, x⟩
  cases forward <;> rfl

/-! ## Transcripts -/

/-- The queries to the cipher and to P, with their answers. -/
abbrev Transcript (n : ℕ) : Type := List ((Bool × Str n ⊕ Bool × Str n) × Str n)

/-- The plaintext–ciphertext pairs in a transcript. -/
def cipherPairs : Transcript n → List (Str n × Str n)
  | [] => []
  | (.inl query, answer) :: τ => pairOf (query, answer) :: cipherPairs τ
  | (.inr _, _) :: τ => cipherPairs τ

/-- The input–output pairs of P in a transcript. -/
def publicPairs : Transcript n → List (Str n × Str n)
  | [] => []
  | (.inl _, _) :: τ => publicPairs τ
  | (.inr query, answer) :: τ => pairOf (query, answer) :: publicPairs τ

private theorem agrees_iff (π P : Perm (Str n)) (τ : Transcript n) :
    Agrees (Sum.elim (bothWays π) (bothWays P)) τ ↔ Agrees P (publicPairs τ) ∧ Agrees π (cipherPairs τ) := by
  fun_induction cipherPairs τ <;> simp [publicPairs, ← bothWays_eq_iff, and_assoc, and_left_comm, *]

private theorem length_pairs (τ : Transcript n) : (cipherPairs τ).length = ((τ.map Prod.fst).map (Sum.elim 1 0)).sum ∧
    (publicPairs τ).length = ((τ.map Prod.fst).map (Sum.elim 0 1)).sum := by
  fun_induction cipherPairs τ <;> simp_all [publicPairs, add_comm]

/-- The inner pair of a plaintext–ciphertext pair. In the real world it is an input–output pair of P. -/
def innerPair (key pair : Str n × Str n) : Str n × Str n := (pair.1 + key.1, pair.2 ⊟ₙ key.2)

/-- A transcript is bad if an inner pair shares its input or its output with a query to P. -/
def BadTranscript (τ : Transcript n) (key : Str n × Str n) : Prop :=
  ∃ a ∈ publicPairs τ, ∃ c ∈ cipherPairs τ, a.1 = (innerPair key c).1 ∨ a.2 = (innerPair key c).2

/-- An independent key rarely makes a transcript bad. -/
theorem bad_transcripts_are_rare (τ : Transcript n) :
    (unif _).pr (BadTranscript τ) ≤ (publicPairs τ).length * ((cipherPairs τ).length * (1 / 2 ^ n + 1 / 2 ^ n)) := by
  refine pr_exists_mem_list_le _ fun a => pr_exists_mem_list_le _ fun c => ?_
  refine (Law.pr_le_add _ (F := fun key => key.1 = c.1 + a.1) (G := fun key => key.2 = c.2 ⊟ₙ a.2) fun key =>
    Or.imp (fun same => ?_) fun same => ?_).trans_eq ?_
  · rw [same, innerPair, LinearBits.add_add_cancel_left]
  · exact residue_injective (by simp [same, innerPair])
  · rw [pr_unif_fst (· = c.1 + a.1), pr_unif_snd (· = c.2 ⊟ₙ a.2), pr_block_eq, pr_block_eq]

/-- A good transcript is at least as likely in the real world as in the ideal one. -/
theorem good_transcripts_are_likely {τ : Transcript n} {key : Str n × Str n} (good : ¬BadTranscript τ key) :
    (((unif (Perm (Str n))).prod (unif (Perm (Str n)))).pr fun (P, π) =>
        Agrees (Sum.elim (bothWays π) (bothWays P)) τ) ≤
      (unif (Perm (Str n))).pr fun P => Agrees (Sum.elim (mixedCipherOracle P key) (bothWays P)) τ := by
  have inner (P : Perm (Str n)) :
      Agrees (mixedCipherPerm P key) (cipherPairs τ) ↔ Agrees P ((cipherPairs τ).map (innerPair key)) := by
    simp only [Agrees, List.forall_mem_map]
    exact forall₂_congr fun _ _ => (addModEquiv key.2).eq_symm_apply.symm
  have uniform : law (mixedCipherPerm · key) = unif _ :=
    law_bijective <| Finite.injective_iff_bijective.1 fun P P' same => Equiv.ext fun x => by
      simpa [mixedCipherPerm, mixedCipher, LinearBits.add_add_cancel_right] using congrArg (· (x + key.1) ⊟ₙ key.2) same
  simp only [mixedCipherOracle_eq, agrees_iff]
  rw [Law.pr_prod_and _ _ (fun P : Perm (Str n) => Agrees P _) fun π : Perm (Str n) => Agrees π _,
    ← pr_unif_comp uniform fun π => Agrees π (cipherPairs τ)]
  simp only [inner]
  exact pr_agrees_mul_le fun a known => List.forall_mem_map.2 fun c asked =>
    not_or.1 fun shares => good ⟨a, known, c, asked, shares⟩

/-- The bound, if the answers τ₀ of P are fixed and the rest of P is uniform. They count as further queries to P. -/
theorem advantage_given_values {τ₀ : List ((Bool × Str n) × Str n)} {p q : ℕ}
    (possible : 0 < (unif (Perm (Str n))).pr fun P => Agrees (bothWays P) τ₀)
    (D : QueryAlg (Bool × Str n ⊕ Bool × Str n) (Str n) Bool)
    (cipher_queries : D.CostsAtMost (Sum.elim 1 0) q) (public_queries : D.CostsAtMost (Sum.elim 0 1) p) :
    D.advantage
      ((((unif (Perm (Str n))).cond fun P => Agrees (bothWays P) τ₀).prod (unif _)).map fun w =>
        Sum.elim (mixedCipherOracle w.1 w.2) (bothWays w.1))
      ((((unif (Perm (Str n))).cond fun P => Agrees (bothWays P) τ₀).prod (unif (Perm (Str n)))).map fun w =>
        Sum.elim (bothWays w.2) (bothWays w.1)) ≤ 2 * (τ₀.length + p) * q / 2 ^ n := by
  let perms := unif (Perm (Str n))
  let fixed := perms.cond fun P => Agrees (bothWays P) τ₀
  let keys := unif (Str n × Str n)
  let real (P : Perm (Str n)) (key : Str n × Str n) := Sum.elim (mixedCipherOracle P key) (bothWays P)
  let ideal (w : Perm (Str n) × Perm (Str n)) := Sum.elim (bothWays w.2) (bothWays w.1)
  let known : Transcript n := τ₀.map fun e => (.inr e.1, e.2)
  have with_known (cipher P : Bool × Str n → Str n) (τ : Transcript n) :
      Agrees (Sum.elim cipher P) (known ++ τ) ↔ Agrees P τ₀ ∧ Agrees (Sum.elim cipher P) τ :=
    agrees_append.trans (and_congr_left' List.forall_mem_map)
  have likely {τ key} (good : ¬BadTranscript (known ++ τ) key) :
      ((fixed.prod perms).pr fun w => Agrees (ideal w) τ) ≤ fixed.pr fun P => Agrees (real P key) τ := by
    refine le_of_mul_le_mul_left ?_ possible
    have unconditioned := good_transcripts_are_likely good
    simp only [with_known] at unconditioned
    rw [Law.pr_mul_pr_cond, Law.pr_prod', ← Law.ex_const_mul]
    simp only [fixed, perms, Law.pr_mul_pr_cond]
    exact (Law.pr_prod' perms perms _).ge.trans unconditioned
  calc _ = D.advantage ((fixed.prod keys).map fun w => real w.1 w.2)
          (((fixed.prod perms).prod keys).map fun w => ideal w.1) :=
        congrArg (D.advantage _) (congrArg (Law.map · ideal) ((fixed.prod perms).prod_map_fst keys).symm)
    _ ≤ 0 + ((fixed.prod perms).prod keys).pr fun w => BadTranscript (known ++ D.trace (ideal w.1)) w.2 := by
        refine D.h_coefficient_keyed _ _ _ _ Prod.snd Prod.snd (fun τ => BadTranscript (known ++ τ)) le_rfl
          fun _ _ τ key _ _ good => ?_
        rw [sub_zero, one_mul, Law.pr_prod_and _ _ (fun w => Agrees (ideal w) τ) (· = key)]
        refine (mul_le_mul_of_nonneg_right (likely good) (Law.pr_nonneg ..)).trans ?_
        rw [← Law.pr_prod_and]
        exact Law.pr_mono _ fun _ ⟨agrees, same⟩ => ⟨same ▸ agrees, same⟩
    _ ≤ 0 + (τ₀.length + p) * (q * (1 / 2 ^ n + 1 / 2 ^ n)) := by
        refine add_le_add le_rfl ((fixed.prod perms).ex_le_const fun w =>
          (bad_transcripts_are_rare (known ++ D.trace (ideal w))).trans ?_)
        have cipher := cipher_queries.sum_le (ideal w)
        have «public» := public_queries.sum_le (ideal w)
        rw [(length_pairs _).1, (length_pairs _).2, ← Nat.cast_add]
        gcongr <;> simpa [known, Function.comp_def]
    _ = 2 * (τ₀.length + p) * q / 2 ^ n := by ring

/-- **Proposition 10.2.** -/
theorem mixed_cipher_with_ideal_permutation : Statements.MixedCipherWithIdealPermutation := by
  intro n p q D cipher_queries public_queries
  have bound := advantage_given_values (τ₀ := []) (by simp) D cipher_queries public_queries
  simp only [agrees_nil, Law.cond_true, List.length_nil, Nat.cast_zero, zero_add] at bound
  exact bound

end OwnKey
