import OneHardCode.Blocks.Conditioning
import OneHardCode.Rules.Scale

/-!
# Block decoding

The paper fixes one distribution of errors with few active blocks (Definition 14.1), and shows that any other reduces to it
(Lemma 14.3). Here the problem is hard if *some* such distribution is hard. This form is monotone in all its parameters.
-/

noncomputable section
namespace OneHardCode
open Complexity Matrix Fintype Function Filter

variable {R R' I I' B B' Q Q' Γ : Type} [Fintype R] [Fintype R'] [Fintype I] [Fintype I'] [Fintype B] [Fintype B']
  [Fintype Q] [Fintype Q'] [Fintype Γ] {ε ε' : ℝ} {u u' : ℕ}

/-- A block of an error is zero, or *active:* its columns are independent. -/
def ZeroOrActive (T : Matrix B Q F2) : Prop := T = 0 ∨ OneToOne T

/-- At most `u` blocks are active, and the others are zero. -/
def BlockSparse (u : ℕ) (W : I → Matrix B Q F2) : Prop :=
  (∀ i, ZeroOrActive (W i)) ∧ ∃ S : Finset I, S.card ≤ u ∧ ∀ i ∉ S, W i = 0

/-- Some distribution of errors with at most `u` active blocks is hard. -/
def HardErrors (R I B Q : Type) [Fintype R] [Fintype I] [Fintype B] [Fintype Q] (u : ℕ) (ε : ℝ) : Prop :=
  ∃ μ : Law (I → Matrix B Q F2), (∀ W ∈ μ.support, BlockSparse u W) ∧ Hard R μ ε

/-- The same, with all sizes powers of `t`. The syndrome has `t ^ l` columns and `t ^ a` times as many rows. Of `t ^ n` blocks,
at most `t ^ c` are active, and they are square up to a factor `t ^ c`. -/
def HardBlocks (t a n l c : ℕ) : ℝ → Prop :=
  HardErrors (Fin (t ^ (a + l))) (Fin (t ^ n)) (Fin (t ^ (l + c))) (Fin (t ^ l)) (t ^ c)

/-- **Block decoding is polynomially hard** for all large blocks. In the paper's terms `x = a / n` and `z = c / a`. -/
def BlockDecoding (a n c : ℕ) : Prop := ∀ᶠ l in atTop, Negligibly fun s => HardBlocks (2 ^ s) a n l c

/-- Block decoding is hard with `K` block rows, `K ^ μ` blocks and `K ^ o(1)` active blocks. -/
def BlocksAreHard (μ : ℝ) : Prop := ∃ c, ∀ᶠ a : ℕ in atTop, ∃ n : ℕ, n ≤ μ * a ∧ BlockDecoding a n c

/-- Some error is hard that has one term for each group in `Γ`: a block, times the vector `φ ξ` of a secret point `ξ`. -/
def HardSums (R Γ B Q : Type) [Fintype R] [Fintype Γ] [Fintype B] [Fintype Q] {Point : Type} (φ : Point → I → F2) (ε : ℝ) : Prop :=
  ∃ μ : Law ((Γ → Point) × (Γ → Matrix B Q F2)), (∀ p ∈ μ.support, ∀ i, ZeroOrActive (p.2 i)) ∧
    Hard R (μ.map fun p (x : Γ × I) => φ (p.1 x.1) x.2 • p.2 x.1) ε

theorem ZeroOrActive.mul {S : Matrix B' B F2} {T : Matrix B Q F2} (hS : ZeroOrActive S) (hT : ZeroOrActive T) :
    ZeroOrActive (S * T) := by
  rcases hS with rfl | hS
  · exact .inl (Matrix.zero_mul _)
  · exact hT.imp (fun h => by rw [h, Matrix.mul_zero]) hS.mul

/-- Monotonicity (Lemma 14.2). -/
theorem HardErrors.mono (h : HardErrors R I B Q u ε) (rows : card R' ≤ card R) (blocks : card I ≤ card I')
    (size : card B ≤ card B') (columns : card Q' ≤ card Q) (active : u ≤ u') (le : ε ≤ ε') : HardErrors R' I' B' Q' u' ε' := by
  classical
  obtain ⟨μ, sparse, hard⟩ := h
  obtain ⟨X, hX⟩ := exists_oneToOne size
  obtain ⟨Y, hY⟩ := exists_oneToOne columns
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le blocks
  refine ⟨μ.map fun W => extend e (fun i => X * W i * Y) 0, fun _ h => ?_,
    ((((hard.enlarge hX).columns hY).place e.injective).rows rows).mono le⟩
  obtain ⟨W, hW, rfl⟩ := Law.mem_support_map.1 h
  obtain ⟨clean, S, few, zero⟩ := sparse W hW
  refine ⟨fun j => ?_, S.image e, Finset.card_image_le.trans (few.trans active), fun j hj => ?_⟩ <;> by_cases hit : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hit
    rw [e.injective.extend_apply]
    exact (ZeroOrActive.mul (.inr hX) (clean i)).mul (.inr hY)
  · exact .inl (extend_apply' _ _ _ hit)
  · obtain ⟨i, rfl⟩ := hit
    simp [e.injective.extend_apply, zero i fun h => hj (Finset.mem_image_of_mem e h)]
  · exact extend_apply' _ _ _ hit

theorem HardSums.mono {Point : Type} {φ : Point → I → F2} (h : HardSums R Γ B Q φ ε) (le : ε ≤ ε') : HardSums R Γ B Q φ ε' :=
  Exists.imp (fun _ h => ⟨h.1, h.2.mono le⟩) h

theorem HardSums.enlarge {Point : Type} {φ : Point → I → F2} (h : HardSums R Γ B Q φ ε) (size : card B ≤ card B') :
    HardSums R Γ B' Q φ ε := by
  obtain ⟨μ, clean, hard⟩ := h
  obtain ⟨X, hX⟩ := exists_oneToOne size
  refine ⟨μ.map fun p => (p.1, fun i => X * p.2 i), fun _ h => ?_, by simpa only [Law.map_map, Matrix.mul_smul] using hard.enlarge hX⟩
  obtain ⟨p, hp, rfl⟩ := Law.mem_support_map.1 h
  exact fun i => .mul (.inr hX) (clean p hp i)

theorem HardErrors.weaken (h : HardErrors R I B Q u ε) (le : ε ≤ ε') : HardErrors R I B Q u ε' :=
  Exists.imp (fun _ h => ⟨h.1, h.2.mono le⟩) h

open Classical in
/-- The positions of the blocks that are not zero. -/
def activeBlocks (W : I → Matrix B Q F2) : Finset I := Finset.univ.filter fun i => W i ≠ 0

/-- The number of active blocks can be fixed. -/
theorem HardErrors.exact_count (h : HardErrors R I B Q u ε) (half : 2 * card R' ≤ card R) : ∃ j ≤ u, ∃ μ : Law (I → Matrix B Q F2),
    (∀ ⦃W⦄, W ∈ μ.support → BlockSparse u W ∧ (activeBlocks W).card = j) ∧ Hard R' μ (2 * (u + 1) * √ε + ε) := by
  obtain ⟨μ, sparse, hard⟩ := h
  obtain ⟨j, hj, likely⟩ := exists_likely_value (d := u) (fun W => (activeBlocks W).card) (fun W hW _ =>
    let ⟨S, few, zero⟩ := (sparse W hW).2
    (Finset.card_le_card fun i hi => not_imp_comm.1 (zero i) (by simpa [activeBlocks] using hi)).trans few) μ.pr_true.ge
  refine ⟨j, hj, μ.cond fun W => True ∧ (activeBlocks W).card = j, fun W hW => ?_,
    (Hard.given (W := fun W => W) hard half (by positivity) likely).mono (by rw [div_div_eq_mul_div]; linarith [Near.nonneg hard])⟩
  rw [Law.mem_support_cond (lt_of_lt_of_le (by positivity) likely)] at hW
  exact ⟨sparse W hW.1, hW.2.2⟩

/-- A random hash into `2u²` groups separates `u` active blocks, with probability at least 1/2. -/
theorem BlockSparse.pr_not_separated [Nonempty Γ] {W : I → Matrix B Q F2} (sparse : BlockSparse u W) (groups : 2 * u ^ 2 ≤ card Γ) :
    ((unif (I → Γ)).pr fun hash => ¬∀ i j, W i ≠ 0 → W j ≠ 0 → hash i = hash j → i = j) ≤ 1 / 2 := by
  classical
  obtain ⟨-, S, few, zero⟩ := sparse
  have collision (i j : I) : ((unif (I → Γ)).pr fun hash => hash i = hash j ∧ i ≠ j) ≤ 1 / card Γ := by
    rw [unif_fun, Law.iid, Law.pr_pi_update _ i]
    refine Law.ex_le_const _ fun hash => (Law.pr_mono _ fun γ h => ?_).trans_eq (pr_unif_eq (hash j))
    simpa [h.2.symm] using h.1
  refine le_trans (Law.pr_mono _ fun hash bad => ?_)
    ((Law.pr_exists_mem_le_card_mul _ (S ×ˢ S) fun x _ => collision x.1 x.2).trans ?_)
  · simp only [not_forall] at bad
    obtain ⟨i, j, hi, hj, same, ne⟩ := bad
    exact ⟨(i, j), Finset.mem_product.2 ⟨not_imp_comm.1 (zero i) hi, not_imp_comm.1 (zero j) hj⟩, same, ne⟩
  · rw [Finset.card_product, mul_one_div, div_le_div_iff₀ (by exact_mod_cast card_pos) two_pos, one_mul]
    exact_mod_cast le_trans (by linarith [Nat.mul_le_mul few few]) groups

/-- After hashing the blocks into `2u²` groups, each group has at most one active block. -/
theorem HardErrors.grouped [DecidableEq I] [Nonempty I] [Nonempty Γ] (h : HardErrors R I B Q u ε) (groups : 2 * u ^ 2 ≤ card Γ)
    (half : 2 * card R' ≤ card R) : HardSums R' Γ B Q (fun ξ i : I => if i = ξ then 1 else 0) (4 * √ε) := by
  classical
  obtain ⟨μ, sparse, hard⟩ := h
  let ρ := (unif (I → Γ)).prod μ
  let Separated (p : (I → Γ) × (I → Matrix B Q F2)) := ∀ i j, p.2 i ≠ 0 → p.2 j ≠ 0 → p.1 i = p.1 j → i = j
  have distinct (hash : I → Γ) : Injective fun i => (hash i, i) := fun _ _ e => congrArg Prod.snd e
  have hashed : Hard R (ρ.map fun p (x : Γ × I) => if p.1 x.2 = x.1 then p.2 x.2 else 0) ε := by
    refine Hard.bind (unif (I → Γ)) (μ := fun hash => μ.map fun W (x : Γ × I) => if hash x.2 = x.1 then W x.2 else 0) fun hash => ?_
    convert hard.place (distinct hash) using 3 with W
    funext ⟨γ, i⟩
    split_ifs with e
    · exact (show hash i = γ from e) ▸ ((distinct hash).extend_apply W 0 i).symm
    · exact (extend_apply' (f := fun i => (hash i, i)) W 0 (γ, i) (by simpa using e)).symm
  have rare : (ρ.pr fun p => ¬Separated p) ≤ 1 / 2 := by
    rw [Law.pr_prod']
    exact μ.ex_le_const_support fun W hW => (sparse W hW).pr_not_separated groups
  have likely : 1 / 2 ≤ ρ.pr Separated := by linarith [ρ.pr_not Separated]
  -- Condition on that, and name the active block of each group.
  let point (p : (I → Γ) × (I → Matrix B Q F2)) (γ : Γ) : I := Classical.epsilon fun i => p.2 i ≠ 0 ∧ p.1 i = γ
  refine ⟨(ρ.cond Separated).map fun p => (point p, fun γ => if p.1 (point p γ) = γ then p.2 (point p γ) else 0), fun _ h γ => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Law.mem_support_map.1 h
    dsimp only
    split_ifs
    exacts [(sparse _ (Law.mem_support_prod.1 (ρ.support_cond_subset _ hp)).2).1 _, .inl rfl]
  refine ((hashed.given half (by norm_num) likely).mono (ε' := 4 * √ε) (le_of_eq (by ring))).congr
    (each% (ρ.cond Separated) fun p hp => congrArg Law.pure (funext fun ⟨γ, i⟩ => ?_))
  by_cases e : i = point p γ
  · simp [← e]
  · simp only [ite_eq_right e, zero_smul, ite_eq_right_iff]
    refine fun here => by_contra fun active => e ?_
    have chosen := Classical.epsilon_spec (p := fun i => p.2 i ≠ 0 ∧ p.1 i = γ) ⟨i, active, here⟩
    exact ((Law.mem_support_cond (by linarith)).1 hp).2 _ _ active chosen.1 (here.trans chosen.2.symm)

end OneHardCode
