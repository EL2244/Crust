import PlainMinRank.Decomposition.Descriptions
import PlainMinRank.Decomposition.Narrow

/-!
# Masking the cores of a tensor train (Step 1 of Proposition 10.1)

Every family is a *tensor train*: a product of matrices, the cores, each of which depends on one digit of the index. Describe each
core by a common-support pad and multiply out. What is left over is a few trains, in each of which one bond between two cores is
narrower by a factor `q ^ g`. Repeat on these, until every term has a bond that is narrower than the two ends.

The paper follows the vector of bond sizes along a tree. Here only the sum of their logarithms, the *weight*, is kept.
-/

noncomputable section
namespace PlainMinRank
open Complexity

/-- The shape of the trains. The matrices have `q ^ (lo + g)` rows, a digit has `S` values, and each bond has a size `q ^ e` with
`lo ≤ e ≤ hi`. -/
structure TrainShape (X : Type) where
  index : X → ℕ
  (q S lo hi g : ℕ)
  q_pos : 0 < q
  S_pos : 0 < S

namespace TrainShape
variable {X : Type} (σ : TrainShape X) {k W m m' e : ℕ}

/-- Families of matrices with `m` columns. -/
abbrev Family (m : ℕ) : Type := X → Mat (σ.q ^ (σ.lo + σ.g)) m

/-- Digit number `k` of the index `θ`. -/
def digit (k θ : ℕ) : Fin σ.S := ⟨θ / σ.S ^ k % σ.S, Nat.mod_lt _ σ.S_pos⟩

/-- Multiplication by a core that depends on digit `k`. -/
def append (k : ℕ) : σ.Family m →+ (Fin σ.S → Mat m m') →+ σ.Family m' :=
  .mk' (fun T => .mk' (fun B x => T x * B (σ.digit k (σ.index x))) fun _ _ => funext fun _ => Matrix.mul_add _ _ _)
    fun T T' => AddMonoidHom.ext fun B => funext fun x => Matrix.add_mul (T x) (T' x) (B (σ.digit k (σ.index x)))

theorem append_apply (T : σ.Family m) (B : Fin σ.S → Mat m m') (x : X) :
    σ.append k T B x = T x * B (σ.digit k (σ.index x)) := rfl

/-- The trains on the first `k` digits whose weight is at most `W`. -/
def train : (k W m : ℕ) → Set (σ.Family m)
  | 0, _, _ => {T | ∃ C, T = fun _ => C}
  | k + 1, W, _ => {T | ∃ e, σ.lo ≤ e ∧ e ≤ σ.hi ∧ e ≤ W ∧ ∃ T' ∈ train k (W - e) (σ.q ^ e), ∃ B, T = σ.append k T' B}

/-- The families that have rank at most `q ^ lo` at a cut between two of the first `k` digits. -/
def finished (k m : ℕ) : Set (σ.Family m) := {T | ∃ c ≤ k, FactorsAt σ.index (σ.S ^ c) (σ.q ^ σ.lo) T}

/-- A train depends only on its digits. -/
theorem exists_of_mem_train {T : σ.Family m} (h : T ∈ σ.train k W m) :
    ∃ F : ℕ → Mat (σ.q ^ (σ.lo + σ.g)) m, ∀ x, T x = F (σ.index x % σ.S ^ k) := by
  induction k generalizing W m with
  | zero => exact h.elim fun C h => ⟨fun _ => C, congrFun h⟩
  | succ k ih =>
    obtain ⟨e, -, -, -, T', hT', B, rfl⟩ := h
    obtain ⟨F, hF⟩ := ih hT'
    refine ⟨fun θ => F (θ % σ.S ^ k) * B (σ.digit k θ), fun x => ?_⟩
    simp [append_apply, hF, digit, pow_succ, Nat.mod_mul_right_div_self]

/-- Conversely, every function of the digits is a train. Each bond passes on the remaining digits and the column. -/
theorem mem_train {h : ℕ} (site : σ.S = σ.q ^ h) (low : σ.lo ≤ e) (high : e + k * h ≤ σ.hi) (heavy : k * σ.hi ≤ W)
    (F : ℕ → Mat (σ.q ^ (σ.lo + σ.g)) (σ.q ^ e)) : (fun x => F (σ.index x % σ.S ^ k)) ∈ σ.train k W (σ.q ^ e) := by
  induction k generalizing W e with
  | zero => exact ⟨F 0, by simp [Nat.mod_one]⟩
  | succ k ih =>
    rw [Nat.succ_mul] at high heavy
    let bond : Fin (σ.q ^ (e + h)) ≃ Fin (σ.q ^ e) × Fin σ.S := Fintype.equivOfCardEq (by simp [site, pow_add])
    refine ⟨e + h, by omega, by omega, by omega, _, ih (by omega) (by omega) (by omega)
      (fun θ => .of fun i j => F (θ + σ.S ^ k * (bond j).2) i (bond j).1),
      fun d => .of fun j y => if j = bond.symm (y, d) then 1 else 0, ?_⟩
    ext x i y
    simp only [append_apply, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Equiv.apply_symm_apply, Nat.mod_pow_succ]
    rfl

theorem mul_mem_train {T : σ.Family m} (h : T ∈ σ.train k W m) (R : Mat m m') : (fun x => T x * R) ∈ σ.train k W m' := by
  cases k with
  | zero => exact h.elim fun C h => ⟨C * R, by rw [h]⟩
  | succ k =>
    obtain ⟨e, low, high, light, T', hT', B, rfl⟩ := h
    exact ⟨e, low, high, light, T', hT', fun d => B d * R, funext fun x => by simp only [append_apply, Matrix.mul_assoc]⟩

theorem mul_mem_finished {T : σ.Family (σ.q ^ e)} (h : T ∈ σ.train k W _) (thin : e ≤ σ.lo) (B : Fin σ.S → Mat (σ.q ^ e) m) :
    σ.append k T B ∈ σ.finished k m := by
  obtain ⟨F, hF⟩ := σ.exists_of_mem_train h
  exact ⟨k, le_rfl, Fin (σ.q ^ e), inferInstance, F, fun b => B ⟨b % σ.S, Nat.mod_lt _ σ.S_pos⟩,
    by simpa using Nat.pow_le_pow_right σ.q_pos thin, fun x => by rw [append_apply, hF]; rfl⟩

theorem append_mem_finished {T : σ.Family m} (h : T ∈ σ.finished k m) (B : Fin σ.S → Mat m m') :
    σ.append k T B ∈ σ.finished (k + 1) m' := by
  obtain ⟨c, le, κ, _, L, R, card, h⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨c, by omega, κ, _, L, fun b => R b * B (σ.digit d b), card, fun x => ?_⟩
  have same : σ.digit (c + d) (σ.index x) = σ.digit d (σ.index x / σ.S ^ c) :=
    Fin.ext (congrArg (· % σ.S) (by rw [Nat.div_div_eq_div_mul, pow_add]))
  rw [append_apply, h, Matrix.mul_assoc, same]

/-- The terms that are finished, or lighter than `W` by `g`. -/
def better (k W m : ℕ) : Set (σ.Family m) := {T | T ∈ σ.finished k m ∨ σ.g ≤ W ∧ T ∈ σ.train k (W - σ.g) m}

/-- A train whose last bond has been narrowed. -/
theorem append_mem_better {T : σ.Family (σ.q ^ (e - σ.g))} (h : T ∈ σ.train k (W - e) _) (high : e ≤ σ.hi) (light : e ≤ W)
    (B : Fin σ.S → Mat (σ.q ^ (e - σ.g)) m) : σ.append k T B ∈ σ.better (k + 1) W m := by
  by_cases thin : e - σ.g ≤ σ.lo
  · exact .inl ((σ.mul_mem_finished h thin B).imp fun c h => ⟨by omega, h.2⟩)
  · refine .inr ⟨by omega, e - σ.g, by omega, by omega, by omega, T, ?_, B, rfl⟩
    rwa [show W - σ.g - (e - σ.g) = W - e by omega]

variable {𝒟 : Tests} {ε : ℝ} {K : ℕ}

/-- Every core is described by `K` public cores, up to a compression family of relative inner dimension `q⁻ᵍ`. -/
def DescribesCores (𝒟 : Tests) (ε : ℝ) (K : ℕ) : Prop :=
  ∀ e e', σ.lo ≤ e → e ≤ σ.hi → σ.lo ≤ e' → e' ≤ σ.hi →
    𝒟.Describes (V := Fin σ.S → Mat (σ.q ^ e) (σ.q ^ e')) ε K Set.univ (compression (σ.q ^ (e - σ.g)) (σ.q ^ (e' - σ.g)))

/-- **Equation (10.4).** Replacing the cores one at a time leaves two terms for each core. In the last of them it is the open end
that is narrower. -/
theorem describes_open (cores : σ.DescribesCores 𝒟 ε K) (two : 2 ≤ K) (fits : σ.lo + σ.g ≤ σ.hi) (low : σ.lo ≤ e)
    (high : e ≤ σ.hi) :
    𝒟.Describes ε (((σ.hi + 1) * K) ^ k * K) (σ.train k W (σ.q ^ e)) (sumsOf (2 * k + 2) {T | T ∈ σ.better k W _ ∨
      ∃ T' ∈ σ.train k W (σ.q ^ (e - σ.g)), ∃ R : Mat (σ.q ^ (e - σ.g)) (σ.q ^ e), T = fun x => T' x * R}) := by
  induction k generalizing W e with
  | zero =>
    rw [pow_zero, one_mul]
    let d : Fin σ.S := ⟨0, σ.S_pos⟩
    refine (cores (σ.lo + σ.g) e (by omega) fits low high).map (.mk' (fun B _ => B d) fun _ _ => rfl)
      (fun T ⟨C, h⟩ => ⟨fun _ => C, trivial, h.symm⟩) fun E ⟨L, R, Y, Z, h⟩ => ?_
    exact mem_sumsOf_two (fun _ => L * R d) (fun _ => Y d * Z) (funext fun _ => h d)
      (.inl (.inl ⟨0, le_rfl, _, inferInstance, fun _ => L, fun _ => R d, by simp, fun _ => rfl⟩)) (.inr ⟨_, ⟨Y d, rfl⟩, Z, rfl⟩)
  | succ k ih =>
    have hε := (cores e e low high low high).1
    -- The size `q ^ b` of the last bond must stay hidden too, so there is one description for each `b`.
    refine (Tests.Describes.union (K := ((σ.hi + 1) * K) ^ k * K * K) (A := fun b =>
      {T | σ.lo ≤ b ∧ b ≤ W ∧ ∃ T' ∈ σ.train k (W - b) (σ.q ^ b), ∃ B, T = σ.append k T' B}) hε (σ.hi + 1) fun b hb => ?_).mono
      (le_of_eq (by ring)) (fun T ⟨b, h₁, h₂, h⟩ => ⟨b, by omega, h₁, h⟩) fun _ h => h
    replace hb : b ≤ σ.hi := by omega
    by_cases valid : σ.lo ≤ b
    swap
    · exact .of_subset hε fun T h => (valid h.1).elim
    -- Multiply the description of the first `k` cores by that of the last.
    refine (ih (W := W - b) valid hb).mul (cores b e valid hb low high)
      (two.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.mul_pos (by omega) (by omega))))) two (σ.append k) ?_
    rintro _ ⟨-, light, T, hT, B, rfl⟩
    refine ⟨T, hT, B, trivial, rfl, fun E hE E' ⟨L, R, Y, Z, h⟩ => add_mem_sumsOf (n := 2 * k + 2) (n' := 2) ?_ ?_⟩
    -- Each old term is multiplied by the masked last core, and keeps its narrow bond.
    · refine map_mem_sumsOf ((σ.append k).flip (B + E')) hE ?_
      rintro N ((done | ⟨le, hN⟩) | ⟨N, hN, R, rfl⟩)
      · exact .inl (.inl (σ.append_mem_finished done _))
      · exact .inl (.inr ⟨by omega, b, valid, hb, by omega, N, by rwa [Nat.sub_right_comm], _, rfl⟩)
      · refine .inl (Set.mem_of_eq_of_mem ?_ (σ.append_mem_better hN hb light fun d => R * (B + E') d))
        exact funext fun x => Matrix.mul_assoc (N x) R ((B + E') (σ.digit k (σ.index x)))
    -- The noise of the last core gives two new terms, with a narrow bond to its left or to its right.
    · exact mem_sumsOf_two (σ.append k (fun x => T x * L) R) (fun x => σ.append k T Y x * Z)
        (funext fun x => by simp [append_apply, h, Matrix.mul_add, Matrix.mul_assoc])
        (.inl (σ.append_mem_better (σ.mul_mem_train hT L) hb light R)) (.inr ⟨_, ⟨b, valid, hb, light, T, hT, Y, rfl⟩, Z, rfl⟩)

/-- After `n` rounds, every term that comes from a train of weight below `n g` is finished. -/
theorem describes_train (cores : σ.DescribesCores 𝒟 ε K) (two : 2 ≤ K) (fits : σ.lo + σ.g ≤ σ.hi) (n : ℕ) (light : W < n * σ.g) :
    𝒟.Describes ε ((2 * k + 3) ^ n * (((σ.hi + 1) * K) ^ k * K)) (σ.train k W (σ.q ^ (σ.lo + σ.g)))
      (sumsOf ((2 * k + 3) ^ n) (σ.finished k _)) := by
  induction n generalizing W with
  | zero => omega
  | succ n ih =>
    rw [Nat.succ_mul] at light
    have round := σ.describes_open (k := k) (W := W) cores two fits (Nat.le_add_right _ _) fits
    have pos : 0 < (2 * k + 3) ^ n := Nat.pow_pos (by omega)
    have done : σ.finished k (σ.q ^ (σ.lo + σ.g)) ⊆ sumsOf ((2 * k + 3) ^ n) (σ.finished k _) :=
      (Set.subset_insert _ _).trans (Set.subset_nsmul (Set.mem_insert _ _) pos.ne')
    have next : 𝒟.Describes ε ((2 * k + 3) ^ n * (((σ.hi + 1) * K) ^ k * K))
        {T | σ.g ≤ W ∧ T ∈ σ.train k (W - σ.g) (σ.q ^ (σ.lo + σ.g))} (sumsOf ((2 * k + 3) ^ n) (σ.finished k _)) := by
      by_cases le : σ.g ≤ W
      · exact (ih (W := W - σ.g) (by omega)).mono le_rfl (fun _ h => h.2) fun _ h => h
      · exact .of_subset round.1 fun _ h => (le h.1).elim
    refine (round.trans ((next.adapt (B' := sumsOf ((2 * k + 3) ^ n) (σ.finished k _)) le_rfl ?_).sums _)).mono ?_ (fun _ h => h)
      (sumsOf_sumsOf (by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)))
    · rintro T ((h | h) | ⟨T, hT, R, rfl⟩)
      exacts [.inl (done h), .inr ⟨T, h, 0, by simp, by simp⟩, .inl (done (σ.mul_mem_finished hT (by omega) fun _ => R))]
    · exact (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ pos) _).trans (le_of_eq (by ring))

end TrainShape
end PlainMinRank
