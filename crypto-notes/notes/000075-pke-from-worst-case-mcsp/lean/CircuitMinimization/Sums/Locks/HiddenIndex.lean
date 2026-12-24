import CircuitMinimization.Sums.Locks.PublicPoint

/-! # Hiding the index

Now the claim is about P at the point z + j, and the ciphertext must not reveal j. The encryptor knows j, so it knows both summands of P
as a polynomial in j, and it encrypts under the claims for both. If the whole claim is true, then exactly one of these two is true. So only
one of the vectors w and w + j is revealed, and it is uniform. When the degree in j has dropped to zero, what is left is a claim about z
alone. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace CircuitMinimization.Sums.Locks
open Pke Finset
open Pke.Kdm (Str)

variable (C : Cipher) {h : ℕ} {K : BinField h} {σ : Type} [Fintype σ] (φ : K →+ F2) (P : (σ → K) → K)

variable (K σ) in
/-- A linear combination of values of P. Each term has a weight, and a function of j by which it shifts the point. -/
abbrev Combination (J : Type) : Type := J → K × ((σ → K) → σ → K)

def combine {J : Type} [Fintype J] (L : Combination K σ J) (y j : σ → K) : K := ∑ ι, (L ι).1 * P (y + (L ι).2 j)

/-- A summand of a combination, as a polynomial in j, is again a combination. -/
def Splitting.part {J : Type} {d : ℕ} (sp : Splitting K σ d) (L : Combination K σ J) (s : F2) (b : σ → K) :
    Combination K σ (J × K) :=
  fun ι => (sp.weight s ι.2 * (L ι.1).1, fun j => (L ι.1).2 (node s ι.2 b j))

theorem Splitting.combine_part {J : Type} [Fintype J] {d : ℕ} (sp : Splitting K σ d) (L : Combination K σ J) (s : F2)
    (b y : σ → K) : combine P (sp.part L s b) y = summand sp.weight s (combine P L y) b := funext fun j => by
  simp only [combine, summand, Splitting.part, Fintype.sum_prod_type, mul_sum, mul_assoc]
  exact sum_comm

/-- Conditional ciphertexts for combinations of degree below d in j. The witness and the simulator do not depend on j. -/
structure HiddenIndex (J : Type) [Fintype J] (A : Str) (d cost queries : ℕ) : Type 1 where
  format : Format C (Query K σ) A
  small : format.Small cost queries
  Ω : Coins
  enc : (L : Combination K σ J) → (j : σ → K) → (e : F2) → A → format.Labels → Ω → K × (σ → K) → format.Ct
  dummy : Ω → format.Ct
  affine : ∀ L j e a Y ω, IsAffine (enc L j e a Y ω)
  secure : ∀ L (z : K × (σ → K)), DegLT (combine P L z.2) d →
    ∃ (witness : Ω → format.Witness) (write : Ω → A × format.Selection → format.Ct),
    (∀ ω a Y, format.dec (write ω (a, format.select Y (witness ω)), witness ω, fun q => oracle φ P ((witness ω).2 q)) =
      (a, format.select Y (witness ω))) ∧
    ∀ j e a Y, C.Near cost (law fun ω => enc L j e a Y ω z)
      (law fun ω => if e = oracle φ (combine P L z.2) (z.1, j) then write ω (a, format.select Y (witness ω)) else dummy ω)

variable {C φ}

/-- If the combination does not depend on j, use a ciphertext for a public point. Its questions are put into the witness, and the labels
that they select are appended to the message. -/
theorem HiddenIndex.constant (J : Type) [Fintype J] {A : Str} {d n q N : ℕ} (low : DegLT P d) (few : Fintype.card J ≤ N)
    (S : PublicPoint C σ φ (.of (A × (Fin q × J → Idx (Query K σ) → C.Key))) d n q) :
    Nonempty (HiddenIndex C φ P J A 1 (n + q * N) (q * N)) := by
  obtain ⟨name⟩ : Nonempty (S.I ↪ Fin q) := Function.Embedding.nonempty_of_card_le (by simpa using S.few_queries)
  have named (k : Fin q) : ∃ ask, IsAffine ask ∧ ∀ i, name i = k → ask = S.query i := by
    by_cases used : ∃ i, name i = k
    · obtain ⟨i, rfl⟩ := used
      exact ⟨_, S.query_affine i, fun _ e => by rw [name.injective e]⟩
    · exact ⟨_, IsAffine.id.fst, fun i e => (used ⟨i, e⟩).elim⟩
  choose ask ask_affine ask_name using named
  let points (L : Combination K σ J) (p : (K × (σ → K)) × (S.X → σ → K)) (k : Fin q × J) : K × (σ → K) :=
    ((ask k.1 p).1 * (L k.2).1, (ask k.1 p).2 + (L k.2).2 0)
  have answers (L p i) : ∑ ι, oracle φ P (points L p (name i, ι)) = oracle φ (combine P L · 0) (S.query i p) := by
    simp only [points, ask_name _ i rfl, oracle, combine, mul_sum, map_sum, mul_assoc]
  let F : Format C (Query K σ) A := ⟨S.Ct, S.X, Fin q × J, fun p =>
    (fun m => (m.1.1, m.2, m.1.2)) (S.dec (p.1, p.2.1.1, fun i => ∑ ι, p.2.2 (name i, ι)))⟩
  refine ⟨{
    format := F
    small := ⟨S.short.trans (Nat.le_add_right ..), S.few_bits.trans (Nat.le_add_right ..),
      by simpa [F] using Nat.mul_le_mul_left q few, ?_⟩
    Ω := .of ((S.X → σ → K) × S.Ω)
    enc := fun L _ e a Y ω z => S.enc (combine P L · 0) e Y.1 ω.1 ω.2
      ((a, fun k i => Y.2 k i (bit i (points L (z, fun n => ω.1 n + when (S.side ω.2 n) z.2) k))), z)
    dummy := fun ω => S.dummy ω.2
    affine := fun L _ e a Y ω => (S.affine _ _ _ _ _).comp (.prodMk ((IsAffine.const a).prodMk (.pi fun k => .pi fun i =>
      (IsAffine.of_F2 (Y.2 k i)).comp ((IsProj.id.bit i).isAffine.comp ?_))) .id)
    secure := fun L z constant => ?_ }⟩
  · have sums : HasCirc (fun (a : Fin q × J → F2) (i : S.I) => ∑ ι, a (name i, ι)) _ :=
      .pi_const fun i => HasCirc.sum (s := 0) univ fun ι _ => (IsProj.apply (name i, ι)).hasCirc
    have reorder : IsProj fun m : (A × (Fin q × J → Idx (Query K σ) → C.Key)) × (S.X → C.Key) => (m.1.1, m.2, m.1.2) := by fun_prop
    refine (reorder.comp_circ (S.circuit.comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk
      ((IsProj.id.snd.fst.fst.hasCirc (s := 0)).prodMk (sums.comp_proj IsProj.id.snd.snd))))).mono ?_
    simpa using Nat.mul_le_mul S.few_queries few
  · have offsets : IsAffine fun z : K × (σ → K) => ask k.1 (z, fun n => ω.1 n + when (S.side ω.2 n) z.2) := by
      refine (ask_affine k.1).comp (IsAffine.id.prodMk (.pi fun n => ?_))
      rcases F2.eq_zero_or_one (S.side ω.2 n) with e | e <;> simp only [e, when_zero, when_one] <;> fun_prop
    exact ((IsAffine.of_additive (f := fun γ : K => γ * (L k.2).1) fun _ _ => add_mul ..).comp offsets.fst).prodMk
      (offsets.snd.add (.const _))
  · have low' : DegLT (combine P L · 0) d := .sum _ fun ι _ => (degLT_translate low _).const_mul _
    choose x write opens near using S.secure _ low' z
    refine ⟨fun ω => (x ω.1 ω.2, points L (z, ω.1)), fun ω m => write ω.1 ω.2 ((m.1, m.2.2), m.2.1), fun ω a Y => ?_,
      fun j e a Y => .mono ?_ (Nat.le_add_right ..)⟩
    · simp only [F, Format.select, answers, opens]
    · have claim : oracle φ (combine P L z.2) (z.1, j) = oracle φ (combine P L · 0) z := by
        simp only [oracle, constant.eq_of_one j 0]
      -- Draw the offsets w in place of the vectors b.
      rw [claim, ← law_comp_fst (e := fun (ω : S.Ω) (w : S.X → σ → K) => w + fun n => when (S.side ω n) z.2)
        fun ω => law_add_right _]
      simp only [Pi.add_apply, LinearBits.add_add_cancel_right]
      exact Indist.law_prod fun w => near w e (a, fun k i => Y.2 k i (bit i (points L (z, w) k))) Y.1

end CircuitMinimization.Sums.Locks
