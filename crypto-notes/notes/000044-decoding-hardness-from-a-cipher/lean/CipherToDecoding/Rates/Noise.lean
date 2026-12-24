import CipherToDecoding.Rates.Expand

/-!
# Noise that hides a linear function

Lemma 14.1(a) and (b). So far the reduction has avoided the errors of the cipher's equations, and now it uses them. A
key consists of a hard secret `e` and a masking key for each coordinate. The noise is the sum, over the support of `e`,
of the errors in the relations `Z_κ(X) ⬝ ψ = Γ(X) ⬝ σ`.

The vector `e ⊗ ψ` is as hard to find as `e`, and the pseudorandom vectors `Z_κ(X)` expand its few checks into any
number of equations. By Goldreich and Levin their values look uniform. Up to a linear function, these values are the
noise.
-/

noncomputable section
namespace CipherToDecoding.Rates
open Complexity Cryptography Filter Function Matrix
open Fintype (card)

/-- A keyed bit that is 1 on a fraction at most `λ ^ (-n)` of the inputs, and yet makes a uniform linear function of the
public features `D` pseudorandom. -/
structure SparseNoise (D : ℕ → Type) [∀ s, Fintype (D s)] (n : ℕ) where
  (Input Key : ℕ → Type)
  [bits : ∀ s, Bits (Input s)]
  [finite : ∀ s, Finite (Input s)]
  [nonempty : ∀ s, Nonempty (Input s)]
  key : ∀ s, Law (Key s)
  features : ∀ s, Input s → D s → F2
  err : ∀ s, Key s → Input s → F2
  easy_features : Easy features
  easy_err : ∀ k : ∀ s, Key s, Easy fun s => err s (k s)
  rare : ∀ᶠ s in atTop, ∀ k ∈ (key s).support, (unif (Input s)).pr (err s k · ≠ 0) ≤ 1 / 2 ^ (n * s)
  hidden : ∀ (I : ℕ → Type) [∀ s, Fintype (I s)] [Few I], Hidden fun s => ((key s).prod (unif (D s → F2))).bind fun k =>
    law fun x : I s → Input s => (x, fun i => features s (x i) ⬝ᵥ k.2 + err s k.1 (x i))

attribute [instance] SparseNoise.bits SparseNoise.finite SparseNoise.nonempty

namespace Errors
variable {E : Secure} (M : Masks E) (few : FewChecks)

/-- The plaintext monomials. -/
abbrev Mon (s : ℕ) : Type := Monomial (E.cipher s).n (M.degree s)

/-- Groups of ciphertexts. -/
abbrev Texts (s : ℕ) : Type := Fin (M.size s) → Block (E.cipher s).n

/-- The vectors `Z_κ(X)`, for a list of keys and a list of groups. -/
def table {C I : Type} (s : ℕ) (κ : C → (E.cipher s).Instance) (X : I → Texts M s) : Matrix (C × Mon M s) I F2 :=
  of fun c i => (E.cipher s).plainSum (M.degree s) (κ c.1) (X i) c.2

/-- The map from `e` to `e ⊗ ψ`. -/
def secret {C : Type} (s : ℕ) (κ : C → (E.cipher s).Instance) : (C → F2) →+ C × Mon M s → F2 :=
  .mk' (fun e c => e c.1 * M.ψ s (κ c.1) c.2) fun _ _ => funext fun _ => add_mul _ _ _

theorem secret_injective {C : Type} (s : ℕ) (κ : C → (E.cipher s).Instance) : Injective (secret M s κ) := by
  refine fun e e' same => funext fun j => ?_
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((M.unit_ψ s (κ j)).trans_ne one_ne_zero)
  exact mul_right_cancel₀ (right_ne_zero_of_mul hm) (congrFun same (j, m))

theorem secret_vecMul_table {C I : Type} [Fintype C] (s : ℕ) (κ : C → (E.cipher s).Instance) (e : C → F2)
    (X : I → Texts M s) (i : I) : (secret M s κ e ᵥ* table M s κ X) i =
      ∑ j, e j * ((E.cipher s).plainSum (M.degree s) (κ j) (X i) ⬝ᵥ M.ψ s (κ j)) := by
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [dotProduct_comm, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => mul_assoc _ _ _

variable {C I : ℕ → Type} [∀ s, Fintype (C s)] [∀ s, Fintype (I s)] [Few C] [Few I]

theorem easy_table (κ : ∀ s, C s → (E.cipher s).Instance) : Easy fun s (X : I s → Texts M s) => table M s (κ s) X :=
  .matrix fun c i => ((M.easy fun s => κ s (c s).1).comp (Easy.id.apply i)).apply fun s => (c s).2

/-- The table of many independent keys looks uniform, given the groups (Lemma 10.6(b)). -/
theorem hidden_table :
    Hidden fun s => ((E.instances s).iid (C s)).bind fun κ => law fun X : I s → Texts M s => (X, table M s κ X) := by
  have one := (M.hidden I).map_side (Easy.id.prodMk (.const fun _ => ()))
  have all := Hidden.shared (J := C) (fun s => unif (I s → Texts M s)) (key := fun s _ => E.instances s)
    (leak := fun _ _ _ => ()) (F := fun s _ κ X i => (E.cipher s).plainSum (M.degree s) κ (X i))
    (fun _ κ => .pi fun i => (M.easy κ).comp (Easy.id.apply i)) fun _ => one.congr (by same_draws)
  have arrange : Easy fun s (Z : C s → I s → Mon M s → F2) => of fun (c : C s × Mon M s) i => Z c.1 i c.2 :=
    .matrix fun c i => ((Easy.id.apply fun s => (c s).1).apply i).apply fun s => (c s).2
  refine (all.map Easy.id.fst (arrange.comp Easy.id.snd) (.of_forall fun s _ => ?_)).congr (by unfold table; same_draws)
  exact Noise.law_additive (fun _ _ => rfl) fun T => ⟨fun j i m => T (j, m) i, rfl⟩

/-- The keys on the support of `e` may be fixed to `κ₀`. -/
theorem hiddenOff_table (e : ∀ s, C s → F2) (κ₀ : ∀ s, C s → (E.cipher s).Instance) :
    HiddenOff (fun s (c : C s × Mon M s) => e s c.1) fun s => ((E.instances s).iid (C s)).bind fun κ =>
      law fun X : I s → Texts M s => (X, table M s (fun j => if e s j = 0 then κ j else κ₀ s j) X) := by
  refine (HiddenOff.of_hidden (hidden_table (C := C) (I := I) M) (fun s (c : C s × Mon M s) => e s c.1)
    (easy_table M κ₀)).congr fun s => ?_
  same_law φ
  refine Law.ex_congr _ fun κ => Law.ex_congr _ fun X => congrArg (fun T => φ (X, T)) (Matrix.ext fun c i => ?_)
  by_cases zero : e s c.1 = 0 <;> simp [table, zero]

/-- The keys outside the support of `e` occur only in their rows of the table, so the new equations look uniform. -/
theorem hidden_expansion {R : ℕ → Type} [∀ s, Fintype (R s)] (e : ∀ s, C s → F2)
    (room : Negl fun s => 2 ^ (hammingNorm (e s) * card (Mon M s)) / 2 ^ card (R s)) :
    Hidden fun s => ((E.instances s).iid (C s)).bind fun κ => (unif (I s → Texts M s)).bind fun X =>
      (unif (Matrix (R s) (I s) F2)).bind fun Λ => law fun H : Matrix (C s × Mon M s) (R s) F2 =>
        ((X, secret M s κ (e s), secret M s κ (e s) ᵥ* table M s κ X), H * Λ + table M s κ X) := by
  let merge (s) (κ₀ κ : C s → (E.cipher s).Instance) (j : C s) := if e s j = 0 then κ j else κ₀ j
  have weight (s : ℕ) : hammingNorm (fun c : C s × Mon M s => e s c.1) = hammingNorm (e s) * card (Mon M s) := by
    rw [hammingNorm_eq_sum, hammingNorm_eq_sum, Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => (Finset.sum_const (if e s j = 0 then 0 else 1)).trans (Nat.mul_comm _ _)
  have fixed : Hidden fun s => ((E.instances s).iid (C s)).bind fun κ₀ =>
      (unif (Matrix (C s × Mon M s) (R s) F2)).bind fun H => (unif (Matrix (R s) (I s) F2)).bind fun Λ =>
      ((E.instances s).iid (C s)).bind fun κ => law fun X : I s → Texts M s =>
        ((X, secret M s κ₀ (e s), secret M s κ₀ (e s) ᵥ* table M s κ₀ X), table M s (merge s κ₀ κ) X + H * Λ) := by
    refine .bind _ fun κ₀ _ => ?_
    have filled := ((hiddenOff_table (I := I) M e κ₀).fill (R := R) (by simpa only [weight] using room)).map_side
      (Easy.id.prodMk ((Easy.const fun s => secret M s (κ₀ s) (e s)).prodMk
        (easy_vecMul (.const fun s => secret M s (κ₀ s) (e s)) (easy_table M κ₀))))
    exact filled.congr (by unfold merge; same_draws)
  refine fixed.congr fun s => ?_
  same_law φ
  refine (ex_iid_split _ (e s · = 0) _).trans (Law.ex_congr _ fun κ₀ => ?_)
  draw κ from (E.instances s).iid (C s)
  draw X from unif (I s → Texts M s)
  refine (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun H => Law.ex_congr _ fun Λ => ?_)
  have same_noise : secret M s (merge s κ₀ κ) (e s) ᵥ* table M s (merge s κ₀ κ) X =
      secret M s κ₀ (e s) ᵥ* table M s κ₀ X := funext fun i => by
    simp only [secret_vecMul_table]
    exact Finset.sum_congr rfl fun j _ => by by_cases zero : e s j = 0 <;> simp [merge, zero]
  have same_secret : secret M s (merge s κ₀ κ) (e s) = secret M s κ₀ (e s) := funext fun c => by
    by_cases zero : e s c.1 = 0 <;> simp [secret, merge, zero]
  rw [← same_noise, ← same_secret, add_comm]

/-- The vector `e ⊗ ψ` is hard to find from any number of equations, even given the groups that make their noise. -/
theorem hard_equations :
    Hard fun s => ((E.instances s).iid (few.Col s)).bind fun κ => (unif (I s → Texts M s)).bind fun X =>
      (few.error s).bind fun e => law fun A : Matrix (I s) (few.Col s × Mon M s) F2 =>
        ((X, A, A *ᵥ secret M s κ e + secret M s κ e ᵥ* table M s κ X), secret M s κ e) := by
  have hidden : Hidden fun s => (few.error s).bind fun e => ((E.instances s).iid (few.Col s)).bind fun κ =>
      (unif (I s → Texts M s)).bind fun X => (unif (Matrix (Fin (2 ^ s)) (I s) F2)).bind fun Λ =>
        law fun H : Matrix (few.Col s × Mon M s) (Fin (2 ^ s)) F2 =>
          ((X, secret M s κ e, secret M s κ e ᵥ* table M s κ X), H * Λ + table M s κ X) := by
    refine .bind _ fun e he => hidden_expansion M e (.two_pow_div fun c => ?_)
    filter_upwards [few.sparse, ((few.small_weight.mul M.small_mon).add ((Small.const c).mul .id)).le_two_pow]
      with s sparse small
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (sparse _ (he s))) _)
      (small.trans (Fintype.card_fin _).ge)
  refine (hard_expand (fun s => ((E.instances s).iid (few.Col s)).prod
    ((unif (I s → Texts M s)).prod (unif (Matrix (Fin (2 ^ s)) (I s) F2))))
    (fun s a => (few.error s).map (secret M s a.1)) (fun _ a => a.2.1) (fun _ a => a.2.2)
    (fun s a => table M s a.1 a.2.1) (fun a => ?_) (hidden.congr fun s => ?_)).congr (by same_draws)
  · simpa only [add_zero] using
      hard_syndrome_map few.hard (fun s => secret M s (a s).1) (fun _ => 0) (.of_forall fun s => secret_injective M s _)
  · same_law φ
    simp only [Law.ex_comm _ (few.error s)]

/-- So the values of these equations look uniform. -/
theorem hidden_equations :
    Hidden fun s => ((E.instances s).iid (few.Col s)).bind fun κ => (unif (I s → Texts M s)).bind fun X =>
      (few.error s).bind fun e => law fun A : Matrix (I s) (few.Col s × Mon M s) F2 =>
        ((X, A), A *ᵥ secret M s κ e + secret M s κ e ᵥ* table M s κ X) := by
  have decision := hidden_of_hard
    (ρ := fun s => ((E.instances s).iid (few.Col s)).prod ((unif (I s → Texts M s)).prod (few.error s)))
    (z := fun _ ω => ω.2.1) (e := fun s ω => secret M s ω.1 ω.2.2)
    (ν := fun s ω => secret M s ω.1 ω.2.2 ᵥ* table M s ω.1 ω.2.1)
    ((hard_equations (I := I) M few).congr (by same_draws))
  exact (hidden_assoc decision).congr (by same_draws)

variable {F : ℕ → Type} [∀ s, Fintype (F s)] (Γ : ∀ s, Texts M s → F s → F2) (σ : ∀ s, (E.cipher s).Instance → F s → F2)

/-- An input consists of a group and the coefficients of an equation for `e ⊗ ψ`. -/
abbrev Input (s : ℕ) : Type := Texts M s × (few.Col s × Mon M s → F2)

/-- The features of an input are those of its group, and its coefficients. -/
def features (s : ℕ) (x : Input M few s) : F s ⊕ few.Col s × Mon M s → F2 := Sum.elim (Γ s x.1) x.2

/-- The sum of the errors of the keys on the support of `e`. -/
def err (s : ℕ) (κ : few.Col s → (E.cipher s).Instance) (e : few.Col s → F2) (X : Texts M s) : F2 :=
  ∑ j, e j * ((E.cipher s).plainSum (M.degree s) (κ j) X ⬝ᵥ M.ψ s (κ j) + Γ s X ⬝ᵥ σ s (κ j))

variable {Γ} (easy : Easy Γ)
include easy

theorem easy_features : Easy (features M few Γ) :=
  (Easy.proj (f := fun s (p : (F s → F2) × (few.Col s × Mon M s → F2)) => Sum.elim p.1 p.2)
    fun _ => IsProj.id.fst.sumElim IsProj.id.snd).comp ((easy.comp Easy.id.fst).prodMk Easy.id.snd)

variable [Few F]

theorem easy_err (κ : ∀ s, few.Col s → (E.cipher s).Instance) (e : ∀ s, few.Col s → F2) :
    Easy fun s => err M few Γ σ s (κ s) (e s) := by
  unfold err
  refine Easy.sum (I := few.Col) fun j => (Easy.const fun s => e s (j s)).mul (.add ?_ ?_)
  · exact (M.easy fun s => κ s (j s)).dotProduct (.const fun s => M.ψ s (κ s (j s)))
  · exact easy.dotProduct (.const fun s => σ s (κ s (j s)))

/-- **Lemma 14.1(b).** The errors make a uniform linear function of the features look uniform. -/
theorem hidden_err :
    Hidden fun s => ((E.instances s).iid (few.Col s)).bind fun κ => (few.error s).bind fun e =>
      (unif (F s ⊕ few.Col s × Mon M s → F2)).bind fun a => law fun x : I s → Input M few s =>
        (x, fun i => features M few Γ s (x i) ⬝ᵥ a + err M few Γ σ s κ e (x i).1) := by
  let inputs (s) (p : (I s → Texts M s) × Matrix (I s) (few.Col s × Mon M s) F2) (i : I s) : Input M few s :=
    (p.1 i, p.2 i)
  have easy_inputs : Easy inputs := .pi fun i => (Easy.id.fst.apply i).prodMk (.pi fun c => Easy.id.snd.entry i c)
  have shifted : Hidden fun s => (unif (F s ⊕ few.Col s × Mon M s → F2)).bind fun a =>
      ((E.instances s).iid (few.Col s)).bind fun κ => (unif (I s → Texts M s)).bind fun X => (few.error s).bind fun e =>
        law fun A : Matrix (I s) (few.Col s × Mon M s) F2 => (inputs s (X, A), A *ᵥ secret M s κ e +
          secret M s κ e ᵥ* table M s κ X + fun i => features M few Γ s (inputs s (X, A) i) ⬝ᵥ a) := by
    refine .bind _ fun a _ => ?_
    have linear : Easy fun s p i => features M few Γ s (inputs s p i) ⬝ᵥ a s :=
      .pi fun i => ((easy_features M few easy).comp (easy_inputs.apply i)).dotProduct (.const a)
    exact (hidden_add (hidden_equations (I := I) M few) easy_inputs linear).congr (by same_draws)
  refine shifted.congr fun s => ?_
  same_law φ
  draw κ from (E.instances s).iid (few.Col s)
  draw e from few.error s
  -- the equations differ from the errors by a linear function of the features, which the uniform one absorbs
  refine (ex_shift (Sum.elim (∑ j, e j • σ s (κ j)) (secret M s κ e)) _).trans <| Law.ex_congr _ fun a =>
    (ex_of_onto (fun X A => inputs s (X, A)) (fun _ _ _ _ => rfl)
      (fun x => ⟨fun i => (x i).1, of fun i => (x i).2, rfl⟩) _).trans <|
    Law.ex_congr _ fun X => Law.ex_congr _ fun A => congrArg (fun y => φ (inputs s (X, A), y)) (funext fun i => ?_)
  have linear : features M few Γ s (X i, A i) ⬝ᵥ Sum.elim (∑ j, e j • σ s (κ j)) (secret M s κ e) =
      ∑ j, e j * (Γ s (X i) ⬝ᵥ σ s (κ j)) + (A *ᵥ secret M s κ e) i := by
    simp only [features, sumElim_dotProduct_sumElim, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rfl
  simp only [err, inputs, Pi.add_apply, dotProduct_add, linear, secret_vecMul_table, mul_add, Finset.sum_add_distrib]
  linear_combination CharTwo.add_self_eq_zero (∑ j, e j * (Γ s (X i) ⬝ᵥ σ s (κ j)))

end Errors

open Errors in
/-- **Lemma 14.1(a) and (b).** The errors of the cipher's equations are a sparse noise that hides a linear function. -/
theorem exists_sparseNoise {E : Secure} (M : Masks E) (few : FewChecks) (n : ℕ) :
    Nonempty (SparseNoise (fun s => Fin (2 ^ ((n + 1) * s)) ⊕ few.Col s × Mon M s) n) := by
  obtain ⟨Γ, σ, easy, -, rare⟩ := M.relation fun s => Fin (2 ^ ((n + 1) * s))
  refine ⟨{
    Input := Input M few
    Key := fun s => (few.Col s → (E.cipher s).Instance) × (few.Col s → F2)
    key := fun s => ((E.instances s).iid (few.Col s)).prod (few.error s)
    features := features M few Γ
    err := fun s k x => err M few Γ σ s k.1 k.2 x.1
    easy_features := easy_features M few easy
    easy_err := fun k => (easy_err M few σ easy (fun s => (k s).1) fun s => (k s).2).comp Easy.id.fst
    hidden := fun I _ _ => (hidden_err (I := I) M few σ easy).congr (by same_draws)
    rare := ?_ }⟩
  filter_upwards [rare, few.sparse, (few.small_weight.mul M.small_loss).le_two_pow] with s rare sparse small k hk
  refine le_trans (Law.pr_mono _ fun x hx => ?_) ((Law.pr_exists_mem_le_card_mul _ {j | k.2 j ≠ 0}
    fun j _ => (pr_unif_fst _).trans_le (rare (k.1 j))).trans ?_)
  · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact ⟨j, by simpa using left_ne_zero_of_mul hj, mt LinearBits.add_eq_zero.2 (right_ne_zero_of_mul hj)⟩
  · rw [Fintype.card_fin, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul, add_mul, one_mul,
      add_comm, pow_add]
    exact_mod_cast Nat.mul_le_mul_right (2 ^ (n * s))
      ((Nat.mul_le_mul_right _ (sparse _ (Law.mem_support_prod.1 hk).2)).trans small)

end CipherToDecoding.Rates
