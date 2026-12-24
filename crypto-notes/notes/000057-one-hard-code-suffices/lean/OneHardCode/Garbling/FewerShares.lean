import OneHardCode.Garbling.Wires
import OneHardCode.Garbling.Ramp
import OneHardCode.Ring.Numbers

/-!
# Fewer shares

The ring gives a sharing with too many shares to garble a program with a long key. It can still garble programs with a short key.
Cover each input wire by two pads, sealed under two keys, and let the input be a secret sharing of both keys. A new share collects
the programs that use one of the keys, and whose monomials avoid one part of the input. It says nothing about the other key, whose
pads hide everything. There are far fewer parts than there were shares.

This is the induction step of Lemma 15.15, which halves the number of share bits again and again. Here the parts are small, and
two applications suffice.
-/

noncomputable section
namespace OneHardCode.Planting
open Complexity Cryptography Fintype

variable {P K V : Type} [AddCommGroup P] [Fintype K] [AddCommGroup V] {noise : Set V} {uniform : Prop} {t t' k j a c : ℕ} {ε : ℝ}

/-- The texts of two tables of pads, and the cover: the sum of both tables and of a polynomial `C`. -/
def twoTables (θ : Bool → PadTable (Monomial K t) P V) (C : Monomial K t → V) : (Bool × Monomial K t → P) × (Monomial K t → V) :=
  (fun q => (θ q.1).1 q.2, ∑ d, (θ d).2 + C)

/-- With table `d` fixed, the other table makes the cover look uniform. -/
theorem looksLike_twoTables [Finite V] {μ : Law (PadTable (Monomial K t) P V)} (hidden : LooksLike ε μ (unif _))
    (θ : Bool → PadTable (Monomial K t) P V) (d : Bool) (C : Monomial K t → V) :
    LooksLike ε (μ.map fun other => twoTables (Function.update θ (!d) other) C) (unif _) :=
  (hidden.map (fun texts (q : Bool × Monomial K t) => if q.1 = !d then texts q.2 else (θ q.1).1 q.2) (· + ((θ d).2 + C))).congr
    (μ.map_congr fun other => Prod.ext (funext fun q => by by_cases e : q.1 = !d <;> simp [twoTables, e])
      (by cases d <;> simp [twoTables] <;> abel)) (law_add_right _)

variable [Module F2 V]

/-- The program for the key `d` and the monomial `B` reads the variables of `B`, and that key. -/
def Ramp.view (R : Ramp K (Bool → Str k) t j) (q : Bool × Monomial K t) (x : K → F2) : Fin t ⊕ Fin k → F2 :=
  Sum.elim (factors q.2 x) (R.recover x q.1)

/-- It reopens its pad if the monomial is one. -/
def reopenIfLive (reopen : P → Str k → V) (p : P) (y : Fin t ⊕ Fin k → F2) : V :=
  (∏ i, y (.inl i)) • reopen p fun i => y (.inr i)

variable [Finite V]

namespace WireSystem
variable {R : Ramp K (Bool → Str k) t j} {reopen : P → Str k → V}
  (W : WireSystem noise uniform (reopenIfLive reopen) R.view t a c ε) (key : PadTable (Monomial K t) P V → Str k)

/-- Besides its trace, a live monomial contributes the noise of its pad and, for one of the two keys, its input wire. -/
def liveTerms (d : Bool) (θ : PadTable (Monomial K t) P V) (B : Monomial K t) : (W.Entry → V) → V :=
  (fun _ => θ.2 B + reopen (θ.1 B) (key θ)) + (if d then 1 else 0 : F2) • fun Λ : W.Entry → V => Λ (W.input B)

open Classical in
/-- The terms of the relation that belong to one key, and to the monomials that avoid one part. -/
def collect (s : R.Part × Bool) (θ : PadTable (Monomial K t) P V) (x : K → F2)
    (traces : Bool × Monomial K t → (W.Entry → V) → V) : (W.Entry → V) → V :=
  ∑ B with R.avoided B = s.1, (traces (s.2, B) + monomials x B • W.liveTerms key s.2 θ B)

theorem sum_collect (d : Bool) (θ : PadTable (Monomial K t) P V) (x : K → F2) (traces : Bool × Monomial K t → (W.Entry → V) → V)
    (Λ : W.Entry → V) :
    ∑ part, W.collect key (part, d) θ x traces Λ = ∑ B, (traces (d, B) Λ + monomials x B • W.liveTerms key d θ B Λ) := by
  classical
  simp only [collect, Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
  exact Finset.sum_fiberwise _ R.avoided _

/-- **The new share** for a part and a key. -/
def newShare (θ : Bool → PadTable (Monomial K t) P V) (x : K → F2) (ω : W.Coins) (s : R.Part × Bool) : (W.Entry → V) → V :=
  W.collect key s (θ s.2) x fun q => W.trace ω q ((θ q.1).1 q.2) (R.view q x)

variable {θ : Bool → PadTable (Monomial K t) P V} {x : K → F2} {ω : W.Coins}

theorem short_newShare (correct : ∀ d B, (θ d).2 B + reopen ((θ d).1 B) (key (θ d)) ∈ noise) (drawn : ω ∈ W.coins.support)
    (s : R.Part × Bool) : Short noise (card (Monomial K t) * (2 ^ c + 2)) (W.newShare key θ x ω s) := by
  have live (B) : Short noise 2 (W.liveTerms key s.2 (θ s.2) B) :=
    (short_noise (correct s.2 B)).add (SumOf.smul (short_entry (W.input B)) _)
  refine (SumOf.sum _ fun B => (W.short ω drawn _ _ _).add ((live B).smul _)).mono
    ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- The new shares add up to the constant that was put in the cover. -/
theorem sum_newShare (recovers : R.recover x = fun d => key (θ d)) (target : V) :
    ∑ s, W.newShare key θ x ω s (W.list ω (twoTables θ (constant target))) = target := by
  have identity := W.correct ω (twoTables θ (constant target)) x
  generalize W.list ω (twoTables θ (constant target)) = Λ at identity ⊢
  simp only [twoTables, codeword_add_left, codeword_constant] at identity
  have live : ∑ d, ∑ B, monomials x B • W.liveTerms key d (θ d) B Λ = codeword (fun B => Λ (W.input B)) (monomials x) +
      (codeword (∑ d, (θ d).2) (monomials x) + ∑ q : Bool × _, reopenIfLive reopen ((θ q.1).1 q.2) (R.view q x)) := by
    simp only [liveTerms, reopenIfLive, Ramp.view, Sum.elim_inl, Sum.elim_inr, prod_factors, recovers, sum_prod_type, sum_bool,
      codeword_def, Pi.add_apply, Pi.zero_apply, ite_true, Bool.false_eq_true, ite_false, one_smul, zero_smul, add_zero, smul_add,
      smul_zero, Finset.sum_add_distrib, Finset.sum_const_zero]
    abel
  have total : ∑ s, W.newShare key θ x ω s Λ =
      ∑ q : Bool × _, W.trace ω q ((θ q.1).1 q.2) (R.view q x) Λ + ∑ d, ∑ B, monomials x B • W.liveTerms key d (θ d) B Λ := by
    rw [sum_prod_type_right]
    simp only [newShare, sum_collect, sum_prod_type, Finset.sum_add_distrib]
  rw [total, live, ← add_assoc, add_comm _ (codeword (fun B => Λ (W.input B)) _), identity]
  cancel_pairs

/-- **One new share reveals nothing.** It depends only on the table of its own key and on the bits outside its part. Fix those.
The pads of the other table remain random, and they make the cover look uniform. -/
theorem looksLike_newShare {μ : Law (PadTable (Monomial K t) P V)} (hidden : LooksLike ε μ (unif _)) (s : R.Part × Bool) :
    LooksLike (2 * (2 ^ a * (ε + ε)))
      ((μ.iid Bool).bind fun θ => (R.deal fun d => key (θ d)).bind fun x => W.coins.bind fun ω => law fun target =>
        (W.newShare key θ x ω s, W.list ω (twoTables θ (constant target)), target)) (W.ideal.prod (unif V)) := by
  classical
  obtain ⟨part, d⟩ := s
  obtain ⟨base, lift, deals, outside⟩ := R.hides part
  have fixed := LooksLike.bind (μ.iid Bool) fun θ => LooksLike.bind base fun z => LooksLike.with_coin (μ := μ.prod W.coins)
    (σ := fun r => W.collect key (part, d) (θ d) z fun q =>
      W.trace r.2 q ((Function.update θ (!d) r.1 q.1).1 q.2) (Sum.elim (factors q.2 z) (key (θ d))))
    (X := fun r target => W.list r.2 (twoTables (Function.update θ (!d) r.1) (constant target)))
    (fun target => (W.secure (fun q => Sum.elim (factors q.2 z) (key (θ d)))
      (looksLike_twoTables hidden θ d (constant target))).given (W.collect key (part, d) (θ d) z) (by unfold collect; affine))
    (unif V)
  refine fixed.congr ?_ rfl
  conv_rhs => rw [Law.iid, ← Law.pi_resample_one _ (!d)]
  simp only [deals]
  nest
  refine Law.bind_congr (μ.iid Bool) fun θ => (Law.bind_comm base μ _).trans <| μ.bind_congr fun other =>
    base.bind_congr_support fun z hz => W.coins.bind_congr fun ω => (unif V).map_congr fun target => Prod.ext ?_ rfl
  simp only [newShare, collect]
  refine Finset.sum_congr rfl fun B hB => ?_
  have same (κ) : factors B (z + lift κ) = factors B z :=
    factors_congr fun i hi => by simp [outside κ B (Finset.mem_filter.1 hB).2 i hi]
  have recovers (κ) : R.recover (z + lift κ) = κ := R.correct κ _ (deals κ ▸ Law.mem_support_map.2 ⟨z, hz, rfl⟩)
  simp only [Ramp.view, ← prod_factors, same, recovers, Function.update_of_ne (Bool.not_ne_self d).symm]

end WireSystem

/-- A sharing with `2 ^ (t + 1)` shares gives one with a share for each part of a secret sharing and each of two keys. -/
theorem Sharing.regroup (S : Sharing noise uniform (t + 1) a c ε) (pads : Sealed noise (Monomial K t) k a c ε)
    (split : Splittable noise) (R : Ramp K (Bool → Str k) t j) (room : j + 3 ≤ t') (inputs : card (Monomial K t) ≤ 2 ^ c)
    (few : card (Monomial (Fin t ⊕ Fin k) (t + 1)) ≤ 2 ^ c) (ht : t + 1 ≤ 2 ^ c) (large : 100 ≤ c) (le : c ≤ a) :
    Nonempty (Sharing noise uniform t' (8 * (4 * a)) (32 * c) (2 ^ (70 * a) * ε)) := by
  obtain ⟨P, _, reopen, μ, key, computes, hidden, correct⟩ := pads
  have nonneg := S.nonneg
  have recover := R.affine
  have program : Computes (reopenIfLive (t := t) reopen) (4 * a) (4 * c) :=
    computes.guarded (key := fun x i => x.2 (Sum.inr i)) (.refl _) ((Bit.prod Sum.inl).mono ht ht)
      (fun i => (Bit.read (.key _)).mono Nat.one_le_two_pow Nat.one_le_two_pow) large le
  obtain ⟨W⟩ := (S.mono (by omega) (by omega) le_rfl).wireSystem (view := R.view) program
    (fun q => by have := factors_affine q.2; unfold Ramp.view; affine) (by rw [card_prod, card_bool]; count_bits) (by count_bits)
    (by count_bits) (by omega) (by omega)
  have : Nonempty R.Part := ⟨R.avoided .one⟩
  have fits : card (R.Part × Bool) + 4 ≤ 2 ^ t' := by
    have := R.card_le
    have := Nat.two_pow_pos j
    exact Exponent.mono (by rw [card_prod, card_bool, pow_add]; omega) room
  -- Draw the two tables, an input that shares their keys, the gates, and the target.
  refine Sharing.of_noisy split fits W.toListLaw
    ((μ.iid Bool).bind fun θ => ((R.deal fun d => key (θ d)).prod (W.coins.prod (unif V))).map fun r => (θ, r))
    (fun (θ, _, ω, target) => W.list ω (twoTables θ (constant target))) (fun (_, _, _, target) => target)
    (fun (θ, x, ω, _) => W.newShare key θ x ω) (fun _ drawn s => ?_) (fun _ drawn => ?_)
    fun s => ((W.looksLike_newShare key hidden s).mono (δ := 2 ^ (70 * a) * ε) (by count_bits) :)
  all_goals
    obtain ⟨θ, hθ, second⟩ := Law.mem_support_bind.1 drawn
    obtain ⟨⟨x, ω, target⟩, rest, rfl⟩ := Law.mem_support_map.1 second
    simp only [Law.mem_support_prod] at rest
  · exact (W.short_newShare key (fun d => correct _ (Law.mem_support_pi.1 hθ d)) rest.2.1 s).mono (by count_bits)
  · simpa only [W.sum_newShare key (R.correct _ _ rest.1), F2.module_add_self] using split.zero_mem

/-- **Fewer shares** (Lemma 15.15). -/
theorem Sharing.fewerShares {c₀ : ℕ} (S : Sharing noise uniform (t + 1) a c ε) (split : Splittable noise)
    (pads : ∀ (Name : Type) [Fintype Name], card Name ≤ 2 ^ c → Sealed noise Name k a c ε) (numbers : Reducible k t t' c₀)
    (cheap : c₀ ≤ c) (large : 100 ≤ c) (le : c ≤ a) :
    Nonempty (Sharing noise uniform t' (8 * (4 * a)) (32 * c) (2 ^ (70 * a) * ε)) := by
  obtain ⟨r, h, j, m, blocks, enough, room, bits, few⟩ := numbers
  obtain ⟨R⟩ := exists_ramp (Keys := Bool → Str k) (h := h) blocks (by simpa using enough)
  have inputs : card (Monomial (Fin (t + r) × Fin h) t) ≤ 2 ^ c :=
    Exponent.mono (card_monomial_le (by simpa using bits)) (by linarith)
  have views : card (Fin t ⊕ Fin k) ≤ 2 ^ m * (t + 1) := by
    simp only [card_sum, card_fin]
    linarith [Nat.le_mul_of_pos_right t (Nat.pos_of_lt_mul_left enough), Nat.two_pow_pos m, Nat.zero_le (r * j)]
  exact S.regroup (pads _ inputs) split R room inputs (Exponent.mono (card_monomial_le views) (few.trans cheap))
    (Exponent.mono (Exponent.any _) (by linarith [Nat.zero_le (m * t)])) large le

end OneHardCode.Planting
