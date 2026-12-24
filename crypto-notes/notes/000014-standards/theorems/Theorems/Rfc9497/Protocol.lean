import Standards.Rfc9497.Lemmas
import Theorems.Field
import Theorems.Rfc8017.Primitives

/-! RFC 9497, sections 2 and 3, for any ciphersuite whose group is as 2.1 describes it. -/
namespace Standards.Rfc9497
open Rfc8017 (I2OSP I2OSP_eq_none)
open Rfc8032 (ascii)

/-- What 2.1 asks of a group. `Log A a` says that `A` represents the multiple `a` of the generator, which identifies
the group with the integers modulo its prime order. -/
structure Group.Lawful (G : Group) (Log : G.Element → G.Scalar → Prop) : Prop where
  identity : Log G.Identity 0
  generator : Log G.Generator 1
  add {A B a b} : Log A a → Log B b → Log (A + B) (a + b)
  neg {A a} : Log A a → Log (-A) (-a)
  mul {A a} (k : G.Scalar) : Log A a → Log (k * A) (k * a)
  equal {A B a b} : Log A a → Log B b → (A == B ↔ a = b)
  hash {x DST A} : G.hashToGroup x DST = some A → ∃ a, Log A a
  serialize {A a} : Log A a → a ≠ 0 → (G.SerializeElement A).isSome
  canonical {A B a b} : Log A a → Log B b → (G.SerializeElement A = G.SerializeElement B ↔ a = b)
  deserialize {buf A} : G.DeserializeElement buf = some A → (∃ a ≠ 0, Log A a) ∧ G.SerializeElement A = some buf
  deserialize_serialize {buf A a} : Log A a → a ≠ 0 → G.SerializeElement A = some buf →
    ∃ A', G.DeserializeElement buf = some A' ∧ Log A' a
  scalar {buf s} : G.DeserializeScalar buf = some s ↔ G.SerializeScalar s = buf

/-- The lengths fit in two bytes, and the hash functions take the strings that the protocols give them. -/
structure Ciphersuite.Total (G : Ciphersuite) : Prop where
  sizes : G.Ne < 2 ^ 16 ∧ G.Nh < 2 ^ 16
  hashes {x DST : Bytes} : x.length < 2 ^ 32 → DST.length ≤ 255 →
    (G.hashToGroup x DST).isSome ∧ (G.hashToScalar x DST).isSome ∧ (G.Hash x).isSome

/-- The mode and the identifier can be read from the context string. -/
theorem CreateContextString_inj {mode mode' identifier identifier'} :
    CreateContextString mode identifier = CreateContextString mode' identifier' ↔
      mode = mode' ∧ identifier = identifier' := by simp [CreateContextString]

theorem modes_distinct : [modeOPRF, modeVOPRF, modePOPRF].Nodup := by decide

variable {G : Ciphersuite} [GF.OddPrime G.Order] {Log : G.Element → G.Scalar → Prop} (h : G.toGroup.Lawful Log)
  {ctx : Bytes} {m : ℕ}

theorem Group.mul_ScalarInverse {s : G.Scalar} (hs : s ≠ 0) : s * G.ScalarInverse s hs = 1 := mul_inv_cancel₀ hs

include h

theorem Group.Lawful.multGen (k) : Log (G.ScalarMultGen k) k := by
  simpa [Group.ScalarMultGen] using h.mul k h.generator

omit [GF.OddPrime G.Order] in
theorem DeserializeProof_eq_some {buf proof} : DeserializeProof G buf = some proof ↔ SerializeProof G proof = buf := by
  simp only [DeserializeProof, SerializeProof, Option.bind_eq_bind, Option.bind_eq_some_iff, h.scalar, Option.pure_def,
    Option.some.injEq, ← Vector.toList_inj, toList_first, Vector.toList_append]
  constructor
  · rintro ⟨c, hc, s, hs, rfl⟩
    rw [hc, hs, List.take_of_length_le (l := .drop ..) (by simp), List.take_append_drop]
  · intro e; exact ⟨proof.1, by simp [← e], proof.2, by simp [← e, List.take_of_length_le], rfl⟩

/-! ## Proofs -/

omit [GF.OddPrime G.Order] in
private theorem framed_congr {A A' a} (hA : Log A a) (hA' : Log A' a) : framed G A = framed G A' := by
  simp only [framed, (h.canonical hA hA').2 rfl]

section
variable {A A' B B' : G.Element} {C C' D D' : Vector G.Element m} {a b k : G.Scalar} {γ δ : Fin m → G.Scalar}

omit [GF.OddPrime G.Order] in
private theorem weights_congr (hB : Log B b) (hB' : Log B' b) (hC : ∀ i, Log C[i] (γ i)) (hC' : ∀ i, Log C'[i] (γ i))
    (hD : ∀ i, Log D[i] (δ i)) (hD' : ∀ i, Log D'[i] (δ i)) : weights G ctx B C D = weights G ctx B' C' D' := by
  simp only [weights, framed_congr h hB hB', fun i => framed_congr h (hC i) (hC' i), fun i => framed_congr h (hD i) (hD' i)]

private theorem log_composite (hC : ∀ i, Log C[i] (γ i)) (d) :
    Log (composite G d C) (d.map fun x => x.2 * γ x.1).sum := by
  rw [List.sum_eq_foldl, List.foldl_map]
  exact List.foldl_rel h.identity fun x _ _ _ l => add_comm _ (x.2 * γ x.1) ▸ h.add (h.mul _ (hC _)) l

variable [NeZero m]

/-- The two functions give the same elements if `k * C[i] == D[i]`. -/
theorem ComputeCompositesFast_eq_ComputeComposites (hC : ∀ i, Log C[i] (γ i)) (hD : ∀ i, Log D[i] (k * γ i)) :
    Option.Rel (fun x y => x.1 = y.1 ∧ x.2 == y.2) (ComputeCompositesFast G ctx k B C D) (ComputeComposites G ctx B C D) := by
  rw [ComputeCompositesFast_eq, ComputeComposites_eq]
  cases weights G ctx B C D
  · exact .none
  · exact .some ⟨rfl, (h.equal (h.mul k (log_composite h hC _)) (log_composite h hD _)).2
      (by simp [← List.sum_map_mul_left, mul_left_comm])⟩

/-- A proof of a true statement verifies, in whichever way the verifier represents the elements. -/
theorem VerifyProof_GenerateProof (hA : Log A a ∧ Log A' a) (hB : Log B (k * a) ∧ Log B' (k * a))
    (hC : ∀ i, Log C[i] (γ i) ∧ Log C'[i] (γ i)) (hD : ∀ i, Log D[i] (k * γ i) ∧ Log D'[i] (k * γ i)) {r proof}
    (e : GenerateProof G ctx k A B C D r = some proof) : VerifyProof G ctx A' B' C' D' proof = some true := by
  simp only [GenerateProof_eq, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨d, hd, c, hc, rfl⟩ := e
  have M := log_composite h (hC · |>.1) d
  have M' := log_composite h (hC · |>.2) d
  have Z' := log_composite h (hD · |>.2) d
  simp only [mul_left_comm _ k, List.sum_map_mul_left] at Z'
  have t2 := h.add (h.mul (r - c * k) hA.2) (h.mul c hB.2)
  have t3 := h.add (h.mul (r - c * k) M') (h.mul c Z')
  rw [show ∀ x, (r - c * k) * x + c * (k * x) = r * x from fun _ => by ring] at t2 t3
  rw [VerifyProof_eq, ← weights_congr h hB.1 hB.2 (hC · |>.1) (hC · |>.2) (hD · |>.1) (hD · |>.2), hd]
  simp only [challenge, framed_congr h hB.1 hB.2, framed_congr h M M', framed_congr h (h.mul k M) Z',
    framed_congr h (h.mul r hA.1) t2, framed_congr h (h.mul r M) t3] at hc
  exact (congrArg (Option.bind · _) hc).trans (by simp)

omit [NeZero m] in
/-- If `Z` is not `k * M`, then at most one pair `(c, s)` leads the verifier to given values of `t2` and `t3`. -/
theorem challenge_unique {M Z : G.Element} {μ ζ c s c' s' : G.Scalar} (hA : Log A a) (ha : a ≠ 0) (hB : Log B (k * a))
    (hM : Log M μ) (hZ : Log Z ζ) (ne : ζ ≠ k * μ) (e₂ : s * A + c * B == s' * A + c' * B)
    (e₃ : s * M + c * Z == s' * M + c' * Z) : c = c' ∧ s = s' := by
  rw [h.equal (h.add (h.mul _ hA) (h.mul _ hB)) (h.add (h.mul _ hA) (h.mul _ hB))] at e₂
  rw [h.equal (h.add (h.mul _ hM) (h.mul _ hZ)) (h.add (h.mul _ hM) (h.mul _ hZ))] at e₃
  have e : s + c * k = s' + c' * k := mul_right_cancel₀ ha (by linear_combination e₂)
  obtain rfl : c = c' := mul_right_cancel₀ (sub_ne_zero.2 ne) (by linear_combination e₃ - μ * e)
  exact ⟨rfl, add_right_cancel e⟩

omit [NeZero m] in
/-- If `D[j]` is not `k * C[j]`, then at most one value of `dj` makes `Z` equal to `k * M`, for given values of the others. -/
theorem weight_unique (hC : ∀ i, Log C[i] (γ i)) (hD : ∀ i, Log D[i] (δ i)) {j} (ne : δ j ≠ k * γ j) {d d' dj dj'}
    (e : composite G (d ++ (j, dj) :: d') D == k * composite G (d ++ (j, dj) :: d') C)
    (e' : composite G (d ++ (j, dj') :: d') D == k * composite G (d ++ (j, dj') :: d') C) : dj = dj' := by
  rw [h.equal (log_composite h hD _) (h.mul k (log_composite h hC _))] at e e'
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at e e'
  exact mul_right_cancel₀ (sub_ne_zero.2 ne) (by linear_combination e - e')

end

/-! ## Keys -/

theorem GenerateKeyPair_spec (s) : (GenerateKeyPair G s).1 ≠ 0 ∧ Log (GenerateKeyPair G s).2 (GenerateKeyPair G s).1 :=
  ⟨s.2, h.multGen _⟩

theorem deriveKeyPair_spec {seed info skS pkS} (e : deriveKeyPair G ctx seed info = some (skS, pkS)) :
    skS ≠ 0 ∧ Log pkS skS := by
  simp only [deriveKeyPair, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at e
  obtain ⟨_, -, _, e, rfl, rfl⟩ := e
  exact ⟨deriveScalar_ne_zero e, h.multGen _⟩

/-! ## The protocols -/

/-- The two values represent the same element, as a value and its copy after transmission do. -/
def Same (Log : G.Element → G.Scalar → Prop) (A B : G.Element) : Prop := ∃ a, Log A a ∧ Log B a

variable {r : G.RandomScalar} {skS : G.Scalar} {pkS pkS' T : G.Element} {proof : Proof G}

section
variable {input : PrivateInput} {blind blind' : G.RandomScalar} {A A' B B' : G.Element}

omit [GF.OddPrime G.Order] in
private theorem log_input {P} (e : inputElement G ctx input = some P) : ∃ p ≠ 0, Log P p := by
  obtain ⟨e, n⟩ := Option.filter_eq_some_iff.1 e
  obtain ⟨p, hp⟩ := h.hash e
  exact ⟨p, fun z => by simp [bne, (h.equal hp h.identity).2 z] at n, hp⟩

omit [GF.OddPrime G.Order] in
private theorem unique {a b} (ha : Log A a) (hb : Log A b) : a = b := (h.canonical ha hb).1 rfl

omit [GF.OddPrime G.Order] in
private theorem blinded (e : OPRF.Blind G ctx input blind = some (blind', A)) :
    ∃ P p, inputElement G ctx input = some P ∧ p ≠ 0 ∧ Log P p ∧ blind' = blind ∧ Log A (blind * p) := by
  obtain ⟨P, eP, ⟨⟩⟩ := Option.map_eq_some_iff.1 (OPRF.Blind_eq ▸ e)
  obtain ⟨p, n, hp⟩ := log_input h eP
  exact ⟨P, p, eP, n, hp, rfl, h.mul _ hp⟩

/-- The blinded element passes the validation of the server. -/
theorem OPRF.Blind_log (e : Blind G ctx input blind = some (blind', A)) : ∃ a ≠ 0, Log A a :=
  let ⟨_, _, _, n, _, _, l⟩ := blinded h e; ⟨_, mul_ne_zero blind.2 n, l⟩

/-- 7.1: whatever `Blind` sends for one input, it sends for any other that it accepts, with exactly one blind. -/
theorem OPRF.Blind_hides {input' r₀} (e : Blind G ctx input blind = some (blind', A))
    (e' : (Blind G ctx input' r₀).isSome) : ∃! r', ∃ A', Blind G ctx input' r' = some (r', A') ∧ A' == A := by
  obtain ⟨a, n, hA⟩ := Blind_log h e
  obtain ⟨P, p, e', n', hP, -⟩ := blinded h (Option.isSome_iff_exists.1 e').choose_spec
  simp only [Blind_eq, e', Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, exists_eq_left',
    h.equal (h.mul _ hP) hA]
  exact ⟨⟨a / p, div_ne_zero n n'⟩, div_mul_cancel₀ a n', fun y e => Subtype.ext (eq_div_of_mul_eq n' e)⟩

/-- Figure 1. -/
theorem OPRF.correct (e : Blind G ctx input blind = some (blind', A)) (hA : Same Log A A')
    (hB : Same Log (BlindEvaluate G skS A') B') : Finalize G input blind' B' = Evaluate G ctx skS input := by
  obtain ⟨P, p, eP, -, hP, rfl, l⟩ := blinded h e
  obtain ⟨_, l₁, l₂⟩ := hA; obtain rfl := unique h l l₁
  obtain ⟨_, l₃, l₄⟩ := hB; obtain rfl := unique h (h.mul skS l₂) l₃
  have := h.mul blind'.val⁻¹ l₄
  rw [mul_left_comm skS, inv_mul_cancel_left₀ blind'.2] at this
  simp only [Finalize_eq, Evaluate_eq, eP, Option.bind_some, output, framed_congr h this (h.mul skS hP)]

/-- Figure 2. -/
theorem VOPRF.correct (hk : Log pkS skS ∧ Log pkS' skS) (e : Blind G ctx input blind = some (blind', A))
    (hA : Same Log A A') (e' : BlindEvaluate G ctx skS pkS A' r = some (B, proof)) (hB : Same Log B B') :
    Finalize G ctx input blind' B' A pkS' proof = Evaluate G ctx skS input := by
  simp only [BlindEvaluate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at e'
  obtain ⟨_, e', rfl, rfl⟩ := e'
  obtain ⟨a, l, l'⟩ := id hA
  obtain ⟨_, x, y⟩ := id hB
  obtain rfl := unique h (h.mul skS l') x
  rw [Finalize_eq, if_yes (VerifyProof_GenerateProof h (γ := fun _ => a) ⟨h.generator, h.generator⟩ (by simpa)
    (by simp [*]) (by simp [*]) e')]
  exact OPRF.correct h e hA hB

variable {info : PublicInput}

private theorem tweaked (hk : Log pkS skS) (e : POPRF.Blind G ctx input info pkS blind = some (blind', A, T)) :
    OPRF.Blind G ctx input blind = some (blind', A) ∧
      ∃ μ, tweak G ctx info = some μ ∧ skS + μ ≠ 0 ∧ Log T (skS + μ) := by
  simp only [POPRF.Blind_eq, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_left_eq_some,
    Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨μ, hμ, n, P, e, rfl, rfl, rfl⟩ := e
  have l := add_comm μ skS ▸ h.add (h.multGen μ) hk
  exact ⟨by simp [OPRF.Blind_eq, e], μ, hμ, mt (h.equal l h.identity).2 n, l⟩

/-- `Blind` refuses the public inputs for which the server raises InverseError, and those that 3.3.1 refuses. -/
theorem POPRF.Blind_isSome (hk : Log pkS skS) : (Blind G ctx input info pkS blind).isSome ↔
    (∃ μ ∈ tweak G ctx info, skS + μ ≠ 0) ∧ (OPRF.Blind G ctx input blind).isSome := by
  refine ⟨fun e => ?_, fun ⟨⟨μ, hμ, n⟩, e⟩ => ?_⟩
  · obtain ⟨e, μ, hμ, n, -⟩ := tweaked h hk (Option.isSome_iff_exists.1 e).choose_spec
    exact ⟨⟨μ, hμ, n⟩, by simp [e]⟩
  · have := mt (h.equal (add_comm μ skS ▸ h.add (h.multGen μ) hk) h.identity).1 n
    simpa [Blind_eq, OPRF.Blind_eq, Option.mem_def.1 hμ, this] using e

private theorem unblind_correct {μ a} (e : OPRF.Blind G ctx input blind = some (blind', A)) (hμ : tweak G ctx info = some μ)
    (n : skS + μ ≠ 0) (hA : Log A a) (hB : Log B ((skS + μ)⁻¹ * a)) :
    POPRF.unblind G input blind' B info = POPRF.Evaluate G ctx skS input info := by
  obtain ⟨P, p, eP, -, hP, rfl, l⟩ := blinded h e
  obtain rfl := unique h l hA
  have := h.mul blind'.val⁻¹ hB
  rw [mul_left_comm _ blind'.val, inv_mul_cancel_left₀ blind'.2] at this
  simp only [POPRF.unblind_eq, POPRF.Evaluate_eq, eP, hμ, n, Option.bind_eq_bind, Option.bind_some, ite_false, POPRF.output,
    framed_congr h this (h.mul _ hP)]

end

section
variable [NeZero m] {inputs : Vector PrivateInput m} {blinds blinds' : Vector G.RandomScalar m}
  {C C' D D' : Vector G.Element m}

/-- Figure 2, for a batch. -/
theorem VOPRF.Batch.correct (hk : Log pkS skS ∧ Log pkS' skS)
    (e : ∀ i : Fin m, OPRF.Blind G ctx inputs[i] blinds[i] = some (blinds'[i], C[i])) (hC : ∀ i : Fin m, Same Log C[i] C'[i])
    (e' : BlindEvaluate G ctx skS pkS C' r = some (D, proof)) (hD : ∀ i : Fin m, Same Log D[i] D'[i]) :
    Finalize G ctx inputs blinds' D' C pkS' proof =
      (Vector.finRange m).mapM fun i : Fin m => OPRF.Evaluate G ctx skS inputs[i] := by
  simp only [BlindEvaluate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at e'
  obtain ⟨_, e', rfl, rfl⟩ := e'
  choose γ l l' using hC
  have d (i : Fin m) : Log (C'.map (OPRF.BlindEvaluate G skS))[i] (skS * γ i) := by
    simpa [OPRF.BlindEvaluate] using h.mul skS (l' i)
  rw [Finalize_eq, if_yes (VerifyProof_GenerateProof h ⟨h.generator, h.generator⟩ (by simpa) (fun i => ⟨l' i, l i⟩)
    (fun i => let ⟨_, x, y⟩ := hD i; ⟨d i, unique h x (d i) ▸ y⟩) e')]
  exact congrArg (Vector.mapM · _) (funext fun i => OPRF.correct h (e i) ⟨_, l i, l' i⟩ (by simpa using hD i))

/-- Figure 3, for a batch. -/
theorem POPRF.Batch.correct {info} (hk : Log pkS skS)
    (e : ∀ i : Fin m, Blind G ctx inputs[i] info pkS blinds[i] = some (blinds'[i], C[i], T))
    (hC : ∀ i : Fin m, Same Log C[i] C'[i]) (e' : BlindEvaluate G ctx skS C' info r = some (D, proof))
    (hD : ∀ i : Fin m, Same Log D[i] D'[i]) :
    Finalize G ctx inputs blinds' D' C proof info T =
      (Vector.finRange m).mapM fun i : Fin m => Evaluate G ctx skS inputs[i] info := by
  obtain ⟨-, μ, hμ, n, hT⟩ := tweaked h hk (e 0)
  simp only [BlindEvaluate_eq, hμ, n, Option.bind_eq_bind, Option.bind_some, ite_false, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e'
  obtain ⟨_, e', rfl, rfl⟩ := e'
  choose γ l l' using hC
  have d (i : Fin m) : Log (C'.map fun A : G.Element => (skS + μ)⁻¹ * A)[i] ((skS + μ)⁻¹ * γ i) := by
    simpa using h.mul _ (l' i)
  have d' (i : Fin m) : Log D'[i] ((skS + μ)⁻¹ * γ i) := let ⟨_, x, y⟩ := hD i; unique h x (d i) ▸ y
  rw [Finalize_eq, if_yes (VerifyProof_GenerateProof h ⟨h.generator, h.generator⟩ (by simpa using ⟨h.multGen _, hT⟩)
    (fun i => ⟨d i, d' i⟩) (fun i => by rw [mul_inv_cancel_left₀ n]; exact ⟨l' i, l i⟩) e')]
  exact congrArg (Vector.mapM · _) (funext fun i => unblind_correct h (tweaked h hk (e i)).1 hμ n (l i) (d' i))

end

/-- Figure 3. -/
theorem POPRF.correct {input info blind blind' A A' B B'} (hk : Log pkS skS)
    (e : Blind G ctx input info pkS blind = some (blind', A, T)) (hA : Same Log A A')
    (e' : BlindEvaluate G ctx skS A' info r = some (B, proof)) (hB : Same Log B B') :
    Finalize G ctx input blind' B' A proof info T = Evaluate G ctx skS input info := by
  have := Batch.correct h (inputs := #v[input]) (blinds := #v[blind]) (blinds' := #v[blind']) (C := #v[A]) (C' := #v[A'])
    (D := #v[B]) (D' := #v[B']) hk (by simpa) (by simpa) (by rw [Batch.BlindEvaluate_one, e']; rfl) (by simpa)
  rw [Batch.Finalize_one, mapM_one] at this
  exact Option.map_injective (fun _ _ e => by simpa using e) this

/-! ## Errors

With a context string of at most 242 bytes, the errors are those that the text lists, and the refusal to serialize the
identity. -/

section
variable (t : G.Total) (hc : ctx.length ≤ 242)
include t

omit [GF.OddPrime G.Order] h t in
private theorem length {n : ℕ} (hn : n < 2 ^ 16) : ∃ x, I2OSP n 2 = some x :=
  Option.ne_none_iff_exists'.1 (mt I2OSP_eq_none.1 hn.not_ge)

omit [GF.OddPrime G.Order] h in
private theorem framed_of_isSome {A} (s : (G.SerializeElement A).isSome) : ∃ x, framed G A = some x ∧ x.length < 2 ^ 17 := by
  obtain ⟨l, hl⟩ := length t.sizes.1
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 s
  exact ⟨_, by simp only [framed, hl, hx]; rfl, by have := t.sizes; simp; omega⟩

omit [GF.OddPrime G.Order] in
private theorem framed_some {A a} (hA : Log A a) (n : a ≠ 0) : ∃ x, framed G A = some x ∧ x.length < 2 ^ 17 :=
  framed_of_isSome t (h.serialize hA n)

section
variable {input : PrivateInput} {info : PublicInput} {blind : G.RandomScalar} {A B : G.Element} {b : G.Scalar}

theorem OPRF.Finalize_isSome (hB : Log B b) (n : b ≠ 0) : (Finalize G input blind B).isSome := by
  obtain ⟨x, hx, lx⟩ := framed_some h t (h.mul blind.val⁻¹ hB) (mul_ne_zero (inv_ne_zero blind.2) n)
  obtain ⟨l, hl⟩ := length (n := input.val.length) (by have := input.2; omega)
  simpa [Finalize_eq, output, hx, hl] using (t.hashes (x := l.toList ++ input.val ++ x ++ ascii "Finalize")
    (DST := []) (by have := input.2; simp [ascii]; omega) (by simp)).2.2

theorem VOPRF.Finalize_isSome (hB : Log B b) (n : b ≠ 0) : (Finalize G ctx input blind B A pkS proof).isSome ↔
    VerifyProof G ctx G.Generator pkS #v[A] #v[B] proof = some true := by
  rw [Finalize_eq]; split <;> simp [*, OPRF.Finalize_isSome h t hB n]

theorem POPRF.Finalize_isSome (hB : Log B b) (n : b ≠ 0) : (Finalize G ctx input blind B A proof info T).isSome ↔
    VerifyProof G ctx G.Generator T #v[B] #v[A] proof = some true := by
  have := input.2; have := info.2
  obtain ⟨x, hx, lx⟩ := framed_some h t (h.mul blind.val⁻¹ hB) (mul_ne_zero (inv_ne_zero blind.2) n)
  obtain ⟨l, hl⟩ := length (n := input.val.length) (by omega)
  obtain ⟨l', hl'⟩ := length (n := info.val.length) (by omega)
  rw [Finalize_eq]; split <;> simp only [*, Option.isSome_none, iff_true, Bool.false_eq_true]
  simpa [unblind_eq, output, hx, hl, hl'] using (t.hashes (DST := [])
    (x := l.toList ++ input.val ++ l'.toList ++ info.val ++ x ++ ascii "Finalize") (by simp [ascii]; omega) (by simp)).2.2

end

include hc

omit [GF.OddPrime G.Order] h in
private theorem scalar_some {x : Bytes} (hx : x.length < 2 ^ 32) : ∃ s, G.HashToScalar ctx x = some s :=
  Option.isSome_iff_exists.1 (t.hashes hx (by simp [ascii]; omega)).2.1

omit [GF.OddPrime G.Order] h in
theorem OPRF.Blind_eq_none {input blind} :
    Blind G ctx input blind = none ↔ ∃ P ∈ G.HashToGroup ctx input, P == G.Identity := by
  obtain ⟨P, e⟩ : ∃ P, G.HashToGroup ctx input = some P :=
    Option.isSome_iff_exists.1 (t.hashes (by have := input.2; omega) (by simp [ascii]; omega)).1
  simp [Blind_eq, inputElement, e, Option.filter_some, bne]

omit hc in
theorem OPRF.Evaluate_eq_none {input blind} (hk : skS ≠ 0) :
    Evaluate G ctx skS input = none ↔ Blind G ctx input blind = none := by
  rw [Evaluate_eq, Blind_eq]
  rcases e : inputElement G ctx input with _ | P
  · simp
  obtain ⟨p, n, hP⟩ := log_input h e
  obtain ⟨x, hx, lx⟩ := framed_some h t (h.mul skS hP) (mul_ne_zero hk n)
  obtain ⟨l, hl⟩ := length (n := input.val.length) (by have := input.2; omega)
  simpa [output, hx, hl, Option.isSome_iff_ne_none] using (t.hashes (x := l.toList ++ input.val ++ x ++ ascii "Finalize")
    (DST := []) (by have := input.2; simp [ascii]; omega) (by simp)).2.2

theorem POPRF.Evaluate_eq_none {input info blind} : Evaluate G ctx skS input info = none ↔
    OPRF.Blind G ctx input blind = none ∨ tweak G ctx info = some (-skS) := by
  have := input.2; have := info.2
  obtain ⟨l, hl⟩ := length (n := input.val.length) (by omega)
  obtain ⟨l', hl'⟩ := length (n := info.val.length) (by omega)
  obtain ⟨μ, hμ⟩ := scalar_some t hc (x := ascii "Info" ++ l'.toList ++ info.val) (by simp [ascii]; omega)
  have hμ : tweak G ctx info = some μ := by simp only [tweak, hl']; exact hμ
  rw [Evaluate_eq, OPRF.Blind_eq, hμ, Option.some.injEq, eq_neg_iff_add_eq_zero, add_comm μ]
  rcases e : inputElement G ctx input with _ | P
  · simp
  by_cases z : skS + μ = 0
  · simp [z]
  obtain ⟨p, n, hP⟩ := log_input h e
  obtain ⟨x, hx, lx⟩ := framed_some h t (h.mul (skS + μ)⁻¹ hP) (mul_ne_zero (inv_ne_zero z) n)
  simpa [output, hx, hl, hl', z, Option.isSome_iff_ne_none] using (t.hashes (DST := [])
    (x := l.toList ++ input.val ++ l'.toList ++ info.val ++ x ++ ascii "Finalize") (by simp [ascii]; omega) (by simp)).2.2

omit [GF.OddPrime G.Order] h in
/-- DeriveKeyPairError arises if all 256 candidates are zero. -/
theorem deriveKeyPair_eq_none {seed info} (hs : seed.length < 2 ^ 31) : deriveKeyPair G ctx seed info = none ↔
    ∀ counter < 256, (do
      G.HashToScalar ctx (seed ++ (← I2OSP info.val.length 2) ++ info.val ++ (← I2OSP counter 1))
        (ascii "DeriveKeyPair" ++ ctx)) = some 0 := by
  have := info.2
  obtain ⟨l, hl⟩ := length (n := info.val.length) (by omega)
  suffices ∀ n c, c + n = 256 → (deriveScalar G ctx (seed ++ l ++ info.val) c 0 = none ↔ ∀ i < 256, c ≤ i →
      (I2OSP i 1).bind (fun b => G.HashToScalar ctx (seed ++ l ++ info.val ++ b) (ascii "DeriveKeyPair" ++ ctx)) = some 0) by
    simpa [deriveKeyPair, hl, ← Option.eq_none_iff_forall_ne_some] using this 256 0 rfl
  intro n
  induction n with
  | zero => rintro _ rfl; rw [deriveScalar]; simp +contextual [← Nat.not_lt]
  | succ n ih =>
    intro c e
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (mt (I2OSP_eq_none (x := c) (xLen := 1)).1 (by omega))
    obtain ⟨s, hs⟩ : ∃ s, G.HashToScalar ctx (seed ++ l ++ info.val ++ b) (ascii "DeriveKeyPair" ++ ctx) = some s :=
      Option.isSome_iff_exists.1 (t.hashes (by simp; omega) (by simp [ascii]; omega)).2.1
    rw [deriveScalar, if_yes rfl, if_no (by omega)]
    simp only [hb, hs, Option.bind_eq_bind, Option.bind_some]
    by_cases z : s = 0
    · rw [z, ih _ (by omega)]
      refine ⟨fun H i lt le => ?_, fun H i lt le => H i lt (by omega)⟩
      obtain rfl | lt' := le.eq_or_lt
      exacts [by rw [hb, Option.bind_some, hs, z], H i lt lt']
    · rw [deriveScalar, if_no z]
      exact iff_of_false nofun fun H => z (by simpa only [hb, Option.bind_some, hs, Option.some.injEq] using H c (by omega) le_rfl)

omit h in
/-- InverseError arises if `info` maps to the negative of the private key. -/
theorem POPRF.BlindEvaluate_eq_none {A info} : BlindEvaluate G ctx skS A info r = none ↔ ∃ μ ∈ tweak G ctx info, μ = -skS ∨
    GenerateProof G ctx (skS + μ) G.Generator (G.ScalarMultGen (skS + μ)) #v[(skS + μ)⁻¹ * A] #v[A] r = none := by
  have := info.2
  obtain ⟨l, hl⟩ := length (n := info.val.length) (by omega)
  obtain ⟨μ, hμ⟩ := scalar_some t hc (x := ascii "Info" ++ l.toList ++ info.val) (by simp [ascii]; omega)
  have hμ : tweak G ctx info = some μ := by simp only [tweak, hl]; exact hμ
  rw [← Option.map_eq_none_iff, ← Batch.BlindEvaluate_one, Batch.BlindEvaluate_eq, hμ]
  by_cases z : skS + μ = 0 <;> simp [z, eq_neg_iff_add_eq_zero, add_comm μ]
  rcases GenerateProof (m := 1) .. with _ | ⟨_, _⟩ <;> simp

section
variable [NeZero m] {A B : G.Element} {C D : Vector G.Element m} (hm : m ≤ 2 ^ 16)
include hm

omit [GF.OddPrime G.Order] [NeZero m] h in
private theorem weights_some (hB : (G.SerializeElement B).isSome) (hC : ∀ i : Fin m, (G.SerializeElement C[i]).isSome)
    (hD : ∀ i : Fin m, (G.SerializeElement D[i]).isSome) : ∃ d, weights G ctx B C D = some d := by
  have := t.sizes
  obtain ⟨x, hx, lx⟩ := framed_of_isSome t hB
  obtain ⟨l, hl⟩ := length (n := (ascii "Seed-" ++ ctx).length) (by simp [ascii]; omega)
  obtain ⟨l', hl'⟩ := length t.sizes.2
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (t.hashes (x := x ++ l.toList ++ (ascii "Seed-" ++ ctx)) (DST := [])
    (by simp [ascii]; omega) (by simp)).2.2
  simp only [weights, hx, hl, hl', hs, Option.bind_eq_bind, Option.bind_some]
  induction List.finRange m with
  | nil => exact ⟨_, rfl⟩
  | cons i L ih =>
    obtain ⟨y, hy, ly⟩ := framed_of_isSome t (hC i)
    obtain ⟨z, hz, lz⟩ := framed_of_isSome t (hD i)
    obtain ⟨j, hj⟩ := length (n := i) (by omega)
    obtain ⟨u, hu⟩ := scalar_some t hc (x := l'.toList ++ s.toList ++ j.toList ++ y ++ z ++ ascii "Composite")
      (by simp [ascii]; omega)
    obtain ⟨d, hd⟩ := ih
    exact ⟨_, by rw [List.mapM_cons, hd, hj, hy, hz]; simp only [Option.bind_some, hu]; rfl⟩

omit [GF.OddPrime G.Order] h hm in
private theorem challenge_isSome {M Z t2 t3} : (challenge G ctx B M Z t2 t3).isSome ↔
    ∀ X ∈ [B, M, Z, t2, t3], (G.SerializeElement X).isSome := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · simp only [challenge, framed, Option.isSome_iff_exists, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_, _, ⟨_, -, _, h₀, -⟩, _, ⟨_, -, _, h₁, -⟩, _, ⟨_, -, _, h₂, -⟩, _, ⟨_, -, _, h₃, -⟩, _, ⟨_, -, _, h₄, -⟩, -⟩ := e
    simp [*]
  · simp only [List.forall_mem_cons] at e
    obtain ⟨x₀, h₀, _⟩ := framed_of_isSome t e.1
    obtain ⟨x₁, h₁, _⟩ := framed_of_isSome t e.2.1
    obtain ⟨x₂, h₂, _⟩ := framed_of_isSome t e.2.2.1
    obtain ⟨x₃, h₃, _⟩ := framed_of_isSome t e.2.2.2.1
    obtain ⟨x₄, h₄, _⟩ := framed_of_isSome t e.2.2.2.2.1
    obtain ⟨c, hc⟩ := scalar_some t hc (x := x₀ ++ x₁ ++ x₂ ++ x₃ ++ x₄ ++ ascii "Challenge") (by simp [ascii]; omega)
    simp only [challenge, h₀, h₁, h₂, h₃, h₄, hc, Option.bind_eq_bind, Option.bind_some, Option.isSome_some]

/-- The prover fails only if the composite element `M` is the identity. -/
theorem GenerateProof_isSome {k a b : G.Scalar} {γ δ : Fin m → G.Scalar} (hk : k ≠ 0) (hA : Log A a ∧ a ≠ 0)
    (hB : Log B b ∧ b ≠ 0) (hC : ∀ i, Log C[i] (γ i) ∧ γ i ≠ 0) (hD : ∀ i, Log D[i] (δ i) ∧ δ i ≠ 0) :
    ∃ M Z, ComputeCompositesFast G ctx k B C D = some (M, Z) ∧
      (M != G.Identity → (GenerateProof G ctx k A B C D r).isSome) := by
  obtain ⟨d, hd⟩ := weights_some t hc hm (h.serialize hB.1 hB.2) (fun i => h.serialize (hC i).1 (hC i).2)
    fun i => h.serialize (hD i).1 (hD i).2
  refine ⟨_, _, by rw [ComputeCompositesFast_eq, hd]; rfl, fun n => ?_⟩
  have M := log_composite h (hC · |>.1) d
  have z := mt (h.equal M h.identity).2 (by simpa [bne] using n)
  obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 ((challenge_isSome t hc (B := B) (M := composite G d C)
    (Z := k * composite G d C) (t2 := r.val * A) (t3 := r.val * composite G d C)).2 (by
      simp [h.serialize hB.1 hB.2, h.serialize M z, h.serialize (h.mul k M) (mul_ne_zero hk z),
        h.serialize (h.mul r hA.1) (mul_ne_zero r.2 hA.2), h.serialize (h.mul r M) (mul_ne_zero r.2 z)]))
  simp only [GenerateProof_eq, hd, e, Option.bind_eq_bind, Option.bind_some]; rfl

omit [GF.OddPrime G.Order] h in
/-- The verifier gives a result unless it cannot serialize `M`, `Z`, `t2` or `t3`. -/
theorem VerifyProof_isSome {c s} (hB : (G.SerializeElement B).isSome) (hC : ∀ i : Fin m, (G.SerializeElement C[i]).isSome)
    (hD : ∀ i : Fin m, (G.SerializeElement D[i]).isSome) :
    ∃ M Z, ComputeComposites G ctx B C D = some (M, Z) ∧ ((VerifyProof G ctx A B C D (c, s)).isSome ↔
      ∀ X ∈ [M, Z, s * A + c * B, s * M + c * Z], (G.SerializeElement X).isSome) := by
  obtain ⟨d, hd⟩ := weights_some t hc hm hB hC hD
  refine ⟨_, _, by rw [ComputeComposites_eq, hd]; rfl, ?_⟩
  refine .trans ?_ ((challenge_isSome t hc).trans (List.forall_mem_cons.trans (and_iff_right hB)))
  simp only [VerifyProof_eq, hd, Option.bind_eq_bind, Option.bind_some]
  cases challenge .. <;> rfl

end

end

end Standards.Rfc9497
