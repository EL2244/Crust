import RandomizedEncodings.Protocols.Sharing
import RandomizedEncodings.Protocols.OverField

/-! # Computing an encoding of degree 3 in three rounds

This is the protocol of Ben-Or, Goldwasser and Wigderson, applied to an encoding as Ishai and Kushilevitz proposed.

1. The parties share their inputs, and their contributions to the coins of the encoding.
2. They share the products of their shares, which gives them shares of all products of two variables.
3. With one more multiplication, each party holds a term of each bit of the encoding. They announce these terms, under
   pads that cancel, add them up, and decode.

The simulator runs the protocol with the other parties' inputs blanked out, and changes the terms of one of those
parties so that the sum is a simulated encoding. -/

noncomputable section

namespace RandomizedEncodings.Protocols

open Complexity Finset

variable {K : Type} [Field K] [Algebra F2 K] {ℓ k parties : ℕ} {E : RandomizedEncoding ℓ k}

/-- The variables of the encoder, and the constant 1. -/
abbrev Var (E : RandomizedEncoding ℓ k) : Type := Option (Fin ℓ ⊕ Fin E.coins)

/-- The public data: a sharing, a map `χ` from the field to bits, a party that supplies the constant 1, and the
coefficients of the encoder. -/
structure Cubic (K : Type) [Field K] [Algebra F2 K] (E : RandomizedEncoding ℓ k) (parties : ℕ) where
  sharing : Sharing K parties
  χ : K →+ F2
  χ_bit : ∀ c, χ (algebraMap F2 K c) = c
  first : Fin parties
  coef : Fin E.length → (Fin 3 → Var E) → K
  encoder_eq : ∀ j x, cubePoint (E.encoder x) j = ∑ m, coef j m * ∏ l, (m l).elim 1 (cubePoint x)

/-- A message has room for shares of variables, shares of products, and pads or terms. -/
abbrev Slot (E : RandomizedEncoding ℓ k) : Type := Var E ⊕ Var E × Var E ⊕ Fin E.length

namespace Cubic

variable (S : Cubic K E parties)

/-! ## What one party computes -/

/-- Its contribution to each variable. -/
def part (p : Fin parties) (x : Str ℓ) (r : Fin E.coins → K) : Var E → K
  | none => if p = S.first then 1 else 0
  | some (.inl i) => algebraMap F2 K (F2.ofBool (x i))
  | some (.inr c) => algebraMap F2 K (S.χ (r c))

/-- Its contribution to each product, from its shares `a` of the variables. -/
def product (p : Fin parties) (a : Var E → K) (v : Var E × Var E) : K := S.sharing.weight p * (a v.1 * a v.2)

/-- Its term of each bit of the encoding, from its shares `a` of the variables and `b` of the products. -/
def term (p : Fin parties) (a : Var E → K) (b : Var E × Var E → K) (j : Fin E.length) : K :=
  ∑ m, S.coef j m * (S.sharing.weight p * (b (m 0, m 1) * a (m 2)))

/-- Its coins: for the encoding, for the two rounds of sharing, and the pads. -/
abbrev Tape : Type := Fin E.coins ⊕ Var E × Fin S.sharing.coins ⊕ (Var E × Var E) × Fin S.sharing.coins ⊕
  Fin parties × Fin E.length

/-- The encoding, from the announced terms. -/
def total (got : Fin 3 → Fin parties → Slot E → K) : Str E.length :=
  fun j => F2.toBool (S.χ (∑ p, got 2 p (.inr (.inr j))))

def protocol : FieldProtocol K S.Tape (Slot E) ℓ k parties 3 where
  send round p x r got q :=
    let a v := ∑ p', got 0 p' (.inl v)
    let b v := ∑ p', got 1 p' (.inr (.inl v))
    let pad q j := r (.inr (.inr (.inr (q, j))))
    fun slot => match round, slot with
    | 0, .inl v => S.sharing.share (S.part p x (fun c => r (.inl c)) v) (fun i => r (.inr (.inl (v, i)))) q
    | 0, .inr (.inr j) => pad q j
    | 1, .inr (.inl v) => S.sharing.share (S.product p a v) (fun i => r (.inr (.inr (.inl (v, i))))) q
    | 2, .inr (.inr j) => S.term p a b j + (∑ q, pad q j - ∑ q, got 0 q (.inr (.inr j)))
    | _, _ => 0
  output got := E.decoder (S.total got)

/-! ## A whole execution -/

/-- The coins of all the parties, sorted by their use. -/
abbrev Coins : Type := (Fin parties → Fin E.coins → K) × (Fin parties → Var E → Fin S.sharing.coins → K) ×
  (Fin parties → Var E × Var E → Fin S.sharing.coins → K) × (Fin parties → Fin parties → Fin E.length → K)

def sorted : (Fin parties → S.Tape → K) ≃ S.Coins where
  toFun r := (fun p c => r p (.inl c), fun p v i => r p (.inr (.inl (v, i))),
    fun p v i => r p (.inr (.inr (.inl (v, i)))), fun p q j => r p (.inr (.inr (.inr (q, j)))))
  invFun r p := Sum.elim (r.1 p) <| Sum.elim (fun i => r.2.1 p i.1 i.2) <|
    Sum.elim (fun i => r.2.2.1 p i.1 i.2) fun i => r.2.2.2 p i.1 i.2
  left_inv r := by funext p i; rcases i with _ | _ | _ | _ <;> rfl
  right_inv _ := rfl

/-- The coins of the encoding are the sums of the parties' contributions. -/
def jointCoins (r : Fin parties → Fin E.coins → K) : Str E.coins := fun c => F2.toBool (∑ p, S.χ (r p c))

variable (owner : Fin ℓ → Fin parties) (z : Str ℓ)

def parts (r₀ : Fin parties → Fin E.coins → K) (p : Fin parties) : Var E → K :=
  S.part p (inputsOf owner {p} z) (r₀ p)

def products (r₀ : Fin parties → Fin E.coins → K) (r₁ : Fin parties → Var E → Fin S.sharing.coins → K)
    (p : Fin parties) : Var E × Var E → K := S.product p (S.sharing.held (S.parts owner z r₀) r₁ p)

def terms (r : S.Coins) (p : Fin parties) : Fin E.length → K :=
  S.term p (S.sharing.held (S.parts owner z r.1) r.2.1 p) (S.sharing.held (S.products owner z r.1 r.2.1) r.2.2.1 p)

/-- The messages to the party `q`, if the terms announced in the last round are `y`. -/
def messages (r : S.Coins) (y : Fin parties → Fin E.length → K) (q : Fin parties) : Fin 3 → Fin parties → Slot E → K
  | 0, p, .inl v => S.sharing.share (S.parts owner z r.1 p v) (r.2.1 p v) q
  | 0, p, .inr (.inr j) => r.2.2.2 p q j
  | 1, p, .inr (.inl v) => S.sharing.share (S.products owner z r.1 r.2.1 p v) (r.2.2.1 p v) q
  | 2, p, .inr (.inr j) => padded y r.2.2.2 p j
  | _, _, _ => 0

theorem got_eq (r : Fin parties → S.Tape → K) (q : Fin parties) :
    S.protocol.got owner z r 3 q = S.messages owner z (S.sorted r) (S.terms owner z (S.sorted r)) q := by
  let m := S.messages owner z (S.sorted r) (S.terms owner z (S.sorted r))
  have first (t q p) (h : 0 < t) : S.protocol.got owner z r t q 0 p = m q 0 p := by
    rw [FieldProtocol.got, ite_eq_left (by exact h)]
    funext slot
    rcases slot with _ | _ | _ <;> rfl
  have second (t q p) (h : 1 < t) : S.protocol.got owner z r t q 1 p = m q 1 p := by
    rw [FieldProtocol.got, ite_eq_left (by exact h)]
    have earlier p' := first (1 : Fin 3) p p' (by decide)
    generalize S.protocol.got owner z r (1 : Fin 3) p = got at earlier ⊢
    funext slot
    rcases slot with _ | _ | _ <;> simp only [protocol, earlier] <;> rfl
  funext round p
  match round with
  | 0 => exact first 3 q p (by omega)
  | 1 => exact second 3 q p (by omega)
  | 2 =>
    rw [FieldProtocol.got, ite_eq_left (by decide)]
    have earlier p' := first (2 : Fin 3) p p' (by decide)
    have earlier' p' := second (2 : Fin 3) p p' (by decide)
    generalize S.protocol.got owner z r (2 : Fin 3) p = got at earlier earlier' ⊢
    funext slot
    rcases slot with _ | _ | _ <;> simp only [protocol, earlier, earlier'] <;> rfl

/-! ## Correctness -/

theorem algebraMap_ofBool (b : Bool) : algebraMap F2 K (F2.ofBool b) = if b then 1 else 0 := by
  cases b <;> simp [F2.ofBool]

theorem sum_parts (r₀ : Fin parties → Fin E.coins → K) (v : Var E) :
    ∑ p, S.parts owner z r₀ p v = v.elim 1 (cubePoint (Sum.elim z (S.jointCoins r₀))) := by
  rcases v with _ | i | c
  · simp [parts, part]
  · rw [sum_eq_single_of_mem (owner i) (mem_univ _) fun p _ hp => by simp [parts, part, inputsOf, hp.symm, F2.ofBool]]
    simp only [parts, part, inputsOf, mem_singleton, ite_true, algebraMap_ofBool]
    rfl
  · refine Eq.trans ?_ (algebraMap_ofBool (S.jointCoins r₀ c))
    simp only [parts, part, jointCoins, F2.ofBool_toBool, map_sum]

/-- The terms add up to the encoding. -/
theorem sum_terms (r : S.Coins) (j : Fin E.length) :
    ∑ p, S.terms owner z r p j = cubePoint (E.encode z (S.jointCoins r.1)) j := by
  simp only [terms, term]
  rw [sum_comm, RandomizedEncoding.encode, S.encoder_eq]
  refine sum_congr rfl fun m _ => ?_
  rw [← mul_sum, Sharing.sum_weight_mul]
  simp only [products, product, Sharing.sum_weight_mul, sum_parts, Fin.prod_univ_three]

theorem total_eq (r : Fin parties → S.Tape → K) (q : Fin parties) :
    S.total (S.protocol.got owner z r 3 q) = E.encode z (S.jointCoins (S.sorted r).1) := by
  funext j
  rw [got_eq]
  show F2.toBool (S.χ (∑ p, padded (S.terms owner z (S.sorted r)) (S.sorted r).2.2.2 p j)) = _
  rw [sum_padded, sum_terms, cubePoint, ← algebraMap_ofBool, S.χ_bit, F2.toBool_ofBool]

end Cubic

end RandomizedEncodings.Protocols
