import ShallowCiphers.Background.Basic
import ShallowCiphers.Oracle.Circuits
import Shared.Cryptography.Ideal.Feistel

/-! # A shallow cipher made of oracle calls

Construction 12.3: three Feistel rounds, where each bit of a round function is one answer of the oracle. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter Function

variable {n : ℕ}

/-- The two halves of a block of even length. -/
def halves (even : 2 ∣ n) : Str n ≃ Str (n / 2) × Str (n / 2) where
  toFun x := (fun j => x ⟨j, by omega⟩, fun j => x ⟨j + n / 2, by omega⟩)
  invFun p j := if h : j < n / 2 then p.1 ⟨j, h⟩ else p.2 ⟨j - n / 2, by omega⟩
  left_inv x := funext fun j => by
    dsimp only
    split_ifs
    exacts [rfl, congrArg x (Fin.ext (by simp only; omega))]
  right_inv p := Prod.ext (funext fun j => dite_eq_left j.2)
    (funext fun j => (dite_eq_right (by simp only; omega)).trans (congrArg p.2 (Fin.ext (by simp))))

/-- The query for bit j of the round function number r at v, under the key k. -/
def roundQuery (k : Str n) (r : Fin 3) (v : Str (n / 2)) (j : Fin (n / 2)) : Str (n + 3 + n / 2 + n / 2) :=
  Fin.append (Fin.append (Fin.append k fun i => if i = r then 1 else 0) v) fun i => if i = j then 1 else 0

theorem roundQuery_injective :
    Injective fun p : Str n × Fin 3 × Str (n / 2) × Fin (n / 2) => roundQuery p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have parts {a b : ℕ} {x x' : Str a} {y y' : Str b} (same : Fin.append x y = Fin.append x' y') : x = x' ∧ y = y' :=
    ⟨by simpa using congrArg left same, by simpa using congrArg right same⟩
  rintro ⟨k, r, v, j⟩ ⟨k', r', v', j'⟩ same
  obtain ⟨same, position⟩ := parts same
  obtain ⟨same, input⟩ := parts same
  obtain ⟨key, round⟩ := parts same
  exact Prod.ext key (Prod.ext (by_contra fun ne => by simpa [ne] using congrFun round r)
    (Prod.ext input (by_contra fun ne => by simpa [ne] using congrFun position j)))

/-- The three round functions of the key k. This is its row of the oracle. -/
def roundFunctions (R : Oracle) (k : Str n) : Fin 3 → Str (n / 2) → Str (n / 2) := fun r v j => R.ask _ (roundQuery k r v j)

/-- Three Feistel rounds on a block of even length. -/
def feistelBlock (even : 2 ∣ n) (F : Fin 3 → Str (n / 2) → Str (n / 2)) (x : Str n) : Str n :=
  (halves even).symm (feistel F (halves even x))

/-- **Luby and Rackoff.** Below the birthday bound, three random rounds look like a random function. -/
theorem feistelBlock_looks_random (even : 2 ∣ n) {q : ℕ} (few : 20 * q ^ 2 ≤ 2 ^ (n / 2)) :
    QueryIndist q (1 / 10) (law (feistelBlock even)) (unif (Str n → Str n)) := by
  let rename := (halves even).symm.arrowCongr (halves even).symm
  have renamed := (queryIndist_feistel_three_function (G := Str (n / 2)) (q * 1)).map (C := rename) fun x =>
    (HasQueries.query (halves even x)).map (halves even).symm
  rw [unif_map, law_bijective rename.bijective, mul_one] at renamed
  have pairs : 20 * (q.choose 2 : ℝ) ≤ Fintype.card (Str (n / 2)) := by
    exact_mod_cast (Nat.mul_le_mul_left 20 (q.choose_le_pow 2)).trans (by simpa using few)
  exact renamed.mono le_rfl (by rw [← add_div, div_le_iff₀ (by positivity)]; linarith)

/-- The cipher made from the oracle R. Its key is as long as its block. -/
def feistelCipher (R : Oracle) : CipherFamily where
  lengths := {n | 2 ∣ n}
  enough_lengths := .of_forall fun y => ⟨2 * y, Nat.dvd_mul_right .., by omega, le_rfl⟩
  keyLength n := n
  encrypt n k := if even : 2 ∣ n then feistelBlock even (roundFunctions R k) else id

theorem feistelCipher_encrypt (R : Oracle) (even : 2 ∣ n) (k : Str n) :
    (feistelCipher R).encrypt n k = feistelBlock even (roundFunctions R k) := dite_eq_left even

theorem feistelCipher_bijective (R : Oracle) (n : ℕ) (k : Str n) : Bijective ((feistelCipher R).encrypt n k) := by
  by_cases even : 2 ∣ n
  · rw [feistelCipher_encrypt R even]
    exact ((halves even).symm.permCongr (feistel (roundFunctions R k))).bijective
  · rw [show (feistelCipher R).encrypt n k = id from dite_eq_right even]
    exact bijective_id

/-- The queries have at most 4n bits. -/
theorem roundFunctions_congr {R R' : Oracle} (agree : ∀ l ≤ 4 * n, ∀ z, R.ask l z = R'.ask l z) (k : Str n) :
    roundFunctions R k = roundFunctions R' k :=
  funext₃ fun _ _ j => agree _ (by have := j.2; omega) _

/-! ## Depth -/

variable {O R : Oracle}

/-- One round adds the depth of a query and of an XOR. -/
theorem hasDepth_round (access : ∀ l z, O.ask (l + 1) (Fin.cons 0 z) = R.ask l z) (r : Fin 3) {d : ℕ}
    {a b : Str n × Str n → Str (n / 2)} (ha : ∀ j, O.HasDepth (a · j) d) (hb : ∀ j, O.HasDepth (b · j) d)
    (j : Fin (n / 2)) : O.HasDepth (fun p => (a p + roundFunctions R p.1 r (b p)) j) (d + (n.log2 + 4)) := by
  have const (c : F2) : O.HasDepth (fun _ : Str n × Str n => c) d := .leaf (const_mem_inputs c)
  have append {l l' : ℕ} {x : Str n × Str n → Str l} {y : Str n × Str n → Str l'} (hx : ∀ i, O.HasDepth (x · i) d)
      (hy : ∀ i, O.HasDepth (y · i) d) (i : Fin (l + l')) : O.HasDepth (fun p => Fin.append (x p) (y p) i) d :=
    Fin.addCases (fun i => by simpa using hx i) (fun i => by simpa using hy i) i
  have key (i : Fin n) : O.HasDepth (fun p : Str n × Str n => p.1 i) d :=
    .leaf (IsProj.id.fst (β := Str n) (γ := Str n) ⟨i, ()⟩)
  have query : ∀ i, O.HasDepth (fun p : Str n × Str n => roundQuery p.1 r (b p) j i) d :=
    append (append (append key fun _ => const _) hb) fun _ => const _
  have answer := Oracle.HasDepth.query (O := O) (d := d)
    (q := fun i (p : Str n × Str n) => (Fin.cons 0 (roundQuery p.1 r (b p) j) : Str (_ + 1)) i)
    (Fin.cases (by simpa using const 0) fun i => by simpa using query i)
  have short : (n + 3 + n / 2 + n / 2 + 1).log2 < n.log2 + 3 :=
    (Nat.log2_lt (by omega)).2 (by have := j.2; have := Nat.lt_log2_self (n := n); rw [pow_add] at *; omega)
  exact Oracle.HasDepth.gate (d := d + (n.log2 + 3)) (· + ·) ((ha j).mono (by omega))
    ((answer.congr fun p => (access _ _).symm).mono (by omega))

/-- The cipher is shallow relative to every oracle that answers 0z as R answers z. -/
theorem feistelCipher_shallow (access : ∀ l z, O.ask (l + 1) (Fin.cons 0 z) = R.ask l z) :
    O.Shallow (feistelCipher R) := by
  refine ⟨15, (eventually_ge_atTop 2).mono fun n large (even : 2 ∣ n) j => ?_⟩
  have plaintext {d : ℕ} (i : Fin n) : O.HasDepth (fun p : Str n × Str n => p.2 i) d :=
    .leaf ((IsProj.id.snd (β := Str n) (γ := Str n)) ⟨i, ()⟩)
  have first := hasDepth_round access 0 (d := 0) (a := fun p => (halves even p.2).1) (b := fun p => (halves even p.2).2)
    (fun _ => plaintext _) fun _ => plaintext _
  have second := hasDepth_round access 1 (a := fun p => (halves even p.2).2) (fun _ => plaintext _) first
  have third := hasDepth_round access 2 (fun j => (first j).mono (Nat.le_add_right ..)) second
  have log : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).2 large
  refine Oracle.HasDepth.congr (α := Str n × Str n) ?_ fun p => congrFun (congrFun (feistelCipher_encrypt R even p.1) p.2) j
  by_cases left : j < n / 2
  · exact ((second ⟨j, left⟩).mono (by omega)).congr fun _ => dite_eq_left left
  · exact ((third ⟨j - n / 2, by omega⟩).mono (by omega)).congr fun _ => dite_eq_right left

end ShallowCiphers
