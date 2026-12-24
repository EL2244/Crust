import SubgroupMembership.OneRelator.Networks

/-!
# Gadgets for counters (Section 5.1)

A counter is a prime, and its content is the exponent of that prime in a value. In the statements below, the factor `w`
holds all the counters that the gadget leaves alone.
-/

namespace SubgroupMembership

open Sum

/-- A prime, used as a counter. -/
abbrev Counter : Type := Nat.Primes

namespace Counter

variable {p q : Counter} {v w c : ℕ}

@[simp] theorem dvd_mul : p.val ∣ v * w ↔ p.val ∣ v ∨ p.val ∣ w := p.prop.dvd_mul

@[simp] theorem dvd_iff : p.val ∣ q.val ↔ p = q := (Nat.prime_dvd_prime_iff_eq p.prop q.prop).trans (p.coe_nat_inj q)

@[simp] theorem ne_one : p.val ≠ 1 := p.prop.ne_one

@[simp] theorem dvd_pow : p.val ∣ w ^ c ↔ p.val ∣ w ∧ c ≠ 0 := by induction c <;> simp_all [pow_succ]

end Counter

namespace Gadget

variable {I O : Type} {p p' q : Counter} {k k' w : ℕ}

/-- The same values, written differently. -/
theorem Takes.congr {g : Gadget I O} {i o} {l l' : ℕ} (h : g.Takes i k o k') (input : k = l := by ring)
    (output : k' = l' := by ring) : g.Takes i l o l' := input ▸ output ▸ h

/-- One line of type `(1, 1)`. -/
def skip : Gadget Unit Unit where
  Line := Unit
  ins _ := 1
  outs _ := 1
  type _ := by decide
  Wire _ _ := False
  unique := False.elim
  entry _ := ((), 0)
  exit _ := ((), 0)
  entry_injective _ _ _ := rfl
  exit_injective _ _ _ := rfl
  entry_free _ _ := id
  exit_free _ _ := id

theorem skip_takes : skip.Takes () k () k := by
  simpa [Takes, Network.inValue, Network.outValue, skip] using Network.Passes.line (net := skip.toNetwork) ((), k)

/-! ## Testing and incrementing -/

/-- The names of two ports. -/
abbrev Two : Type := Unit ⊕ Unit

abbrev no : Two := inl ()

abbrev yes : Two := inr ()

/-- The line `false`, of type `(1, p)`, divides by `p`. If there is a remainder, the line `true`, of type `(p, 1)`, puts the
number together again. -/
def test (p : Counter) : Gadget Unit Two where
  Line := Bool
  ins l := bif l then p.val else 1
  outs l := bif l then 1 else p.val
  type | false => .inl ⟨rfl, p.prop.pos⟩ | true => .inr ⟨rfl, p.prop.pos⟩
  Wire x y := ∃ r : ℤ, (0 < r ∧ r < p.val) ∧ x = (false, r) ∧ y = (true, r)
  unique := by rintro _ _ _ _ ⟨r, -, rfl, rfl⟩ ⟨r', -, rfl, rfl⟩; simp
  entry _ := (false, 0)
  exit o := (o.isLeft, 0)
  entry_injective _ _ _ := rfl
  exit_injective := by rintro (_ | _) (_ | _) <;> simp
  entry_free := by simp
  exit_free := by rintro o y ⟨r, hr, e, -⟩; exact hr.1.ne (Prod.mk.inj e).2

private theorem test_divides (p : Counter) (k : ℤ) : (test p).Passes ((false, 0), k) ((false, k % p.val), k / p.val) := by
  simpa [Network.inValue, Network.outValue, test] using Network.Passes.line (net := (test p).toNetwork) (false, k)

theorem test_yes (p : Counter) (k : ℕ) : (test p).Takes () (p * k) yes k := by
  simpa [Takes, test, p.prop.ne_zero] using test_divides p (p.val * k)

theorem test_no (h : ¬p.val ∣ k) : (test p).Takes () k no k := by
  have pos := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero h)
  have lt := Nat.mod_lt k p.prop.pos
  refine (test_divides p k).wire ⟨_, ⟨by omega, by omega⟩, rfl, rfl⟩ ?_
  simpa [Network.inValue, Network.outValue, test] using Network.Passes.line (net := (test p).toNetwork) (true, k)

/-- Multiplies by `p` what enters at `yes`, and lets through what enters at `no` with the counter `p` empty. -/
def merge (p : Counter) : Gadget Two Unit := (test p).reverse

/-- Adds 1 to the counter `p`. -/
def inc (p : Counter) : Gadget Unit Unit := (merge p).select ⟨fun _ => yes, fun _ _ _ => rfl⟩ (.refl _)

theorem inc_takes (p : Counter) (k : ℕ) : (inc p).Takes () k () (p * k) := (test_yes p k).reverse

/-! ## Loops that count their rounds -/

/-- Repeats `body` for as long as the value leaves by its last exit, and counts the rounds in `q`. This is reversible
because the counter is empty on the way in and at no other time. -/
def count (q : Counter) (body : Gadget Unit (O ⊕ Unit)) : Gadget Unit O := (merge q ≫ body).loop

/-- Here `v i` is the value, apart from the counter `q`, when `i` rounds remain. -/
theorem count_takes {body : Gadget Unit (O ⊕ Unit)} {o : O} (v : ℕ → ℕ) (c : ℕ) (empty : ¬q.val ∣ v c)
    (round : ∀ i < c, ∀ u, body.Takes () (u * v (i + 1)) (inr ()) (u * v i))
    (stop : body.Takes () (q ^ c * v 0) (inl o) k) : (count q body).Takes () (v c) o k := by
  suffices ∀ i j, i + j = c → ∀ e k₀, (merge q).Takes e k₀ () (q ^ j * v i) → (merge q ≫ body).Leaves e k₀ o k from
    (this c 0 rfl no _ ((test_no empty).reverse.congr rfl (by simp))).takes
  intro i
  induction i with
  | zero => exact fun j eq e k₀ h => (h.andThen (by rwa [show j = c by omega])).leaves
  | succ i ih =>
    exact fun j eq e k₀ h => (h.andThen (round i (by omega) _)).again
      (ih (j + 1) (by omega) yes _ ((test_yes q _).reverse.congr rfl))

/-- Moves the content of the counter `p` to the empty counter `q`. -/
def move (p q : Counter) : Gadget Unit Unit := count q (test p)

theorem move_takes (ne : p ≠ q) (hp : ¬p.val ∣ w) (hq : ¬q.val ∣ w) (c : ℕ) :
    (move p q).Takes () (p ^ c * w) () (q ^ c * w) :=
  count_takes (fun i => p ^ i * w) c (by simp [ne.symm, hq]) (fun i _ u => (test_yes p (u * (p ^ i * w))).congr)
    ((test_no (k := q ^ c * w) (by simp [ne, hp])).congr (by simp) rfl)

/-- Adds the counter `p` to the counter `p'`, with the help of an empty counter `q`. -/
def copy (p p' q : Counter) : Gadget Unit Unit := count q (test p ≫ skip.beside (inc p')) ≫ move q p

theorem copy_takes (pq : p ≠ q) (pp' : p ≠ p') (qp' : q ≠ p') (hp : ¬p.val ∣ w) (hq : ¬q.val ∣ w) (c : ℕ) :
    (copy p p' q).Takes () (p ^ c * w) () (p ^ c * (p' ^ c * w)) := by
  refine .andThen ((count_takes (q := q) (fun i => p ^ i * (p' ^ (c - i) * w)) c (by simp [pq.symm, hq])
    (fun i lt u => ?_) ?_).congr (by simp) rfl) (move_takes pq.symm (by simp [qp', hq]) (by simp [pp', hp]) c)
  · rw [show c - i = c - (i + 1) + 1 by omega]
    exact ((test_yes p (u * (p ^ i * (p' ^ (c - (i + 1)) * w)))).andThen (inc_takes p' _).right).congr
  · exact ((test_no (k := q ^ c * (p' ^ c * w)) (by simp [pq, pp', hp])).andThen skip_takes.left).congr (by simp)

/-! ## Joining two wires -/

/-- Moves half of the counter `p` to the empty counter `q`, and leaves by the exit that the remainder selects. -/
def half (p q : Counter) : Gadget Unit Two :=
  count q ((test p ≫ skip.beside (test p)).select (.refl _) (Equiv.sumAssoc ..).toEmbedding)

/-- The number of a port: 0 for `no` and 1 for `yes`. -/
def bit (e : Two) : ℕ := e.isRight.toNat

theorem half_takes (ne : p ≠ q) (hp : ¬p.val ∣ w) (hq : ¬q.val ∣ w) (c : ℕ) (e : Two) :
    (half p q).Takes () (p ^ (2 * c + bit e) * w) e (q ^ c * w) := by
  have empty := test_no (p := p) (k := q ^ c * w) (by simp [ne, hp])
  refine count_takes (fun i => p ^ (2 * i + bit e) * w) c (by simp [ne.symm, hq]) (fun i _ u => ?_) ?_
  · exact ((test_yes p _).andThen ((test_yes p (u * (p ^ (2 * i + bit e) * w))).right (g := skip))).congr
  · obtain ⟨⟨⟩⟩ | ⟨⟨⟩⟩ := e
    · exact (empty.andThen (skip_takes.left (h := test p))).congr (by simp [bit])
    · exact ((test_yes p _).andThen (empty.right (g := skip))).congr (by simp [bit]; ring)

/-- Joins two wires, and records in the counter `q` which one was used. The counter `p` is empty before and after. -/
def join (p q : Counter) : Gadget Two Unit := (half p q).reverse ≫ move p q

theorem join_takes (ne : p ≠ q) (hp : ¬p.val ∣ w) (hq : ¬q.val ∣ w) (c : ℕ) (e : Two) :
    (join p q).Takes e (q ^ c * w) () (q ^ (2 * c + bit e) * w) :=
  (half_takes ne hp hq c e).reverse.andThen (move_takes ne hp hq _)

end Gadget

end SubgroupMembership
