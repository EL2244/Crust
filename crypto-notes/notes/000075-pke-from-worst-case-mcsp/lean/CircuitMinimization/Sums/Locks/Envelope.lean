import CircuitMinimization.Sums.Defs
import Foundations.Prob.Independent

/-! # Many copies in one envelope

Both recursions for conditional ciphertexts produce a weak object: a payload and a bit such that, if the claim is false, the payload
says nothing about the bit with probability one half. To amplify this, take a square array of copies. The sums of the bits in the rows
form a key, under which all payloads and the message are encrypted. Whoever knows all the bits opens the envelope. If the claim is false,
then almost surely every row has a hidden bit, so the key is uniform and independent of the contents. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace CircuitMinimization.Sums.Locks
open Pke Finset
open Pke.Kdm (Str)

variable (C : Cipher)

abbrev Copy : Type := Fin C.lam × Fin C.lam

/-- An envelope for payloads from P and a message from A. Each copy has a bit of the key, and coins that consist of one more bit and an
element of Ω. -/
structure Envelope (P A Ω : Type) [Bits P] [Bits A] [Zero P] [Zero A] [Finite Ω] [Nonempty Ω] (cost : ℕ) : Type 1 where
  Ct : Str
  Ξ : Coins
  keyBit : Ξ → Copy C → F2
  coins : Ξ → Copy C → F2 × Ω
  enc : Ξ → (Copy C → P) × A → Ct
  dec : (Copy C → F2) × Ct → (Copy C → P) × A
  affine : ∀ ξ, IsAffine (enc ξ)
  correct : ∀ ξ m, dec (keyBit ξ, enc ξ m) = m
  /-- The payloads may be replaced one at a time. -/
  replace : ∀ {n : ℕ} (g g' : Copy C → F2 → F2 × Ω → P) (a : A), (∀ t κ, C.Near n (law (g t κ)) (law (g' t κ))) →
    C.Near (C.lam * C.lam * n) (law fun ξ => enc ξ (fun t => g t (keyBit ξ t) (coins ξ t), a))
      (law fun ξ => enc ξ (fun t => g' t (keyBit ξ t) (coins ξ t), a))
  /-- If each payload ignores its bit of the key for one value of its first coin, then the envelope looks empty. -/
  hides : ∀ (g : Copy C → F2 → F2 × Ω → P) (a : A), (∀ t ω, ∃ r p, ∀ κ, g t κ (r, ω) = p) →
    C.Near cost (law fun ξ => enc ξ (fun t => g t (keyBit ξ t) (coins ξ t), a)) (law fun ξ => enc ξ 0)
  short : len Ct ≤ cost
  circuit : HasCirc dec cost

def rowSums (κ : Copy C → F2) : C.Key := fun l => ∑ l', κ (l, l')

/-- A message that ignores one bit in each row is hidden under the sums of the rows. -/
theorem hidden_under_rowSums {A : Str} (pick : Fin C.lam → Fin C.lam) (m : (Copy C → F2) → A)
    (ignores : ∀ κ κ', (∀ t : Copy C, t.2 ≠ pick t.1 → κ t = κ' t) → m κ = m κ') :
    C.Near (C.t * (len A + 1)) (law fun p : (Copy C → F2) × (C.on A).Ω => (C.on A).enc p.2 (rowSums C p.1, m p.1))
      (law fun p : (Copy C → F2) × (C.on A).Ω => (C.on A).enc p.2 (rowSums C p.1, 0)) := by
  -- Changing the ignored bits sets the key to any value k.
  let put (κ : Copy C → F2) (k : C.Key) : Copy C → F2 := fun t => κ t + if t.2 = pick t.1 then rowSums C κ t.1 + k t.1 else 0
  have key (κ k) : rowSums C (put κ k) = k := funext fun l => by
    have : rowSums C (put κ k) l = rowSums C κ l + (rowSums C κ l + k l) := by simp [put, rowSums, sum_add_distrib]
    rw [this, LinearBits.add_add_cancel_left]
  have part : IsPart (rowSums C) put := by
    refine ⟨key, fun κ => funext fun t => ?_, fun κ k k' => funext fun t => ?_⟩
    · simp [put, LinearBits.add_self]
    · show put κ k t + (if t.2 = pick t.1 then rowSums C (put κ k) t.1 + k' t.1 else 0) = put κ k' t
      rw [key]
      simp only [put]
      split_ifs
      · rw [add_assoc, add_assoc, LinearBits.add_add_cancel_left]
      · rw [add_zero]
  have same (κ k) : m (put κ k) = m κ := ignores _ _ fun t other => by simp [put, other]
  unfold Cipher.Near
  rw [part.law_prod_eq, part.law_prod_eq]
  refine Indist.bind _ fun κ => ?_
  simp only [key, same]
  rw [← law_equiv (Equiv.prodComm _ _), ← law_equiv (Equiv.prodComm _ _) fun p : C.Key × (C.on A).Ω => (C.on A).enc p.2 (p.1, 0)]
  exact (C.on A).secure (m κ) 0

/-- It is unlikely that all copies in some row miss the value r of their first coin. -/
theorem row_rarely_misses {Ω : Type} [Finite Ω] [Nonempty Ω] (r : Copy C → Ω → F2) :
    ((unif (Copy C → F2 × Ω)).pr fun c => ∃ l, ∀ l' ∈ univ, (c (l, l')).1 + r (l, l') (c (l, l')).2 = 1) ≤ C.ε := by
  classical
  have half (t) : ((unif (F2 × Ω)).pr fun c => c.1 + r t c.2 = 1) = 1 / 2 := by
    have : (law fun c : F2 × Ω => c.1 + r t c.2) = unif F2 := by
      rw [law_prod']
      simp only [law_add_right, Law.bind_const]
    simpa using pr_eq_of_unif this 1
  refine (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ C.lam) fun l => ?_).trans ?_
  · have row := pr_unif_forall_mem (Ω := fun _ : Fin C.lam => F2 × Ω) (E := fun l' c => c.1 + r (l, l') c.2 = 1) univ
    rw [← law_restrict (Ω := F2 × Ω) (e := fun l' : Fin C.lam => (l, l')) fun _ _ e => (Prod.mk.inj e).2, pr_law] at row
    exact row.le.trans (by simp [half])
  · simpa [div_eq_mul_inv] using C.rarely_guessed

/-- **The amplification lemma.** The cost of an envelope is linear in the length n of a payload. -/
theorem envelope (P A : Str) (Ω : Type) [Finite Ω] [Nonempty Ω] {M n : ℕ} (large : C.t ≤ M) (pos : 0 < n) (payload : len P ≤ n)
    (message : len A ≤ n) : Nonempty (Envelope C P A Ω (M ^ 4 * n)) := by
  have lam := C.lam_le.trans large
  have base := C.long_keys.trans lam
  let B : Str := .of ((Copy C → P) × A)
  have total : C.t * (len B + 1) + (C.lam * (C.lam * C.lam + 1) + 1) ≤ M ^ 4 * n := by
    simp only [B, len_prod, len_fun, Fintype.card_prod, Fintype.card_fin]
    monomial_bound base
  have sums : HasCirc (rowSums C) (C.lam * (C.lam * C.lam + 1)) := by
    have : IsAffine (rowSums C) := .pi fun l => .sum _ fun l' => .apply (l, l')
    simpa using this.hasCirc
  refine ⟨{
    Ct := (C.on B).Ct
    Ξ := .of ((Copy C → F2 × Ω) × (Copy C → F2) × (C.on B).Ω)
    keyBit := fun ξ => ξ.2.1
    coins := fun ξ => ξ.1
    enc := fun ξ m => (C.on B).enc ξ.2.2 (rowSums C ξ.2.1, m)
    dec := fun p => (C.on B).dec (rowSums C p.1, p.2)
    affine := fun ξ => (affine_of_shift ((C.on B).shift ξ.2.2)).comp ((IsAffine.const _).prodMk .id)
    correct := fun ξ m => (C.on B).correct _ _ _
    replace := fun {e} g g' a near => ?_
    hides := fun g a ignores => ?_
    short := (C.on B).short.trans (by omega)
    circuit := ((C.on B).circuit.comp ((sums.comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0)))).mono (by omega) }⟩
  · refine Indist.law_prod' (Ω := Copy C → F2 × Ω) (Ω' := Copy C → F2 × Ω) (Ξ := (Copy C → F2) × (C.on B).Ω) fun k => ?_
    have := Indist.map_shift (Cipher.Near.pi (Ω := fun _ => F2 × Ω) (Ω' := fun _ => F2 × Ω) fun t => near t (k.1 t))
      (((C.on B).shift k.2).comp (f := fun p : Copy C → P => (rowSums C k.1, p, a))
        ((IsShift.const _).prodMk (IsShift.id.prodMk (.const a))))
    rw [law_map, law_map, Fintype.card_prod, Fintype.card_fin] at this
    exact this
  · choose r p ignores using ignores
    refine Cipher.Near.mono (n := C.t * (len B + 1) + 1) ?_ (by omega)
    refine (Indist.law_prod_bad (Ξ := Copy C → F2 × Ω) (Ω := (Copy C → F2) × (C.on B).Ω) (Ω' := (Copy C → F2) × (C.on B).Ω)
      (mul_nonneg (Nat.cast_nonneg (C.t * (len B + 1))) C.ε_nonneg) (row_rarely_misses C r) fun c good => ?_).mono le_rfl
      (by rw [Nat.cast_succ, add_mul, one_mul])
    have hit (l) : ∃ l', (c (l, l')).1 = r (l, l') (c (l, l')).2 := by
      by_contra miss
      exact good ⟨l, fun l' _ => F2.add_eq_one_iff.2 fun e => miss ⟨l', e⟩⟩
    choose pick hit using hit
    refine hidden_under_rowSums C (A := B) pick (fun κ => (fun t => g t (κ t) (c t), a)) fun κ κ' agree => ?_
    refine Prod.ext (funext fun ⟨l, l'⟩ => ?_) rfl
    show g (l, l') (κ (l, l')) ((c (l, l')).1, (c (l, l')).2) = g (l, l') (κ' (l, l')) ((c (l, l')).1, (c (l, l')).2)
    by_cases picked : l' = pick l
    · rw [picked, hit l, ignores, ignores]
    · rw [agree (l, l') picked]

end CircuitMinimization.Sums.Locks
