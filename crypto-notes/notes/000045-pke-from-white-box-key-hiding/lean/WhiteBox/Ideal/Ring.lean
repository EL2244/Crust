import Shared.Cryptography.Ideal.Permutations
import Shared.Probability.Triangular
import WhiteBox.Cipher.Basic
import WhiteBox.Definitions.IdealModel

/-!
# The ring of permutations (Section 7.1)

We give the adversary the first and the last round permutation and the whitening key. What is left of its oracles is a
ring of `L` permutations `π ℓ`, with the lookup in table `ℓ` between `π ℓ` and `π (ℓ + 1)`. The program takes the place of
`π 0`, and it closes the ring: going all the way around is the identity.
-/

noncomputable section
namespace WhiteBox.Ideal
open Complexity Cryptography Function Finset

variable {p : Params}

/-- The members of the ring are numbered modulo `L`. -/
scoped instance : NeZero p.L := ⟨p.positive.1.ne'⟩

theorem mk_add_one {j : ℕ} (h : j + 1 < p.L) : (⟨j, by omega⟩ + 1 : Fin p.L) = ⟨j + 1, h⟩ :=
  Fin.ext (Fin.val_add_one_of_lt' h)

/-! ## The two worlds -/

/-- The permutations `π 0, …, π (L - 1)`. -/
abbrev Members (p : Params) : Type := Fin p.L → Equiv.Perm (Block p)

/-- A member, a direction (`true` is forward) and an argument. -/
abbrev RingQuery (p : Params) : Type := Fin p.L × Bool × Block p

def ringOracle (π : Members p) (q : RingQuery p) : Block p := bothWays (π q.1) q.2

/-- The ring in which member `ℓ`, followed by its lookup, is `(φ (ℓ + 1))⁻¹ ∘ φ ℓ`. It is closed because the product
telescopes. -/
def closedRing (T : Tables p) (φ : Members p) : Members p :=
  fun ℓ => (φ ℓ).trans ((Equiv.ofBijective _ (lookup_bijective T ℓ)).trans (φ (ℓ + 1))).symm

theorem closedRing_eq_iff {T : Tables p} {φ : Members p} {ℓ : Fin p.L} {y x : Block p} :
    closedRing T φ ℓ y = x ↔ φ ℓ y = φ (ℓ + 1) (lookup T ℓ x) := by
  rw [closedRing, Equiv.trans_apply, Equiv.symm_apply_eq]
  rfl

/-- In the real world the ring is closed, and otherwise uniform. -/
def realWorld (T : Tables p) : Law (RingQuery p → Block p) := law fun φ => ringOracle (closedRing T φ)

/-- In the ideal world its members are independent of each other and of the tables. -/
abbrev idealWorld (p : Params) : Law (RingQuery p → Block p) := idealCipher (Fin p.L) (Block p)

/-! ## The tables, given the leakage -/

/-- The tables, given that `T[c] = s`. -/
def tablesGiven (c : Addresses p) (s : Entries p) : Law (Tables p) := law fun (T : Tables p) ℓ => update (T ℓ) (c ℓ) (s ℓ)

theorem bind_tablesGiven (c : Addresses p) : (unif (Entries p)).bind (tablesGiven c) = unif (Tables p) :=
  (law_prod' fun (x : Tables p × Entries p) ℓ => update (x.1 ℓ) (c ℓ) (x.2 ℓ)).symm.trans
    (law_pi_pair_unif (X := fun ℓ (x : (Str p.a → Str p.b) × Str p.b) => update x.1 (c ℓ) x.2) fun ℓ => law_update (c ℓ))

/-- The entries that have not leaked can only be guessed. -/
theorem pr_guess_entries (c : Addresses p) (s : Entries p) (guess : Tables p) {ι : Type} (S : Finset ι)
    (cell : ι → Fin p.L × Str p.a) (distinct : Set.InjOn cell S) (hidden : ∀ i ∈ S, (cell i).2 ≠ c (cell i).1) :
    ((tablesGiven c s).pr fun T => ∀ i ∈ S, uncurry T (cell i) = uncurry guess (cell i)) = 1 / 2 ^ (p.b * #S) := by
  rw [tablesGiven, pr_law, ← pr_unif_equiv (Equiv.curry ..)]
  refine (Law.pr_congr _ fun T => forall₂_congr fun i hi => ?_).trans
    ((pr_randomOracle_forall_eq S distinct fun i => uncurry guess (cell i)).trans (by simp [pow_mul]))
  exact Eq.congr_left (update_of_ne (hidden i hi) ..)

theorem pr_guess_tables_le (c : Addresses p) (s : Entries p) (guess : Tables p) :
    (tablesGiven c s).pr (guess = ·) ≤ 1 / 2 ^ ((2 ^ p.a - 1) * p.b * p.L) := by
  refine (Law.pr_mono _ ?_).trans ((pr_guess_entries c s guess (univ.sigma fun ℓ => univ.erase (c ℓ)) (fun x => (x.1, x.2))
    (Equiv.sigmaEquivProd ..).injective.injOn fun x hx => (mem_erase.1 (mem_sigma.1 hx).2).1).trans ?_).le
  · rintro T rfl _ _
    rfl
  · congr 2
    simp [card_erase_of_mem]
    ring

/-! ## From the idealized model to the ring -/

variable (α β : Equiv.Perm (Block p))

/-- The round permutations `α, π 1, …, π (L - 1), β`. -/
def rounds (π : Members p) : Permutations p :=
  fun ℓ => if h : ℓ.val < p.L then if ℓ.val = 0 then α else π ⟨ℓ, h⟩ else β

/-- The cipher runs through all members but `π 0`, so it amounts to the inverse of that member. -/
theorem encrypt_rounds (T : Tables p) (K : Str p.n') (φ : Members p) (v : Block p) :
    encrypt (rounds α β (closedRing T φ) ·) (T, K) v = whiten K (β ((closedRing T φ 0).symm (α v))) := by
  let P : Rounds p := (rounds α β (closedRing T φ) ·)
  have around (j : ℕ) (h : j < p.L) :
      φ (⟨j, h⟩ + 1) (roundInput P T v (Fin.succ ⟨j, h⟩)) = φ (0 + 1) (lookup T 0 (α v)) := by
    induction j with
    | zero => exact congrArg (fun x => φ (0 + 1) (lookup T 0 x)) (show P 0 v = α v by simp [P, rounds, h])
    | succ j ih =>
      rw [← ih (by omega), mk_add_one h]
      refine (closedRing_eq_iff.1 ?_).symm
      rw [state_eq]
      simp [P, rounds, h]
  obtain ⟨j, last⟩ : ∃ j, j + 1 = p.L := ⟨p.L - 1, Nat.sub_add_cancel p.positive.1⟩
  have closed := around j (by omega)
  rw [show (⟨j, by omega⟩ + 1 : Fin p.L) = 0 from Fin.ext (by simp [Fin.val_add, last]),
    show Fin.succ ⟨j, by omega⟩ = Fin.last p.L from Fin.ext last] at closed
  rw [(Equiv.symm_apply_eq _).2 (closedRing_eq_iff.2 closed).symm, encrypt, state_eq]
  simp [P, rounds]

/-- The members other than `π 0` are uniform and independent. -/
theorem law_rounds (T : Tables p) :
    (law fun x : (Equiv.Perm (Block p) × Equiv.Perm (Block p)) × Members p => rounds x.1.1 x.1.2 (closedRing T x.2)) =
      unif (Permutations p) := by
  refine law_fst_of_bijective (e := fun x : (Equiv.Perm (Block p) × Equiv.Perm (Block p)) × Members p =>
    (rounds x.1.1 x.1.2 (closedRing T x.2), x.2 (0 + 1))) ((Nat.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩)
  · rintro ⟨⟨α, β⟩, φ⟩ ⟨⟨α', β'⟩, φ'⟩ equal
    obtain ⟨same, start⟩ := Prod.mk.inj equal
    obtain rfl : α = α' := by simpa [rounds, p.positive.1] using congrFun same 0
    obtain rfl : β = β' := by simpa [rounds] using congrFun same (Fin.last _)
    have around (j : ℕ) (h : j < p.L) : φ (⟨j, h⟩ + 1) = φ' (⟨j, h⟩ + 1) := by
      induction j with
      | zero => exact start
      | succ j ih =>
        have member : closedRing T φ ⟨j + 1, h⟩ = closedRing T φ' ⟨j + 1, h⟩ := by
          simpa [rounds, h] using congrFun same ⟨j + 1, by omega⟩
        have onto := (lookup_bijective T ⟨j + 1, h⟩).2.comp (closedRing T φ ⟨j + 1, h⟩).surjective
        refine Equiv.ext (onto.forall.2 fun y => ?_)
        rw [comp_apply, ← closedRing_eq_iff.1 rfl, member, ← closedRing_eq_iff.1 rfl, ← mk_add_one h, ih]
    exact congrArg _ (funext fun ℓ => by simpa using around (ℓ - 1).val (ℓ - 1).2)
  · simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
    ring

/-- Whoever knows `α`, `β` and the whitening key answers each query of the idealized model with one query to the ring. -/
theorem hasQueries_idealOracle (K : Str p.n') (q : IdealQuery p) :
    ∃ answer : (RingQuery p → Block p) → Block p, HasQueries answer 1 ∧
      ∀ T φ, answer (ringOracle (closedRing T φ)) = idealOracle (rounds α β (closedRing T φ)) (T, K) q := by
  have permutation (ℓ : Fin (p.L + 1)) (x : Bool × Block p) : ∃ answer : (RingQuery p → Block p) → Block p,
      HasQueries answer 1 ∧ ∀ T φ, answer (ringOracle (closedRing T φ)) = bothWays (rounds α β (closedRing T φ) ℓ) x := by
    unfold rounds
    split_ifs with h
    · exact ⟨_, HasQueries.const (bothWays α x), fun _ _ => rfl⟩
    · exact ⟨_, HasQueries.query (Fin.mk ℓ.val h, x), fun _ _ => rfl⟩
    · exact ⟨_, HasQueries.const (bothWays β x), fun _ _ => rfl⟩
  cases q with
  | round ℓ y => exact permutation ℓ (true, y)
  | inverse ℓ x => exact permutation ℓ (false, x)
  | encrypt v =>
    exact ⟨_, (HasQueries.query (0, false, α v)).map fun y => whiten K (β y), fun T φ => (encrypt_rounds α β T K φ v).symm⟩
  | decrypt w =>
    refine ⟨_, (HasQueries.query (0, true, β.symm (whiten K w))).map α.symm, fun T φ => ?_⟩
    have bijective := encrypt_bijective (fun ℓ => (rounds α β (closedRing T φ) ℓ).injective) (T, K)
    exact bijective.1 (Eq.trans (by simp [encrypt_rounds, ringOracle]) (invFun_eq (bijective.2 w)).symm)

/-- The random choices of the idealized model, in another order: first what we give to the adversary, then the rest of the
tables, and then the ring. -/
theorem pr_eq_ring (E : Permutations p × Key p × Addresses p → Prop) :
    (unif _).pr E = (unif (Addresses p)).ex fun c => (unif (Str p.n')).ex fun K => (unif (Entries p)).ex fun s =>
      (unif (Equiv.Perm (Block p) × Equiv.Perm (Block p))).ex fun ends => (tablesGiven c s).ex fun T =>
        (unif (Members p)).pr fun φ => E (rounds ends.1 ends.2 (closedRing T φ), (T, K), c) := by
  let reorder : Addresses p × Str p.n' × Tables p × Permutations p ≃ Permutations p × Key p × Addresses p :=
    ⟨fun (c, K, T, P) => (P, (T, K), c), fun (P, (T, K), c) => (c, K, T, P), fun _ => rfl, fun _ => rfl⟩
  rw [← pr_unif_equiv reorder, pr_unif_prod]
  refine Law.ex_congr _ fun c => ?_
  rw [pr_unif_prod]
  refine Law.ex_congr _ fun K => ?_
  rw [pr_unif_prod, ← bind_tablesGiven c, Law.ex_bind]
  refine Law.ex_congr _ fun s => ?_
  rw [Law.ex_comm _ (tablesGiven c s)]
  refine Law.ex_congr _ fun T => ?_
  rw [← pr_unif_comp (law_rounds T), pr_unif_prod]
  rfl

/-- **It is enough to hide the tables in the real world.** -/
theorem idealSuccess_le_of_ring {q : ℕ} {ε : ℝ} {A : Addresses p → Entries p → QueryAlg (IdealQuery p) (Block p) (Key p)}
    (few : ∀ c s, (A c s).AtMost q)
    (hidden : ∀ c s (B : QueryAlg (RingQuery p) (Block p) (Tables p)), B.AtMost q →
      ((tablesGiven c s).ex fun T => (realWorld T).pr fun O => B.run O = T) ≤ ε) : idealSuccess A ≤ ε := by
  rw [idealSuccess, pr_eq_ring]
  refine Law.ex_le_const _ fun c => Law.ex_le_const _ fun K => Law.ex_le_const _ fun s => Law.ex_le_const _ fun (α, β) => ?_
  choose answer one correct using hasQueries_idealOracle α β K
  obtain ⟨B, hB, runs⟩ := ((few c s).hasQueries.comp (C := fun O x => answer x O) one).map Prod.fst
  refine le_trans (Law.ex_mono_support _ fun T hT => Law.pr_mono (unif _) fun φ found => ?_)
    (hidden c s B (by simpa using hB))
  have leaked : entries T c = s := by
    obtain ⟨T, rfl⟩ := mem_support_law.1 hT
    exact funext fun ℓ => update_self ..
  simp only [runs, correct, ← leaked]
  exact congrArg Prod.fst found

end WhiteBox.Ideal
