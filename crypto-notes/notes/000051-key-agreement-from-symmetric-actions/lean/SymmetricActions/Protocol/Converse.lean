import SymmetricActions.Protocol.Eavesdropper
import SymmetricActions.Protocol.Key

/-! # Hardness is necessary (Proposition 15.5)

Here the solver is one that shows the object not to be hard, so it succeeds on every relabeling with probability 2/3. A small
probability of success on random pairs is first raised by repetition, in `Average`. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Filter Complexity Cryptography
set_option synthInstance.maxSize 2000

section
variable {α : Type} {e : α → Tree}

/-- A polynomial-time algorithm that makes parallel calls to a quantum circuit is a quantum circuit. -/
theorem exists_computes_calls {ι X Y Z : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, Coded (X a)] [∀ a, Bits (X a)]
    [∀ a, Coded (Idx (X a))] [∀ a, Coded (Y a)] [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] [∀ a, Coded (Z a)] [∀ a, Bits (Z a)]
    [∀ a, Coded (Idx (Z a))] [∀ a, Nonempty (Z a)] (hι : Listed e ι) (hX : PSpace e X) (hY : PSpace e Y) (hZ : PSpace e Z)
    {query : ∀ a, ι a → X a → Y a} {finish : ∀ a, X a × (ι a → Z a) → F2}
    (hquery : PTime (ext (ext e ι) fun p => X p.1) fun p => query p.1.1 p.1.2 p.2)
    (hfinish : PTime (ext e fun a => X a × (ι a → Z a)) fun p => finish p.1 p.2) :
    ∃ s, PBound e s ∧ ∀ a (Q : QuantumModel) (f : Y a → Law (Z a)) (S : ℝ), 1 ≤ S → Q.Computes f S →
      Q.Computes (fun x => (Law.pi fun i => f (query a i x)).map fun z => finish a (x, z)) (S * s a) := by
  obtain ⟨s₁, hs₁, ask⟩ := PTime.hasCirc (f := fun p : Σ a, ι a => query p.1 p.2) hquery (hX.pull _ ptree_ext) (hY.pull _ ptree_ext)
  obtain ⟨s₁, hs₁, le⟩ := hs₁.exists_forall_le hι.bounded
  obtain ⟨s₂, hs₂, output⟩ := PTime.hasCirc (X := fun a => X a × (ι a → Z a)) (Y := fun _ => F2) (f := finish) hfinish
    (by polytime) (by polytime)
  have lenX : PBound e fun a => len (X a) := hX.idx.pbound_card
  have lenY : PBound e fun a => len (Y a) := hY.idx.pbound_card
  have lenZ : PBound e fun a => len (Z a) := hZ.idx.pbound_card
  have lenAll : PBound e fun a => len (ι a → Z a) := (hZ.arrow hι).idx.pbound_card
  let each (a) := 200 * (s₁ a + len (Y a)) + 100 * (len (X a) + len (Z a))
  let last (a) := 100 * (s₂ a + len (X a) + len (ι a → Z a) + len F2)
  refine ⟨fun a => Fintype.card (ι a) + (Fintype.card (ι a) * each a + last a), by simp only [each, last]; polytime,
    fun a Q f S one hf => ?_⟩
  have call (i) : HasCirc (query a i) (s₁ a) := (ask ⟨a, i⟩).mono (le ⟨a, i⟩)
  refine ((QuantumModel.Computes.pi fun i => hf.comp (call i)).map (output a)).mono ?_
  have room := mul_le_mul_of_nonneg_right one ((Fintype.card (ι a) * each a + last a).cast_nonneg (α := ℝ))
  simp only [each, last] at room ⊢
  push_cast at room ⊢
  linarith

variable {n m N R : α → ℕ} {I J : α → Type} [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)] [∀ a, Coded (I a)]
  [∀ a, Fintype (J a)] [∀ a, DecidableEq (J a)] [∀ a, Coded (J a)] {P : ∀ a, J a → Program (n a) (I a) (m a)}
  {known : ∀ a, Knowledge (n a) (I a) (J a)}

@[ptime] theorem ptime_recover {table : ∀ a, Transversals (n a)} {ρ : ∀ a, Claim (n a)} {w : ∀ a, Painting (n a)}
    {g : ∀ a, Perm (Fin (n a))} (hn : PTime e n) (ht : PTime e table) (hρ : PTime e ρ) (hw : PTime e w) (hg : PTime e g) :
    PTime e fun a => recover (table a) (ρ a) (w a) (g a) := by
  unfold recover sift; polytime

variable (hn : PTime e n) (hm : PTime e m) (hI : Listed e I) (hJ : Listed e J) (hN : PTime e N)
include hn hm hI hJ hN

section
variable {X : α → Type} [∀ a, Coded (X a)] {view : ∀ a, View (n a) (I a) (m a) (J a × Fin (N a + 1)) (X a)}

@[ptime] theorem ptime_cardAt {place : ∀ a, Place (n a) (I a) (J a × Fin (N a + 1))} (hv : PTime e view) (hp : PTime e place) :
    PTime e fun a => cardAt (view a) (place a) := by
  unfold cardAt; polytime

@[ptime] theorem ptime_decipher {see : ∀ a, Place (n a) (I a) (J a × Fin (N a + 1)) → F2} (hk : PTime e known)
    (hv : PTime e view) (hs : PTime e see) : PTime e fun a => decipher (known a) (view a) (see a) := by
  unfold decipher sumOfKeys majority overhear; polytime

@[ptime] theorem ptime_seenSide [∀ a, MulAction (Perm (Fin (n a))) (X a)] {x : ∀ a, X a}
    {answers : ∀ a, Place (n a) (I a) (J a × Fin (N a + 1)) × Fin (R a) → Perm (Fin (n a))} (hX : Relabels e n X) (hR : PTime e R)
    (hP : PTime e P) (hk : PTime e known) (hx : PTime e x) (hv : PTime e view) (ha : PTime e answers) :
    PTime e fun a => seenSide (P a) (known a) (x a) (view a) (answers a) := by
  unfold seenSide; polytime

end

/-- Eve calls the solver `R` times on each object of gadget 0. -/
def eavesdropper {A : Action} {n m N : ℕ} {I J : Type} [Fintype I] [DecidableEq I] [Coded I] [Fintype J] [DecidableEq J] [Coded J]
    (P : J → Program n I m) (known : Knowledge n I J) (R : ℕ) (solver : Solver A n)
    (input : A.Object n × View n I m (J × Fin (N + 1)) (A.Object n)) : Law F2 :=
  (Law.pi fun call : Place n I (J × Fin (N + 1)) × Fin R => solver (input.1, (cardAt input.2 call.1).1)).map fun answers =>
    decipher known input.2 (seenSide P known input.1 input.2 answers)

theorem computes_eavesdropper {A : Action} (hA : A.IsEfficient) (length : PTime e fun a => A.length (n a)) (hR : PTime e R)
    (hP : PTime e P) (hk : PTime e known) :
    ∃ s, PBound e s ∧ ∀ a (Q : QuantumModel) (solver : Solver A (n a)) (S : ℝ), 1 ≤ S → Q.Computes solver S →
      Q.Computes (eavesdropper (N := N a) (P a) (known a) (R a) solver) (S * s a) := by
  have hX := relabels_objects hA hn
  exact exists_computes_calls (ι := fun a => Place (n a) (I a) (J a × Fin (N a + 1)) × Fin (R a))
    (X := fun a => A.Object (n a) × View (n a) (I a) (m a) (J a × Fin (N a + 1)) (A.Object (n a)))
    (query := fun a call input => (input.1, (cardAt input.2 call.1).1))
    (finish := fun a p => decipher (known a) p.1.2 (seenSide (P a) (known a) p.1.1 p.1.2 p.2))
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)

end

/-- Independent calls, each of which succeeds half the time, rarely all fail. -/
theorem pr_all_fail {ι Z : Type} [Fintype ι] (R : ℕ) {μ : ι → Law Z} {good : ι → Z → Prop} (h : ∀ i, 1 / 2 ≤ (μ i).pr (good i)) :
    ((Law.pi fun call : ι × Fin R => μ call.1).pr fun z => ∃ i, ∀ r, ¬good i (z (i, r))) ≤ Fintype.card ι * (1 / 2) ^ R := by
  refine Law.pr_exists_le_card_mul_const _ fun i => ?_
  have all := Law.pr_iid_forall (ι := Fin R) (μ i) fun z => ¬good i z
  rw [Law.iid, ← Law.pi_map_comp (fun call : ι × Fin R => μ call.1) (e := Prod.mk i) fun _ _ h => congrArg Prod.snd h,
    Fintype.card_fin] at all
  exact all.trans_le (pow_le_pow_left₀ (Law.pr_nonneg ..) (by rw [Law.pr_not]; linarith [h i]) R)

namespace Setup
variable {d : ℕ → ℕ} (U : Setup d) {A : Action}

/-- The number of calls for each object. -/
def calls (n : ℕ) : ℕ := Fintype.card (Place n (U.I n) (U.Runs n)) + n

theorem exists_advantage_ge {n : ℕ} (pos : 0 < n) {x : A.Object n} {solver : Solver A n}
    (solves : ∀ g : Perm (Fin n), 2 / 3 ≤ success solver x (g • x)) : ∃ known,
    1 / 2 - 2 / 2 ^ n ≤ ((U.protocol n).acting (A.Object n)).advantage x (eavesdropper (U.program n) known (U.calls n) solver) := by
  obtain ⟨known, deciphers⟩ := exists_knowledge (N := U.runs n) (R := U.calls n) _ (U.runnable n pos).valid (U.opens n) x
  let P := U.program n
  let eve (p : SessionCoins _ _ _ _ (U.runs n)) := eavesdropper P known (U.calls n) solver (x, viewOf P x p)
  have alice (p) : 1 - 1 / 2 ^ n ≤ (eve p).mass (aliceKey P x p) := by
    have fail := pr_all_fail (U.calls n) (μ := fun place => solver (x, (cardAt (viewOf P x p) place).1))
      (good := fun place g => g • x = (cardAt (viewOf P x p) place).1) fun place => by
        obtain ⟨g, eq⟩ : ∃ g : Perm (Fin n), (cardAt (viewOf P x p) place).1 = g • x := by
          rw [viewOf, cardAt_publish]
          exact Program.exists_opening_eq_smul ..
        simp only [eq]
        exact le_trans (by norm_num) (solves g)
    have small : Fintype.card (Place n (U.I n) (U.Runs n)) * (1 / 2 : ℝ) ^ U.calls n ≤ 1 / 2 ^ n := by
      rw [calls, one_div_pow, pow_add, mul_one_div, ← div_div]
      gcongr
      exact (div_le_one (by positivity)).2 (by exact_mod_cast Nat.lt_two_pow_self.le)
    rw [show (eve p).mass _ = _ from Law.mass_map ..]
    refine le_trans (sub_le_sub_left (fail.trans small) 1) ((Law.pr_not ..).ge.trans (Law.pr_mono _ fun answers solved => ?_))
    simp only [not_exists, not_forall, not_not] at solved
    exact deciphers p answers solved
  have bob (p) : 1 - 1 / 2 ^ n - (if aliceKey P x p ≠ bobKey P x p then 1 else 0) ≤ (eve p).mass (bobKey P x p) := by
    by_cases h : aliceKey P x p = bobKey P x p
    · rw [ite_eq_right (not_not.2 h), sub_zero, ← h]
      exact alice p
    · rw [ite_eq_left h]
      linarith [(eve p).mass_nonneg (bobKey P x p), (by positivity : (0 : ℝ) ≤ 1 / 2 ^ n)]
  have mean := (drawn (U.draw n)).ex_mono bob
  simp only [Law.ex_sub, Law.ex_const, ← Law.pr_eq] at mean
  have error := ((U.runnable n pos).error_eq (U.draw n) x).ge.trans (U.error_le pos x)
  refine ⟨known, le_trans ?_ ((U.runnable n pos).advantage_eq (U.draw n) x _).ge⟩
  linarith [show (2 : ℝ) / 2 ^ n = 2 * (1 / 2 ^ n) by ring]

/-- **The protocol is secure only on hard objects.** A solver of size `T` gives an eavesdropper who almost always finds the key.
Her size is `T` times a polynomial in the parties' time. -/
theorem hard_of_secure (hA : A.IsEfficient) : ∃ C : ℕ, ∀ Q, ∀ n, 2 ≤ n → ∀ (x : A.Object n) (T : ℝ), 1 ≤ T →
    ((U.protocol n).acting (A.Object n)).Secure Q x (T * (n : ℝ) ^ (C * (d n + 1))) (1 / 2 - 2 / 2 ^ n) → Hard Q x T := by
  let Advice (n : ℕ) := Knowledge n (U.I n) (U.J n)
  have time : PTree (ext (clockWithLength d A) Advice) fun a => clock d a.1 := PTree.self.fst.fst
  have calls : PTime (clock d) U.calls := by unfold calls; polytime [U.listedI, U.listedJ, U.ptime_runs]
  obtain ⟨s, hs, computes⟩ := computes_eavesdropper (P := fun a : Σ n, Advice n => U.program a.1) (known := fun a => a.2)
    (ptime_degree.pull _ time) (U.ptime_m.pull _ time) (U.listedI.pull _ time) (U.listedJ.pull _ time) (U.ptime_runs.pull _ time) hA
    PTree.self.fst.snd (calls.pull _ time) (U.ptime_program.pull _ time) .var
  obtain ⟨b, hb, le⟩ := exists_bound_of_advice hA (by unfold Advice; polytime [U.listedI, U.listedJ]) hs
  obtain ⟨C, bound⟩ := le_pow_of_pbound hb
  refine ⟨C, fun Q n two x T one secure ⟨solver, size, solves⟩ => ?_⟩
  obtain ⟨known, advantage⟩ := U.exists_advantage_ge (by omega) solves
  refine not_lt.2 advantage (secure _ ((computes ⟨n, known⟩ Q solver T one size).mono ?_))
  gcongr
  exact_mod_cast (le _).trans (bound n _ two (Nat.lt_succ_self _))

end Setup
end SymmetricActions.Cards
