import RandomizedEncodings.Statements
import RandomizedEncodings.Garbling.Bits
import RandomizedEncodings.Calls.Rules
import RandomizedEncodings.Labels.FromCalls
import Shared.Algebra.MvPolynomial.Cube
import Shared.Probability.Uniform
import Shared.LinearAlgebra.Logb

/-! # Tests of the definitions -/

noncomputable section

namespace RandomizedEncodings

open Complexity

/-- The hypothesis of the theorems can be met: the parity of `n = 2 ^ d` bits is shallow. -/
theorem shallow_parity {c : ℝ} (hc : 0 ≤ c) {d : ℕ} (hd : 1 ≤ d) :
    Shallow (1 + c) 1 (2 ^ d) fun (z : Str (2 ^ d)) (_ : Fin 1) => F2.toBool (∑ i, F2.ofBool (z i)) := by
  have tree := (HasDepth.sum_univ (S := Set.range fun i (z : Str (2 ^ d)) => F2.ofBool (z i)) (d := 0) (k := d)
    (f := fun i z => F2.ofBool (z i)) (by simp) fun i => .input ⟨i, rfl⟩).inSizeDepth
  refine ⟨by simp, by simpa using Nat.one_le_two_pow,
    (MapInSizeDepth.reindex tree fun _ : Fin 1 => ()).mono (by simp) (Nat.le_floor ?_)⟩
  simpa [Real.logb_two_two_pow] using
    Real.rpow_le_rpow_of_exponent_le (x := d) (y := 1) (z := 1 + c) (by exact_mod_cast hd) (by linarith)

/-- A smaller exponent is a stronger hypothesis. So the least of the constants `c` in the statements serves for all. -/
theorem Shallow.mono {ι κ : Type} [Fintype ι] [Fintype κ] {e e' : ℝ} {a n : ℕ} {F : (ι → Bool) → κ → Bool}
    (h : Shallow e a n F) (hn : 2 ≤ n) (he : e ≤ e') : Shallow e' a n F := by
  have : 1 ≤ Real.logb 2 n := Real.one_le_logb one_lt_two (mod_cast hn)
  exact ⟨h.1, h.2.1, h.2.2.mono le_rfl (by gcongr)⟩

/-- The encoding of AND that just outputs its value. -/
def plainAnd : RandomizedEncoding 2 1 where
  coins := 0
  length := 1
  encoder x _ := x (.inl 0) && x (.inl 1)
  decoder w := w
  simulator x _ := x (.inl 0)

/-- That encoding is perfect, so the content of the theorem lies in decomposability, which excludes it. -/
theorem plainAnd_not_decomposable : plainAnd.IsPerfect (fun z _ => z 0 && z 1) ∧ ¬ plainAnd.IsDecomposable := by
  refine ⟨⟨fun _ _ => rfl, fun _ => rfl⟩, fun h => ?_⟩
  obtain ⟨S, hS, h⟩ := h (0 : Fin 1)
  have mem (i : Fin 2) : i ∈ S := by
    by_contra hi
    exact (by decide : ∀ i : Fin 2, (true && true) ≠ (decide (0 ≠ i) && decide (1 ≠ i))) i
      (congrFun (h (x := fun _ => true) (y := fun j => decide (j ≠ i)) fun j hj =>
        (decide_eq_true (ne_of_mem_of_not_mem hj hi)).symm) fun _ => false)
  exact absurd (Finset.card_le_one.1 hS 0 (mem 0) 1 (mem 1)) (by decide)

/-- An output of a circuit of depth `d` reads at most `2 ^ d` bits. -/
theorem HasSizeDepth.dependsOnAtMost {ι κ : Type} [Fintype ι] [Fintype κ] {F : (ι → Bool) → κ → Bool} {s d : ℕ}
    (h : HasSizeDepth F s d) (j : κ) : DependsOnAtMost (2 ^ d) fun x => F x j := by
  have output : InSizeDepth .binary (fun x => F x j) s d :=
    (h.2.2.reindex fun _ : Unit => j).mono le_rfl (Nat.floor_natCast d).le
  exact output.binary_induction (P := fun d f => DependsOnAtMost (2 ^ d) f)
    (fun _ i => ⟨{i}, by simpa using Nat.one_le_two_pow, fun _ _ e => e i (by simp)⟩)
    (fun _ _ => ⟨∅, by simp, fun _ _ _ => rfl⟩) fun _ op _ _ hu hv => (hu.gate op hv).mono (by omega)

/-- The AND of `n` bits, in the clear. -/
def plainAll (n : ℕ) : RandomizedEncoding n 1 where
  coins := 0
  length := 1
  encoder x _ := decide (∀ i, x i = true)
  decoder w := w
  simulator x _ := x (.inl 0)

/-- The bounds on degree, locality and depth exclude it when `n` is large. -/
theorem plainAll_not_local {n t : ℕ} : ((plainAll n).HasDegree t → n ≤ t) ∧ ((plainAll n).HasLocality t → n ≤ t) ∧
    ∀ size, HasSizeDepth (plainAll n).encoder size t → n ≤ 2 ^ t := by
  have reads {t : ℕ} (h : DependsOnAtMost t fun x : Fin n ⊕ Fin 0 → Bool => decide (∀ i, x i = true)) : n ≤ t := by
    obtain ⟨S, hS, h⟩ := h
    have all : S = Finset.univ := Finset.eq_univ_of_forall fun i => by
      by_contra hi
      have := h (x := fun _ => true) (y := fun j => decide (j ≠ i)) fun j hj =>
        (decide_eq_true (ne_of_mem_of_not_mem hj hi)).symm
      simpa using of_decide_eq_true (this.symm.trans (by simp)) i
    simpa [all] using hS
  refine ⟨fun h => ?_, fun h => reads (h (0 : Fin 1)), fun _ h => reads (h.dependsOnAtMost (0 : Fin 1))⟩
  have degree : HasCubeDegreeLE
      (fun x : Fin n ⊕ Fin 0 → Bool => if decide (∀ i, x i = true) then (1 : ZMod 2) else 0) t := h (0 : Fin 1)
  have count := degree.two_pow_le_card fun e => by simpa using congrFun e fun _ => true
  have one : 2 ^ (Fintype.card (Fin n ⊕ Fin 0) - t) ≤ 1 := count.trans (Finset.card_le_one.2 fun x hx y hy => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, ite_eq_right_iff, decide_eq_true_eq, not_forall]
      at hx hy
    exact funext fun i => (hx.1 i).trans (hy.1 i).symm)
  have := Nat.pow_le_pow_iff_right one_lt_two |>.1 (one.trans_eq (pow_zero 2).symm)
  simp at this
  omega

variable {ℓ k : ℕ} {f : Str ℓ → Str k} {α : Type} {secret : Str ℓ → α} {z z' : Str ℓ}

/-- Nor can a perfect encoding just output the input: whatever can be read off it is a function of `f z`. -/
theorem RandomizedEncoding.IsPerfect.reveals_only_output {E : RandomizedEncoding ℓ k} (h : E.IsPerfect f)
    {read : Str E.length → α} (reads : ∀ z r, read (E.encode z r) = secret z) (hf : f z = f z') :
    secret z = secret z' := by
  obtain ⟨σ, same⟩ := exists_perm_of_law_eq (X := E.encode z) (Y := E.encode z') (by rw [h.hides, h.hides, hf])
  rw [← reads z fun _ => false, ← same, reads]

/-- The same holds for what the receiver gets in a secure round of transfers. -/
theorem TransferProtocol.SecurelyComputes.reveals_only_output {size : ℕ} {P : TransferProtocol ℓ k}
    {owner : Fin ℓ → Role} (h : P.SecurelyComputes owner f size) {read : Str P.transfers → α}
    (reads : ∀ z r, read (P.received owner z r) = secret z) (hf : f z = f z') : secret z = secret z' := by
  obtain ⟨simulator, -, simulates⟩ := h.hides
  obtain ⟨σ, same⟩ := exists_perm_of_law_eq (X := P.received owner z) (Y := P.received owner z')
    (by rw [simulates, simulates, hf])
  rw [← reads z fun _ => false, ← same, reads]

/-- The sender hands over its bit, and the receiver computes the AND. -/
def openTransfers : TransferProtocol 2 1 where
  coins := 0
  transfers := 2
  offer x j := if j.1 = 0 then x (.inl 0) else j.2
  choose z _ := z 1
  output w _ := w 0 && w 1

/-- That protocol is correct, and it is not secure. -/
theorem openTransfers_not_secure :
    (∀ z r, openTransfers.output (openTransfers.received ![.sender, .receiver] z r) = fun _ => z 0 && z 1) ∧
      ∀ size, ¬ openTransfers.SecurelyComputes ![.sender, .receiver] (fun z _ => z 0 && z 1) size :=
  ⟨fun _ _ => rfl, fun _ h => absurd (h.reveals_only_output (read := fun w : Str 2 => w 0) (secret := fun z => z 0)
    (z := ![false, false]) (z' := ![true, false]) (fun _ _ => rfl) rfl) (by decide)⟩

/-- The sender does not see the receiver's input, and a transfer depends on one bit that the receiver chooses. So
comparing two strings of `n` bits takes `n` transfers. -/
theorem equality_needs_transfers {n size : ℕ} {P : TransferProtocol (n + n) 1}
    (h : P.SecurelyComputes (Fin.addCases (fun _ => .sender) fun _ => .receiver)
      (fun z _ => decide (∀ i, z (Fin.castAdd n i) = z (Fin.natAdd n i))) size) : n ≤ P.transfers := by
  let owner : Fin (n + n) → Role := Fin.addCases (fun _ => .sender) fun _ => .receiver
  have sender (x y y' : Str n) :
      inputsOf owner {.sender} (Fin.append x y) = inputsOf owner {.sender} (Fin.append x y') := by
    funext i; cases i using Fin.addCases <;> simp [inputsOf, owner, -Fin.natAdd_eq_addNat]
  have receiver (x x' y : Str n) :
      inputsOf owner {.receiver} (Fin.append x y) = inputsOf owner {.receiver} (Fin.append x' y) := by
    funext i; cases i using Fin.addCases <;> simp [inputsOf, owner, -Fin.natAdd_eq_addNat]
  have injective : Function.Injective fun y : Str n => P.choose (inputsOf owner {.receiver} (Fin.append y y)) :=
    fun y y' e => by
      have same : P.received owner (Fin.append y y) (fun _ => false) =
          P.received owner (Fin.append y y') fun _ => false := by
        funext j
        simp only [TransferProtocol.received, sender y y y', receiver y y' y']
        exact congrArg (fun c : Str _ => P.offer _ (j, c j)) e
      have := congrFun ((h.correct _ _).symm.trans ((congrArg P.output same).trans (h.correct _ _))) 0
      simpa [funext_iff, -Fin.natAdd_eq_addNat] using this
  simpa using (Nat.pow_le_pow_iff_right one_lt_two).1 (by simpa using Fintype.card_le_of_injective _ injective)

/-- Whatever a minority can read off its views in a secure protocol is a function of its inputs and `f z`. -/
theorem Protocol.SecurelyComputes.reveals_only_output {parties rounds size : ℕ} {P : Protocol ℓ k parties rounds}
    {owner : Fin ℓ → Fin parties} (h : P.SecurelyComputes owner f size) {T : Finset (Fin parties)}
    (minority : 2 * T.card < parties) {read : (T × ViewBit ℓ P.coins rounds parties P.length → Bool) → α}
    (reads : ∀ z r, read (fun b => P.view owner z r rounds b.1 b.2) = secret z)
    (hT : inputsOf owner T z = inputsOf owner T z') (hf : f z = f z') : secret z = secret z' := by
  obtain ⟨simulator, -, simulates⟩ := h.hides T minority
  have real := simulates z
  rw [hT, hf, ← simulates z'] at real
  obtain ⟨σ, same⟩ := exists_perm_of_law_eq real
  exact (reads z fun _ => false).symm.trans ((congrArg read (same _).symm).trans (reads z' _))

/-- Three parties send their bits to each other, and add them up. -/
def broadcast : Protocol 3 1 3 1 where
  coins := 0
  length := 1
  send _ p v _ := v (.inl p)
  output _ v _ := v (.inr (.inr (0, 0, 0))) ^^ v (.inr (.inr (0, 1, 0))) ^^ v (.inr (.inr (0, 2, 0)))

/-- That protocol is correct, and it is not secure. -/
theorem broadcast_not_secure :
    (∀ z r p, broadcast.output p (broadcast.view id z r 1 p) = fun _ => z 0 ^^ z 1 ^^ z 2) ∧
      ∀ size, ¬ broadcast.SecurelyComputes id (fun z _ => z 0 ^^ z 1 ^^ z 2) size := by
  have got (z r p) (q : Fin 3) : broadcast.view id z r 1 p (.inr (.inr (0, q, (0 : Fin 1)))) = z q := by
    rw [Protocol.view.eq_def]
    show broadcast.view id z r 0 q (.inl q) = _
    rw [Protocol.view.eq_def]
    simp [inputsOf]
  refine ⟨fun z r p => funext fun _ => ?_, fun _ h => ?_⟩
  · rw [← got z r p 0, ← got z r p 1, ← got z r p 2]
    rfl
  · exact absurd (h.reveals_only_output (T := {0}) (by decide)
      (read := fun w => w (⟨0, by simp⟩, .inr (.inr (0, 1, (0 : Fin 1))))) (secret := fun z => z 1)
      (z := ![false, false, false]) (z' := ![false, true, true]) (fun z r => got z r 0 1) (by decide) rfl) (by decide)

/-- After the last round nothing is blanked out: each message is what its sender computed from its view at that time. -/
theorem Protocol.view_message {ℓ k parties rounds : ℕ} (P : Protocol ℓ k parties rounds) (owner : Fin ℓ → Fin parties)
    (z : Str ℓ) (r : Fin parties × Fin P.coins → Bool) (p sender : Fin parties) (round : Fin rounds) (i : Fin P.length) :
    P.view owner z r rounds p (.inr (.inr (round, sender, i))) =
      P.send round sender (P.view owner z r round sender) (p, i) := by
  rw [Protocol.view, ite_eq_left round.2]

/-- In one round, three parties cannot securely compute the AND of two bits held by two of them: the first could also
work out its output for the other value of its bit. -/
theorem one_round_not_secure (P : Protocol 2 1 3 1) (size : ℕ) :
    ¬ P.SecurelyComputes ![0, 1] (fun z _ => z 0 && z 1) size := fun h => by
  let first (coins : Fin P.coins → Bool) : ViewBit 2 P.coins 1 3 P.length → Bool :=
    Sum.elim ![true, false] (Sum.elim coins fun _ => false)
  let other (v : ViewBit 2 P.coins 1 3 P.length → Bool) : ViewBit 2 P.coins 1 3 P.length → Bool :=
    Sum.elim ![true, false] (Sum.elim (fun i => v (.inr (.inl i))) fun m =>
      if m.2.1 = 0 then P.send 0 0 (first fun i => v (.inr (.inl i))) (0, m.2.2) else v (.inr (.inr m)))
  have start (z r) (p : Fin 3) : P.view ![0, 1] z r (0 : Fin 1) p =
      Sum.elim (inputsOf ![0, 1] {p} z) (Sum.elim (fun i => r (p, i)) fun _ => false) := by
    funext b
    rcases b with i | i | ⟨round, q, i⟩ <;> rw [Protocol.view] <;> simp
  have replaced (z r) : other (P.view ![0, 1] z r 1 0) = P.view ![0, 1] ![true, z 1] r 1 0 := by
    funext b
    rcases b with i | i | ⟨round, q, i⟩
    · rw [Protocol.view]; fin_cases i <;> simp [other, inputsOf]
    · simp only [other, Sum.elim_inr, Sum.elim_inl, Protocol.view]
    · obtain rfl : round = 0 := Subsingleton.elim _ _
      simp only [other, first, Sum.elim_inr, P.view_message, start, Protocol.view]
      split_ifs with hq
      · subst hq
        congr 2
        funext j; fin_cases j <;> simp [inputsOf]
      · congr 2
        funext j; fin_cases j <;> simp [inputsOf, Ne.symm hq]
  exact absurd (h.reveals_only_output (T := {0}) (by decide)
    (read := fun w => P.output 0 (other fun b => w (⟨0, by simp⟩, b)) 0) (secret := fun z => z 1)
    (z := ![false, false]) (z' := ![false, true]) (fun z r => by simp [replaced, h.correct]) (by decide) rfl) (by decide)

/-- A step leads only to predicates that determine those it starts from. -/
theorem HasStep.determines {Y : Type} {ρ K D : ℕ} {S S' : Set (Y → F2)} (h : HasStep ρ K D S S') {ψ : Y → F2}
    (hψ : ψ ∈ S) {y y' : Y} (e : ∀ φ ∈ S', φ y = φ y') : ψ y = ψ y' := by
  obtain ⟨m, -, φ, E, decoder, hφ, same, -⟩ := h 1 (fun _ => ψ) fun _ => hψ
  have h := E.correct y (fun _ => (1, 0)) 0
  rw [show labels φ (E.encoder (fun _ => (1, 0), 0)) y = labels φ (E.encoder (fun _ => (1, 0), 0)) y' from
    funext fun j => by simp [labels, e _ (hφ j)], same, ← same y', E.correct] at h
  simpa [labels] using (congrFun h 0).symm

open scoped Pointwise in
/-- A label of `x + y` can be replaced by two labels of `x` and `y`, and not by one. -/
theorem xor_replaceable :
    let x : F2 × F2 → F2 := Prod.fst
    let y : F2 × F2 → F2 := Prod.snd
    Replaceable (fun _ : Fin 1 => x + y) {x, y} 2 5 ∧ ∀ D, ¬ Replaceable (fun _ : Fin 1 => x + y) {x, y} 1 D := by
  intro x y
  constructor
  · have sum : x + y ∈ sumsOf (2 ^ 1) {x, y} := by
      rw [sumsOf, pow_one, two_nsmul]
      exact Set.add_mem_add (by simp) (by simp)
    exact EncodedBy.replaceable (D := 3)
      (((EncodedBy.sum ⟨x, by simp⟩ sum).shorten (ι := Fin 1) (by simp)).mono le_rfl le_rfl (by omega))
  · rintro D ⟨m, hm, φ, E, decoder, hφ, same, -⟩
    obtain rfl : m = 1 := le_antisymm hm E.le
    have determines (s s' : F2 × F2) (e : φ 0 s = φ 0 s') : s.1 + s.2 = s'.1 + s'.2 := by
      have h := E.correct s (fun _ => (1, 0)) 0
      rw [show labels φ (E.encoder (fun _ => (1, 0), 0)) s = labels φ (E.encoder (fun _ => (1, 0), 0)) s' from
        funext fun j => by simp [labels, Subsingleton.elim j 0, e], same, ← same s', E.correct] at h
      simpa [labels, x, y] using (congrFun h 0).symm
    rcases hφ 0 with e | e
    · exact absurd (determines (0, 0) (0, 1) (by rw [e])) (by decide)
    · exact absurd (determines (0, 0) (1, 0) (by rw [e])) (by decide)

/-- On the wires themselves a long key gains nothing, even with public state: a key for the sum of `N` wires has
rate `N`. -/
theorem LabelEncoding.sum_of_wires {N B m : ℕ} {wire : Fin m → Fin N}
    (E : LabelEncoding (fun (_ : Fin B) (y : Fin N → F2) => ∑ i, y i) fun j y => y (wire j)) : N * B ≤ m := by
  have each (i : Fin N) : B ≤ Fintype.card {j // wire j = i} := by
    let w := labels (fun j (y : Fin N → F2) => y (wire j)) (E.encoder (0, 0)) 0
    have consistent (α : Fin B → F2) :
        ∃ r, w = labels (fun j (y : Fin N → F2) => y (wire j)) (E.encoder (fun b => (α b, 0), r)) 0 :=
      E.exists_coins ((E.correct 0 0 0).trans (funext fun b => by simp [labels]))
    choose r same using consistent
    let seen (α : Fin B → F2) := labels (fun j (y : Fin N → F2) => y (wire j)) (E.encoder (fun b => (α b, 0), r α))
      (Pi.single i 1)
    have rest (α j) (hj : wire j ≠ i) : seen α j = w j := by
      rw [same α]; simp [seen, labels, hj]
    have reveals (α) : E.decoder (Pi.single i 1) (seen α) = α := by
      rw [E.correct]; funext b; simp [labels]
    have injective : Function.Injective fun α (j : {j // wire j = i}) => seen α j := fun α α' e => by
      rw [← reveals α, ← reveals α']
      refine congrArg _ (funext fun j => ?_)
      by_cases hj : wire j = i
      · exact congrFun e ⟨j, hj⟩
      · rw [rest α j hj, rest α' j hj]
    have count := Fintype.card_le_of_injective _ injective
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at count
    exact (Nat.pow_le_pow_iff_right one_lt_two).1 count
  calc N * B = ∑ _i : Fin N, B := by simp
    _ ≤ ∑ i, Fintype.card {j // wire j = i} := Finset.sum_le_sum fun i _ => each i
    _ = m := by rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv wire), Fintype.card_fin]

end RandomizedEncodings
