import Mathlib
import ThreeXors.Background.Translation.FullLists
import ThreeXors.Definitions.GeneralTheorem
import Foundations.Notions.EveryLengthFree
import Foundations.Machines
import Foundations.Extra

/-! # From the library's notions to the working definitions

The working definitions have their own strings, probabilities, circuits, schemes and machines. This file matches each
with its counterpart in the library `Foundations`. In particular, chosen-ciphertext security (`cca`), polynomial running
time (`polyTime`) and a solver for the hint problem (`hintSolved`) carry over from the library to the working
definitions. -/

open scoped Classical

namespace ThreeXors.Bridge
open ThreeXors

/-- Concatenation of strings is Mathlib's. -/
theorem append_eq {a b : Nat} (x : Bits (Fin a)) (y : Bits (Fin b)) : ThreeXors.append x y = Fin.append x y := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; simp [ThreeXors.append]
  · rw [Fin.append_right]; simp [ThreeXors.append]

/-- Appending one bit is Mathlib's. -/
theorem snoc_eq {s : Nat} (g : Bits (Fin s)) (v : Fin 2) :
    ThreeXors.snoc g v = Fin.snoc (α := fun _ => Fin 2) g v := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]; simp [ThreeXors.snoc]
  · rw [Fin.snoc_castSucc]; simp [ThreeXors.snoc]

/-- A wire has the same value in both definitions. -/
theorem wire_val_eq {ι : Type} {s : Nat} (x : Bits ι) (g : Bits (Fin s)) (w : Wire ι s) :
    w.val x g = Notions.Wire.val x g w := by rcases w with _ | _ | _ <;> rfl

/-! ## Probabilities -/

/-- The fraction of a full list that satisfies E is the probability of E under the uniform distribution. -/
theorem prob_eq {Ω : Type} [Fintype Ω] [Nonempty Ω] {l : List Ω} (h : Full l) (E : Ω → Prop) :
    Notions.prob E = prob l E := by
  unfold Notions.prob prob
  rw [Crypto.Pr_uniform_eq_card, ← List.toFinset_card_of_nodup h.1, ← List.toFinset_card_of_nodup (h.1.filter _)]
  refine congrArg₂ (fun a b : Finset Ω => (a.card : ℚ) / (b.card : ℚ)) ?_ (?_ : Finset.univ = _)
  · ext a; simp [h.2 a]
  · ext a; simp [h.2 a]

/-- A probability over the image of a list is a probability over the list. -/
theorem prob_map {α β : Type} (l : List α) (f : α → β) (E : β → Prop) : prob (l.map f) E = prob l fun a => E (f a) := by
  unfold prob
  rw [List.filter_map, List.length_map, List.length_map]; rfl

/-- The image of a full list under a bijection is full. -/
theorem full_map {α β : Type} {l : List α} (h : Full l) (f : α → β) (g : β → α) (h1 : ∀ a, g (f a) = a)
    (h2 : ∀ b, f (g b) = b) : Full (l.map f) :=
  ⟨List.pairwise_map.2 (h.1.imp fun n e => n ((h1 _).symm.trans ((congrArg g e).trans (h1 _)))),
    fun b => List.mem_map.2 ⟨g b, h.2 _, h2 b⟩⟩

/-- `Close p q S` says that p and q differ by at most 1/S. -/
theorem close_iff (p q : Rat) (S : Nat) : Close p q S ↔ |p - q| ≤ 1 / (S : ℚ) := by
  rw [abs_le', neg_sub]; rfl

/-- A string of one bit is 1 if that bit is. -/
theorem unit_iff (z : Notions.Bits Unit) : z = 1 ↔ @Eq (Fin 2) (z ()) 1 :=
  ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

/-! ## Circuits, whose inputs may be renamed or set to constants -/

/-- A wire of a library circuit as a wire of a working circuit, where σ replaces each input by a new input or a
constant. -/
def substituteInWire {ι ι' : Type} {s : Nat} (σ : ι → ι' ⊕ Fin 2) : Notions.Wire ι s → Wire ι' s
  | .inl i => Sum.elim .inl (fun c => .inr (.inl c)) (σ i)
  | .inr w => .inr w

/-- The values of the old inputs under σ, when the new inputs have the values x. -/
def substituteInputs {ι ι' : Type} (σ : ι → ι' ⊕ Fin 2) (x : Bits ι') : Notions.Bits ι := fun i => Sum.elim x id (σ i)

/-- The new wire has the value of the old one at the substituted inputs. -/
theorem substituteInWire_val {ι ι' : Type} {s : Nat} (σ : ι → ι' ⊕ Fin 2) (x : Bits ι') (g : Bits (Fin s))
    (w : Notions.Wire ι s) : (substituteInWire σ w).val x g = Notions.Wire.val (substituteInputs σ x) g w := by
  rcases w with i | _ | _
  · show (Sum.elim .inl (fun c => .inr (.inl c)) (σ i) : Wire ι' s).val x g = Sum.elim x id (σ i)
    cases σ i <;> rfl
  · rfl
  · rfl

/-- A library circuit, with inputs renamed or set to constants, is a working circuit of the same size with the same
values at its gates. -/
theorem exists_working_circuit {ι ι' : Type} (σ : ι → ι' ⊕ Fin 2) {s : Nat} (C : Notions.Circuit ι s) :
    ∃ D : Circuit ι' s, ∀ x, D.gates x = C.gates (substituteInputs σ x) := by
  induction C with
  | nil => exact ⟨.nil, fun _ => funext nofun⟩
  | gate C op a b ih =>
    obtain ⟨D, h⟩ := ih
    refine ⟨.gate D op (substituteInWire σ a) (substituteInWire σ b), fun x => ?_⟩
    refine (snoc_eq (D.gates x)
      (op ((substituteInWire σ a).val x (D.gates x)) ((substituteInWire σ b).val x (D.gates x)))).trans ?_
    rw [substituteInWire_val, substituteInWire_val, h]; rfl

/-- A bound on the circuit size carries over to the working definitions, also after inputs are renamed or set to
constants. -/
theorem hasCircuit_subst {ι ι' κ : Type} (σ : ι → ι' ⊕ Fin 2) {f : Notions.Bits ι → Notions.Bits κ} {S : Nat}
    (h : Notions.HasCircuit f S) : HasCircuit (κ := κ) (fun x => f (substituteInputs σ x)) S := by
  obtain ⟨s, hs, C, out, h⟩ := h
  obtain ⟨D, e⟩ := exists_working_circuit σ C
  exact ⟨s, hs, D, fun k => substituteInWire σ (out k), fun x k => by rw [substituteInWire_val, e]; exact h _ k⟩

/-- A bound on the circuit size carries over from the library to the working definitions. -/
theorem hasCircuit {ι κ : Type} {f : Notions.Bits ι → Notions.Bits κ} {S : Nat}
    (h : Notions.HasCircuit f S) : HasCircuit (ι := ι) (κ := κ) f S := hasCircuit_subst .inl h

/-- A working oracle circuit is a library oracle circuit of the same size with the same values at its gates. -/
theorem exists_library_oracleCircuit {ι Q R : Type} {s : Nat} (C : OracleCircuit ι Q R s) :
    ∃ D : Notions.OracleCircuit ι Q R s, ∀ O x, C.gates O x = D.gates O x := by
  induction C with
  | nil => exact ⟨.nil, fun _ _ => funext nofun⟩
  | gate C op a b ih =>
    obtain ⟨D, h⟩ := ih
    refine ⟨.gate D op a b, fun O x => ?_⟩
    rw [OracleCircuit.gates, snoc_eq, wire_val_eq, wire_val_eq, h]; rfl
  | query C q j ih =>
    obtain ⟨D, h⟩ := ih
    refine ⟨.query D q j, fun O x => ?_⟩
    rw [OracleCircuit.gates, snoc_eq, funext fun i => wire_val_eq x (C.gates O x) (q i), h]; rfl

/-- A bound on the size of an oracle circuit carries over to the library. This is the direction that attackers need. -/
theorem hasOracleCircuit {ι κ Q R : Type} {A : (Bits Q → Bits R) → Bits ι → Bits κ} {S : Nat}
    (h : HasOracleCircuit A S) : Notions.HasOracleCircuit (ι := ι) (κ := κ) (Q := Q) (R := R) A S := by
  obtain ⟨s, hs, C, out, h⟩ := h
  obtain ⟨D, e⟩ := exists_library_oracleCircuit C
  exact ⟨s, hs, D, out, fun O x k =>
    (h O x k).trans ((wire_val_eq _ _ _).trans (congrArg (fun g => Notions.Wire.val x g (out k)) (e O x)))⟩

/-! ## Encryption -/

/-- The bit encryption scheme of the library at the security parameter n, as a scheme of the working definitions. -/
def scheme (E : Notions.StringEncryption 1) (n : Nat) : Scheme :=
  ⟨E.coins n, E.keyLen n, E.encCoins n, E.ctLen n, E.key n, E.enc n, E.dec n⟩

/-- Concatenation of strings is Mathlib's, as an equation of functions. -/
theorem append_fun : @ThreeXors.append = fun _ _ x y => Fin.append x y := by
  funext _ _ x y; exact append_eq x y

/-- An attacker accepts with the same probability in the two versions of the chosen-ciphertext game. -/
theorem accept_eq (E : Notions.StringEncryption 1) (n σ : Nat) (M A b) :
    (scheme E n).accept σ M A b = E.accept n σ M A b := by
  unfold Scheme.accept Scheme.ct Notions.StringEncryption.accept
  rw [append_fun]
  refine Eq.symm ((prob_eq ((full_bits (E.coins n)).pairs (full_bits (E.encCoins n))) _).trans (congrArg _ ?_))
  funext ⟨ρ, r⟩
  refine propext ((unit_iff _).trans (iff_of_eq (congrArg (fun O => @Eq (Fin 2) (A O _ ()) 1) (funext fun q => ?_))))
  exact congrArg (fun d => @ite _ _ d _ _) (Subsingleton.elim _ _)

/-- Chosen-ciphertext security at S (Definition 12.48) carries over to the working definitions. -/
theorem cca (E : Notions.StringEncryption 1) (n S : Nat) (h : E.CCAAt n S) : (scheme E n).CCA S := by
  refine ⟨?_, fun σ M A hM hA => ?_⟩
  -- Almost all keys are correct.
  · have := le_of_eq_of_le (prob_eq (Ω := Notions.Bits (Fin (E.coins n))) (full_bits (E.coins n)) _).symm h.1
    unfold Scheme.ct
    rw [append_fun]
    exact this
  -- An attacker of the working definitions is one of the library, with the same advantage.
  · rw [close_iff, accept_eq, accept_eq]
    exact h.2 σ M A (hasOracleCircuit hM) (hasOracleCircuit hA)

/-- Chosen-ciphertext security continues to hold when the bound is decreased. -/
theorem cca_mono {E : Scheme} {S T : Nat} (h : E.CCA T) (hS : 0 < S) (le : S ≤ T) : E.CCA S := by
  have q : (1 : ℚ) / (T : ℚ) ≤ 1 / (S : ℚ) := one_div_le_one_div_of_le (Nat.cast_pos.2 hS) (Nat.cast_le.2 le)
  have m {ι κ Q R : Type} {A : (Bits Q → Bits R) → Bits ι → Bits κ} (h : HasOracleCircuit A S) : HasOracleCircuit A T :=
    let ⟨s, hs, r⟩ := h; ⟨s, Nat.le_trans hs le, r⟩
  exact ⟨le_trans h.1 q, fun σ M A hM hA => let g := h.2 σ M A (m hM) (m hA); ⟨le_trans g.1 q, le_trans g.2 q⟩⟩

/-! ## Machines -/

/-- A finite type has a list of all its elements. -/
theorem finite (α : Type) [Fintype α] : ThreeXors.Finite α :=
  ⟨Finset.univ.toList, fun a => Finset.mem_toList.2 (Finset.mem_univ a)⟩

/-- One of Mathlib's stack machines on bit strings, as a machine of the working definitions. -/
noncomputable def machine (A : Turing.TM2ComputableAux Bool Bool) : Machine where
  K := A.tm.K
  Λ := A.tm.Λ
  σ := A.tm.σ
  Γ := A.tm.Γ
  finite := ⟨@finite _ A.tm.kFin, @finite _ A.tm.ΛFin, @finite _ A.tm.σFin⟩
  prog := A.tm.m
  main := A.tm.main
  init := A.tm.initialState
  k₀ := A.tm.k₀
  k₁ := A.tm.k₁
  inp := A.inputAlphabet.symm
  out := A.outputAlphabet.symm
  readable h := nomatch A.outputAlphabet.symm.injective h

/-- The two machines are in the same configuration after n steps. -/
theorem after_eq (A : Turing.TM2ComputableAux Bool Bool) (x : List Bool) (n : Nat) :
    (machine A).after x n =
      (Crypto.Complexity.next A.tm.m)^[n] (Turing.initList A.tm (x.map A.inputAlphabet.symm)) := by
  induction n with
  | zero =>
    refine congrArg (Turing.TM2.Cfg.mk _ _) (funext fun j => ?_)
    by_cases h : j = A.tm.k₀
    · subst h; exact (dite_eq_left rfl).trans (dite_eq_left rfl).symm
    · exact (dite_eq_right h).trans (Eq.symm (show (Turing.initList A.tm _).stk j = [] from dite_eq_right h))
  | succ n ih =>
    refine Eq.trans ?_ (Function.iterate_succ_apply' (Crypto.Complexity.next A.tm.m) n _).symm
    rw [Machine.after, ih]
    -- The two sides decide equality of stack names in different ways, which agree.
    exact congrArg (fun d => @Crypto.Complexity.next _ _ _ _ d A.tm.m _) (Subsingleton.elim _ _)

/-- An expression for a length, in the syntax of the working definitions. -/
def len : Crypto.LenExpr → Len
  | .const k => .const k
  | .var => .var
  | .add a b => .add (len a) (len b)
  | .mul a b => .mul (len a) (len b)
  | .sub a b => .sub (len a) (len b)
  | .div a k => .div (len a) k
  | .pow a k => .pow (len a) k
  | .log2 a => .log2 (len a)
  | .nextPow2 a => .pow2above (len a)

/-- It has the same value in both. -/
theorem len_eval (l : Crypto.LenExpr) (t : Nat) : l.eval t = (len l).eval t := by
  induction l <;> simp only [len, Len.eval, Crypto.LenExpr.eval, Crypto.nextPow2, Crypto.bitLen, *]

/-- A string is written as the same list of Booleans in both definitions. -/
theorem str_eq {n : Nat} (x : Bits (Fin n)) : Crypto.Complexity.bitList (Notions.toVec x) = str x := by
  refine List.ext_getElem (by simp [str, Crypto.Complexity.bitList]) fun i h h' => ?_
  have hi : i < n := by simpa [str] using h'
  simp only [Crypto.Complexity.bitList, str, List.getElem_map, List.getElem_range, List.getElem_ofFn, Notions.toVec,
    BitVec.getLsbD_ofFnLE, dite_eq_left hi]
  exact decide_eq_decide.2 Iff.rfl

/-- Polynomial running time carries over to the working definitions, with the same machine and time bound. -/
theorem polyTime {a b : Nat → Nat} {f : Notions.Algorithm a b} (h : Notions.PolyTime f) : PolyTime a b f := by
  obtain ⟨la, lb, P, c, ha, hb, -, h⟩ := h
  refine ⟨len la, len lb, machine P.machine, c,
    fun t => ⟨(congrFun ha t).trans (len_eval _ _), (congrFun hb t).trans (len_eval _ _)⟩, fun t x => ?_⟩
  -- Mathlib's machine halts in time with the right output, and the working machine is in the same configuration.
  obtain ⟨g⟩ := Crypto.Prog.solves_one_iff.1 h t x
  have e := Crypto.Complexity.iterate_next_eq_haltList _ g (Nat.le_refl _)
  have e' : (machine P.machine).after (List.replicate t true ++ false :: str x) (t ^ c + c) =
      Turing.haltList P.machine.tm ((str (f t x)).map P.machine.outputAlphabet.symm) := by
    rw [after_eq, ← str_eq x, ← str_eq (n := b t) (f t x)]; exact e
  show ((machine P.machine).after _ _).l = none ∧ ((machine P.machine).after _ _).stk _ = _
  rw [e']
  exact ⟨rfl, dite_eq_left rfl⟩

/-! ## Positions in a truth table -/

/-- The position of a string in the list of all strings of its length. Only other papers use this. -/
noncomputable def place {n : Nat} (x : Bits (Fin n)) : Fin (bits n).length :=
  ⟨(bits n).idxOf x, List.idxOf_lt_length_of_mem ((full_bits n).2 x)⟩

/-! ## Descriptions and the hint problem -/

/-- The wires of a description have the same values in both definitions. -/
theorem wire_eq {n s m : Nat} (c : Notions.Description n s m) (x : Bits (Fin n)) (i : Nat) :
    Notions.wire (fun i j a b => c.nth (Notions.row (n + s + m) i j a b)) x i = ThreeXors.wire (n + s + m) c x i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    refine (Notions.wire.eq_1 _ _ _).trans (Eq.trans ?_ (ThreeXors.wire.eq_1 _ _ _ _).symm)
    by_cases h : i < n
    · refine (dite_eq_left h).trans (Eq.symm ?_)
      exact dite_eq_left h
    · refine (dite_eq_right h).trans (Eq.trans ?_ (dite_eq_right h).symm)
      refine congrArg (fun f => Fin.foldl i f (0 : Fin 2)) (funext fun v => funext fun j => ?_)
      exact congrArg (fun w : Fin 2 => nth c (4 * ((n + s + m) * i + j) + 2 * v.val + w.val)) (ih j j.2)

/-- A solver for the hint problem (Definition 12.42) in the library's sense is one in the working definitions, of the
same size and advantage. -/
theorem hintSolved {n s Z : Nat} (h : Notions.HintSolved n s Z) : HintSolved n s Z := by
  obtain ⟨r, S, hS, h⟩ := h
  refine ⟨r, S, fun ω => hasCircuit (hS ω), fun c x => le_of_le_of_eq (h c x) ?_⟩
  -- Write the probability over a full list of the solver's coins and the inactive entries.
  have fr : Full (List.finRange (r + 1)) := ⟨List.nodup_finRange _, List.mem_finRange⟩
  refine (prob_eq (full_map (fr.pairs (((full_bits n).tuples 2).tuples n))
    (fun p => (p.1, fun q : Fin n × ZMod 2 × Fin n => p.2 q.1 q.2.1 q.2.2)) (fun p => (p.1, fun a b j => p.2 (a, b, j)))
    (fun _ => rfl) fun _ => rfl) _).trans ((prob_map _ _ _).trans (congrArg _ ?_))
  -- For fixed coins, the solver is given the same instance, bit by bit.
  funext ⟨ω, z⟩
  refine congrArg (fun y => @Eq (Fin 2) (S ω (Sum.elim c y) ()) (nth x 0)) (funext fun ⟨a, b, j⟩ => ?_)
  have lt : a.val * n + j.val < n * n := Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ a.2)
  have e : Notions.Bits.nth (Notions.Description.run (s := s) (m := n * n) c x) (a * n + j) =
      ThreeXors.wire (n + s + n * n) c x (n + s + (a * n + j)) :=
    (dite_eq_left lt).trans (wire_eq (s := s) (m := n * n) c x _)
  by_cases hb : @Eq (Fin 2) b (x a)
  · exact (ite_eq_left hb).trans (e.trans (ite_eq_left hb).symm)
  · exact (ite_eq_right hb).trans (Eq.symm (ite_eq_right hb))

end ThreeXors.Bridge
