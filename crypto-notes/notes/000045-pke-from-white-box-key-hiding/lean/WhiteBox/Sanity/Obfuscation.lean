import WhiteBox.Background.Settings
import WhiteBox.Sanity.Breakable
import WhiteBox.Separation.Break
import WhiteBox.Separation.Machines
import WhiteBox.Separation.Oracle
import WhiteBox.Separation.PublicKeys.Circuit

/-!
# The games of Section 8 can be won

This tests `ObfuscationOracle.Withstands`. If the second oracle simply gives the answer away, then a polynomial-query
adversary always wins. So Theorem 8.2(a) says something about its oracle `Break`.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography Separation

/-- With an oracle for preimages, one adversary always inverts `f`. -/
theorem one_way_function_can_be_broken (Γ : ObfuscationOracle) :
    ∃ (B : Oracle) (A : QueryAdversary (ℕ × BitString) BitString),
      ∀ t, (Γ.inversion t fun y => A.result (Γ.oracle.join B) (t, y)) = 1 := by
  let inverse : Answers := Function.invFun fun x => Query.f (Γ.ask (.f x))
  obtain ⟨A, result⟩ := ((Sample.pure (time_readAnswer (e := enc) inverse (fun x : ℕ × BitString => .f x.2)
    fun x => x.2.length)).mono (Power.le_join_right (O := Γ.oracle))).exists_queryAdversary
  refine ⟨bitOracle inverse, A, fun t => (Law.ex_congr _ fun x => ?_).trans (Law.ex_const _ 1)⟩
  have preimage : Γ.ask (.f (inverse (.f (Γ.ask (.f x))))) = Γ.ask (.f x) :=
    Query.f.inj (Function.invFun_eq (f := fun x => Query.f (Γ.ask (.f x))) ⟨x, rfl⟩)
  have short : (inverse (.f (Γ.ask (.f x)))).length ≤ (Γ.ask (.f x)).length := by
    have := congrArg List.length preimage
    rw [Γ.length_f] at this
    omega
  simp [result, Law.pr_pure, List.take_of_length_le short, preimage]

/-- If different circuits have different obfuscations, then one adversary always wins the indistinguishability game. Its
circuits are one NAND gate with the arguments in either order, and its oracle recognizes obfuscations of the second. -/
theorem obfuscation_can_be_broken (Γ : ObfuscationOracle)
    (distinct : ∀ C C' r r', Γ.ask (.obf C r) = Γ.ask (.obf C' r') → C = C') :
    ∃ (B : Oracle) (choose : QueryAdversary ℕ (OracleCircuit × OracleCircuit × BitString))
      (guess : QueryAdversary (ℕ × BitString × BitString) Bool), ∀ t,
        Γ.payoff t (choose.result (Γ.oracle.join B) t)
          (fun state h => guess.result (Γ.oracle.join B) (t, state, h)) = 1 := by
  classical
  let C₀ : OracleCircuit := ⟨2, [.nand 0 1], [2]⟩
  let C₁ : OracleCircuit := ⟨2, [.nand 1 0], [2]⟩
  let B : Oracle := fun h => ∃ r, h = Γ.ask (.obf (encode C₁) r)
  have circuits := Lockbox.recognized_circuit (e := (enc : Unit → Tree))
  obtain ⟨choose, chooses⟩ := (Sample.pure (e := (enc : ℕ → Tree)) (π := .of (Γ.oracle.join B))
    (.of_ptime (.const (C₀, C₁, ([] : BitString))))).exists_queryAdversary (circuits.prod (circuits.prod (by ptime)))
  obtain ⟨guess, guesses⟩ := ((Sample.pure (Time.ask (e := enc) B (z := fun x : ℕ × BitString × BitString => x.2.2)
    (by ptime))).mono (Power.le_join_right (O := Γ.oracle))).exists_queryAdversary
  have equivalent : codeLength C₀ = codeLength C₁ ∧ C₀.run Γ.ask = C₁.run Γ.ask :=
    ⟨rfl, funext fun x => by simp only [C₀, C₁, OracleCircuit.run, List.foldl, OracleGate.value, Bool.and_comm]⟩
  have tells (β : Bool) (r : BitString) : B (Γ.ask (.obf (encode (if β then C₁ else C₀)) r)) = β := by
    cases β
    · exact decide_eq_false fun ⟨_, same⟩ => by simpa [C₀, C₁] using encode_injective (distinct _ _ _ _ same)
    · exact decide_eq_true ⟨r, rfl⟩
  exact ⟨B, choose, guess, fun t => by
    simp only [ObfuscationOracle.payoff, chooses, guesses, Law.ex_pure, ite_eq_left equivalent, tells, ite_true, Law.ex_const]⟩

/-- The obfuscator that proves Theorem 8.2 meets that condition, since it encrypts the circuit. -/
theorem obfuscations_are_distinct (H : Point → Bool) (C C' r r' : BitString)
    (same : (obfuscationOracle H).ask (.obf C r) = (obfuscationOracle H).ask (.obf C' r')) : C = C' := by
  simp only [obfuscationOracle, gamma_eq, answersOf_obf] at same
  rw [← dec_obf H C r, same, dec_obf]

/-- The helper has designs to work on, since every efficient generator has one. -/
theorem Break.nonempty_design : Nonempty Break.Design :=
  let ⟨p, _, _, _, efficient⟩ := unbreakability_is_not_automatic
  let h := (efficient (.oracles (obfuscationOracle fun _ => false).oracle fun _ => false)).1
  let ⟨pub, rounds, inverse, program, degree, fits, cheap, _⟩ := Break.exists_design h (m := fun _ => 0) (.const 0)
  ⟨⟨p, _, _, _, pub, rounds, inverse, program, degree, h.params, h.sizes, fits, cheap⟩⟩

end WhiteBox
