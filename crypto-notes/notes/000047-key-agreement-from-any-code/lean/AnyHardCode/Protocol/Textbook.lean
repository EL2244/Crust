import AnyHardCode.Basic.Circuits
import AnyHardCode.Protocol.Lengths
import AnyHardCode.Protocol.Sessions
import Shared.Complexity.Circuit.Universal
import Shared.Cryptography.Asymptotics
import Shared.Cryptography.PublicKey.Guessing
import Shared.Cryptography.PublicKey.Transcripts
import Shared.Cryptography.Strings

/-! # A bit agreement that is not broken is a key agreement in the usual sense

In the usual definition the messages have a fixed length, and Alice's key must look uniform to a circuit that reads them.
So we pad the messages. A circuit that tells the key from a uniform bit can guess it, and an eavesdropper can parse and pad
the transcript for that circuit. -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography Filter Shared

/-- The protocol `P`, with each message written by `write` and read back by `read`. -/
def recoded {M : Type} (P : BitAgreement) (write : Word → M) (read : M → Word) : Protocol Word Word M F2 where
  secretA := P.secretA
  secretB := P.secretB
  messages := P.messages
  sayA a t := write (P.sayA a (t.map read))
  sayB b t := write (P.sayB b (t.map read))
  keyA a t := P.keyA a (t.map read)
  keyB b t := P.keyB b (t.map read)

section
variable {M : Type} {P : BitAgreement} {write : Word → M} {read : M → Word} {W : ℕ}
  (back : ∀ w : Word, codeLength w ≤ W → read (write w) = w)
include back

theorem map_read : ∀ {t : List Word}, codeLength t ≤ W → (t.map write).map read = t
  | [], _ => rfl
  | w :: t, short => by
    rw [Length.cons] at short
    rw [List.map_cons, List.map_cons, back w (by omega), map_read (by omega)]

theorem recoded_history {a b : Word} :
    ∀ {i}, codeLength (P.history a b i) ≤ W → (recoded P write read).history a b i = (P.history a b i).map write
  | 0, _ => rfl
  | i + 1, short => by
    replace short : codeLength (P.history a b i) ≤ W := by rw [Protocol.history, Length.concat] at short; omega
    simp only [Protocol.history, recoded_history short, Protocol.next, List.length_map, List.map_append, List.map_singleton]
    simp only [recoded, map_read back short, apply_ite write]

/-- The sessions are the same, apart from the way the messages are written. -/
theorem recoded_outcome (sends : SendsAtMost P W) : (recoded P write read).outcome =
    (sessions P).map fun o => (fun i : Fin P.messages => write (o.1.getD i []), o.2) :=
  P.secretA.bind_congr_support fun a ha => P.secretB.map_congr_support fun b hb => by
    have short : codeLength (P.transcript a b) ≤ W := Nat.cast_le.1 (sends a ha b hb)
    have same : (recoded P write read).transcript a b = (P.transcript a b).map write := recoded_history back short
    refine Prod.ext (funext fun i => ?_) (by simp only [same]; simp only [recoded, map_read back short])
    simpa using congrArg (·.getD i (write [])) ((Protocol.ofFn_view ..).trans same)

/-- If the circuit `parse` finds the new messages in a transcript, then the new protocol is secure. -/
theorem recoded_secure [Bits M] {m s S S' : ℕ} {ε : ℝ} {parse : Str m → Fin P.messages → M} (sends : SendsAtMost P W)
    (circuit : HasCirc parse s)
    (parses : ∀ t : List Word, codeLength t ≤ W → parse (codeBits m t) = fun i => write (t.getD i.1 []))
    (size : S + 1 + s ≤ S') (pos : 0 < ε) (secure : ¬Broken P S' ε) : (recoded P write read).Secure S (ε + P.error) := by
  refine Unpredictable.looks_uniform fun guess small => ?_
  let E : Eve := fun t => .pure (guess (parse (codeBits m t)))
  have weak : E.advantage P < ε := not_le.1 fun strong => secure ⟨by omega, pos, E,
    ⟨m, fun v => .pure (guess (parse v)),
      ⟨0, Nat.zero_le _, _, ((small.comp circuit).mono size).comp_proj IsProj.id.fst, fun _ => (law_const _).symm⟩,
      fun _ => rfl⟩, strong⟩
  replace weak : ((sessions P).pr fun o => guess (parse (codeBits m o.1)) = o.2.2) - 1 / 2 < ε := weak
  rw [Protocol.session_eq_outcome, recoded_outcome back sends, ← add_assoc]
  -- Whoever guesses Alice's key also guesses Bob's, unless the two differ.
  refine le_trans ((sessions P).pr_mono_support fun o possible right => ?_)
    (((sessions P).pr_or_le _ Session.Fails).trans (add_le_add (sub_lt_iff_lt_add'.1 weak).le le_rfl))
  obtain ⟨a, ha, possible⟩ := Law.mem_support_bind.1 possible
  obtain ⟨b, hb, rfl⟩ := Law.mem_support_map.1 possible
  rw [parses _ (Nat.cast_le.1 (sends a ha b hb))]
  exact (em _).imp_left right.trans

end

/-- If a table of bits is computed from `x` in polynomial time, small circuits compute it from the code of `x`. -/
theorem exists_parser {X : Type} [Coded X] {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, Coded (ι n)] {W : ℕ → ℕ}
    (f : ∀ n, X → ι n → F2) (hf : PTime (ext enc fun _ => X) fun p => f p.1 p.2) (hι : Listed enc ι) (hW : PTime enc W) :
    ∃ s, PolyBounded s ∧ ∀ n, ∃ C : Str (W n) → ι n → F2, HasCirc C (s n) ∧
      ∀ x, codeLength x ≤ W n → C (codeBits (W n) x) = f n x := by
  let e (p : Σ n, {x : X // codeLength x ≤ W n}) : Tree := .node (enc p.1) (enc (codeBits (W p.1) p.2.1))
  have input : PTime e fun p => p.2.1 :=
    (show PTime e fun p => codeBits (W p.1) p.2.1 from (PTree.self (e := e)).snd).of_codeBits fun p => p.2.2
  obtain ⟨s, C, uniform, run⟩ := PTime.exists_uGates_on (e := enc) (X := fun n => {x : X // codeLength x ≤ W n})
    (val := fun n x => codeBits (W n) x.1) (f := fun n x => f n x.1)
    (hf.pull (e' := e) (fun p => ⟨p.1, p.2.1⟩) ((PTree.self (e := e)).fst.node input)) (.fin hW) hι
  exact ⟨s, polyBounded_of_pbound uniform.size.pbound, fun n => ⟨(C n).run,
    hasCirc_iff_gates.2 ⟨(C n).rename (fun i => (⟨i, ()⟩ : Idx (Str (W n)))) Sigma.fst, fun _ => Gates.run_rename ..⟩,
    fun x h => run n ⟨x, h⟩⟩⟩

/-- **A uniform bit agreement gives key agreement,** if its error is negligible and so is the advantage of every eavesdropper
of polynomial size. -/
theorem IsUniform.keyAgreementExists {P : ℕ → BitAgreement} (uniform : IsUniform P)
    (correct : Polynomially fun n _ ε => (P n).error ≤ ε) (secure : Polynomially fun n S ε => ¬Broken (P n) S ε) :
    KeyAgreementExists Polynomially := by
  obtain ⟨W, hW, sends⟩ : ∃ W : ℕ → ℕ, PTime enc W ∧ ∀ n, SendsAtMost (P n) (W n) :=
    uniform.short.elim fun c h => ⟨_, PTime.self.codeLength.succ.powConst c, by simpa using h⟩
  obtain ⟨ℓ, write, read, hℓ, hwrite, hread, back⟩ :=
    Recognized.exists_fixed_length (β := fun _ : ℕ => Word) (e := enc) (by ptime) hW.pbound
  replace back (n) (w : Word) (short : codeLength w ≤ W n) : (read n (write n w)).getD [] = w := by simp [back n w short]
  have messages := polyTime_iff_ptime.1 uniform.messages
  have efficient : Protocol.IsEfficient fun n => recoded (P n) (write n) fun m => (read n m).getD [] := by
    obtain ⟨b, hb, short⟩ : Bounded enc fun n => Str (ℓ n) := by ptime
    have heard : PTime (ext enc fun n => Word × List (Str (ℓ n)))
      fun p => (p.2.1, p.2.2.map fun m => (read p.1 m).getD []) := by ptime
    have party {Y : Type} [Coded Y] {f : ℕ → Word × List Word → Y} (h : Efficient f) :=
      (efficient_iff.1 h).pull (fun p : Σ n, Word × List (Str (ℓ n)) => ⟨p.1, _⟩) (ptree_ext.node heard)
    have speaks {f : ℕ → Word × List Word → Word} (h : Efficient f) :
        Efficient fun n (p : Word × List (Str (ℓ n))) => write n (f n (p.1, p.2.map fun m => (read n m).getD [])) :=
      efficient_iff.2 (hwrite.pull (fun p : Σ n, Word × List (Str (ℓ n)) => ⟨p.1, _⟩) (ptree_ext.node (party h)) :)
    exact ⟨uniform.secretA, uniform.secretB, uniform.messages,
      (polyBounded_of_pbound hb).imp fun _ le n m => (codeLength_eq m).trans_le ((short n m).trans (le n)),
      speaks uniform.sayA, speaks uniform.sayB, efficient_iff.2 (party uniform.keyA), efficient_iff.2 (party uniform.keyB)⟩
  obtain ⟨s, hs, parser⟩ := exists_parser
    (fun n (t : List Word) (i : Fin (P n).messages × Fin (ℓ n)) => write n (t.getD i.1 []) i.2) (by ptime) (by ptime) hW
  refine ⟨_, .of_protocol efficient (fun _ => le_rfl) fun c => ?_⟩
  obtain ⟨d, large⟩ := polyBounded_iff_eventually.1 (((PolyBounded.const 2).mul (PolyBounded.id.pow c)).succ.add hs)
  filter_upwards [large, correct d, secure d, eventually_gt_atTop 0] with n large correct secure pos
  obtain ⟨C, circuit, parses⟩ := parser n
  have half : (1 / (n ^ d : ℕ) + 1 / (n ^ d : ℕ) : ℝ) ≤ 1 / (n ^ c : ℕ) := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast show (1 + 1) * n ^ c ≤ 1 * n ^ d by omega
  constructor
  · rw [Protocol.error_eq_outcome, recoded_outcome (back n) (sends n)]
    exact correct.trans ((le_add_of_nonneg_left (by positivity)).trans half)
  · exact Indist.mono (recoded_secure (back n) (parse := fun v i j => C v (i, j)) (S := n ^ c) (sends n)
      ((IsProj.pi fun i => .pi fun j => .apply (i, j)).comp_circ circuit) (fun t short => by simp only [parses t short])
      (show _ ≤ n ^ d by omega) (by positivity) secure) le_rfl ((add_le_add le_rfl correct).trans half)

end AnyHardCode
