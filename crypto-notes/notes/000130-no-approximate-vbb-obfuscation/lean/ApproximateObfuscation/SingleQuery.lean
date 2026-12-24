import ApproximateObfuscation.Statements
import ApproximateObfuscation.Background.Machines
import ApproximateObfuscation.Construction.Errors
import ApproximateObfuscation.Extraction
import ApproximateObfuscation.Hiding
import Shared.Cryptography.OneWay.Flatten

/-!
# The family that answers a single query

Sections 4 and 5 prove extraction and hiding for a function whose queries and answers are tuples. All that is left is to write
these tuples as bit strings.
-/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography Function

theorem strictMono_len_query : StrictMono fun n => len (Query n) := fun m n lt => by
  have := Nat.clog_mono_right 2 lt.le
  have := Nat.mul_le_mul lt.le lt.le
  simp only [len_prod, len_fun, len_F2, Fintype.card_fin, card_idx, len_fin, mul_one]
  omega

/-- **Propositions 3.2 and 3.3.** -/
theorem singleQueryFamily : SingleQueryFamily := fun 𝒜 owf => by
  classical
  obtain ⟨rest, seed, s, R, hrest, hseed, hs, hR, hides⟩ := owf.hiding
  have keys : PSpace enc fun n => Str n × Str (rest n) := by ptime
  have hK := keys.pAdd
  obtain ⟨inputs, φ, length, hinputs, writeQuery, readQuery, -⟩ := exists_flattening (fun n => Query (n + n)) (by ptime)
  obtain ⟨outputs, ψ, -, houtputs, writeAnswer, readAnswer, -⟩ :=
    exists_flattening (fun n => Answer (n + n) (Str n × Str (rest n))) (by ptime)
  let f : CheckedFamily :=
    { rest, seed, inputs, outputs
      eval n k ρ x := ψ n ((s n k.2).function k (R n ρ) ((φ n).symm x))
      partner n k x := φ n ((s n k.2).partner ((φ n).symm x))
      errs n k x y y' := (s n k.2).Errs k ((φ n).symm x) ((ψ n).symm y) ((ψ n).symm y') }
  have rate (n) (k : f.Key n) (g) : f.errorRate k g = (s n k.2).errorRate k fun x => (ψ n).symm (g (φ n x)) :=
    (pr_unif_equiv (φ n) _).symm.trans (by simp [f, Secrets.errorRate])
  refine ⟨f, 800000000, by norm_num, ?efficient, ⟨fun n k ρ => ?zero, fun n k g g' => ?lipschitz⟩, ?hides, ?extractable⟩
  case efficient =>
    have secrets {X : ℕ → Type} [∀ n, Coded (X n)] :
        Secrets.Computed (ext enc fun n => (Str n × Str (rest n)) × X n) fun p => s p.1 p.2.1.2 :=
      hs.pull (fun p : Σ n, (Str n × Str (rest n)) × X n => ⟨p.1, p.2.1.2⟩) (PTree.self.fst.node PTree.self.snd.fst.snd)
    refine ⟨hrest.polyTime, hseed.polyTime, hinputs.polyTime, houtputs.polyTime, ?_, ?_, ?_, fun m n lt => ?_⟩
    · have := secrets (X := fun n => Str (seed n) × Str (inputs n))
      have sub (n) (a b : Str n × Str (rest n)) : a - b = a + b :=
        sub_eq_of_eq_add (LinearBits.add_add_cancel_right a b).symm
      simp only [f, Secrets.function, sub]
      efficient [writeAnswer.call, readQuery.call, hR.call₂]
    · have := secrets (X := fun n => Str (inputs n))
      dsimp only [f]
      efficient [writeQuery.call, readQuery.call, Secrets.Computed.partner]
    · have := secrets (X := fun n => Str (inputs n) × Str (outputs n) × Str (outputs n))
      dsimp only [f]
      efficient [readAnswer.call, readQuery.call, Secrets.Computed.errs]
    · exact (length m).trans_lt ((strictMono_len_query (Nat.add_lt_add lt lt)).trans_eq (length n).symm)
  case zero => exact (rate ..).trans (by simpa [f] using (s n k.2).errorRate_function k (R n ρ))
  case lipschitz =>
    rw [rate, rate, distance, ← pr_unif_equiv (φ n)]
    simpa [distance] using (s n k.2).errorRate_le k (fun x => (ψ n).symm (g (φ n x))) fun x => (ψ n).symm (g' (φ n x))
  case hides =>
    exact hides.nonadaptive (ι := fun _ => Unit) (fun n x _ => (φ n).symm x) (fun n _ y => ψ n (y ()))
      (by efficient [readQuery.call]) (by efficient [writeAnswer.call]) (by ptime) (by ptime) (default := fun _ => (0, 0, 0))
      (by ptime)
  case extractable =>
    obtain ⟨Ext, fast, finds⟩ := exists_extractor (e := ext enc fun n => Netlist (Fin (inputs n)) (Fin (outputs n)))
      (fun p x => (ψ p.1).symm (p.2.run (φ p.1 x))) (by ptime) (by ptime) (by ptime [readAnswer.call, writeQuery.call])
    refine ⟨fun n C => Ext ⟨n, C⟩, ppt_iff.2 fast, fun n k C low => finds ⟨n, C⟩ (s n k.2) k (((rate ..).ge.trans low).trans ?_)⟩
    unfold precision
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)

end ApproximateObfuscation
