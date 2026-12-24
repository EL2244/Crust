import Shared.Cryptography.Pseudorandom.Functions
import Shared.Cryptography.PublicKey.Conversions
import Shared.Cryptography.PublicKey.Obfuscation

/-!
# Encryption from obfuscation (Sahai and Waters)

The public key is an obfuscation of `r ↦ F k (G r)`. The sender picks `r`, sends `G r`, and runs the program to obtain the
session key. In the proof, `G r` becomes a uniform string `t`. The program then almost surely never needs the value of
`F k` at `t`, so its key can be punctured there.
-/

noncomputable section
namespace Cryptography
open Complexity Filter Shared

section
variable {K K' X T Y P : Type} [Finite K] [Nonempty K] [Bits X] [Finite X] [Nonempty X] [Bits Y]
  (O : ProgramObfuscator X Y P) (G : X → T) (F : Puncturable K K' T Y) (C : K → Netlist (Idx X) (Idx Y))

/-- `C k` is the circuit for `r ↦ F k (G r)`. -/
def sahaiWaters : KEM P K T Y where
  gen := (unif K).bind fun k => (O.obf (C k)).map fun p => (p, k)
  encaps p := law fun r => (G r, O.eval p r)
  decaps k t := some (F.eval k t)

variable {O G F C} {s t c S : ℕ} {ε : ℝ} (hC : ∀ k, (C k).1 ≤ s ∧ Implements (C k) fun r => F.eval k (G r))
include hC

theorem sahaiWaters_error (correct : O.Correct s ε) : (sahaiWaters O G F C).error ≤ ε :=
  (unif K).ex_le_const fun k => le_trans
    ((O.obf (C k)).ex_le_add_pr (bad := fun p => O.eval p ≠ fun r => F.eval k (G r)) le_rfl (fun _ => Law.pr_le_one _ _)
      fun _ good => ((unif X).pr_eq_zero fun r wrong => wrong (congrArg some (congrFun (not_not.1 good) r).symm)).le)
    ((zero_add _).trans_le (correct _ _ (hC k).1 (hC k).2))

theorem sahaiWaters_secure [Bits K'] [Bits T] [Finite T] [Nonempty T] [Finite Y] [Nonempty Y] [Bits P]
    (correct : O.Correct s ε) (hides : O.Hides s S ε) (cost : O.HasCost s t) (hF : ∀ k, HasCirc (F.eval k) c)
    (punctured : HasCirc (fun p : K' × X => F.evalPunctured p.1 (G p.2)) s) (generator : Pseudorandom (law G) (S + c) ε)
    (sparse : (unif T).pr (∃ r, G r = ·) ≤ ε) (secure : F.Secure (S + t) ε) : (sahaiWaters O G F C).CPA S (14 * ε) := by
  let keys := (sahaiWaters O G F C).gen
  let program (k' : K') : Law P := O.ofFunction fun r => F.evalPunctured k' (G r)
  -- The sender's key is the receiver's.
  have agree : (sahaiWaters O G F C).session ≈[S, ε] keys.bind fun k => (law G).map fun t => ((k.1, t), F.eval k.2 t) :=
    ((close_map_map (keys.prod (unif X)) (fun ω => ((ω.1.1, G ω.2), O.eval ω.1.1 ω.2))
      fun ω => ((ω.1.1, G ω.2), F.eval ω.1.2 (G ω.2))).mono <| le_trans
        (Law.pr_mono _ (E' := fun ω : (P × K) × X => some (F.eval ω.1.2 (G ω.2)) ≠ some (O.eval ω.1.1 ω.2))
          fun _ ne eq => ne (by rw [Option.some.inj eq])) (sahaiWaters_error hC correct)).indist
  -- The ciphertext becomes uniform.
  have uniform : (keys.bind fun k => (law G).map fun t => ((k.1, t), F.eval k.2 t)) ≈[S, ε]
      (unif T).bind fun t => keys.map fun k => ((k.1, t), F.eval k.2 t) :=
    (Indist.bind keys fun k => Indist.map generator (f := fun t => ((k.1, t), F.eval k.2 t))
      ((((IsProj.const k.1).prodMk IsProj.id).hasCirc (s := 0)).prodMk (hF k.2)) (by omega)).trans
        (.of_eq (keys.bind_comm (unif T) fun k t => .pure ((k.1, t), F.eval k.2 t))) |>.mono le_rfl (add_zero ε).le
  -- The key inside the program is punctured.
  have puncture : ((unif T).bind fun t => keys.map fun k => ((k.1, t), F.eval k.2 t)) ≈[S, ε + (unif T).pr (∃ r, G r = ·)]
      (unif T).bind fun t => (unif K).bind fun k => (program (F.puncture k t)).map fun p => ((p, t), F.eval k t) := by
    refine Indist.bind_bad _ (Indist.nonneg generator) fun t outside => ?_
    simp only [keys, sahaiWaters, Law.bind_map]
    refine Indist.bind (unif K) fun k => ?_
    have same : (fun r => F.evalPunctured (F.puncture k t) (G r)) = fun r => F.eval k (G r) :=
      funext fun r => F.correct k t (G r) fun eq => outside ⟨r, eq⟩
    simp only [program, same]
    exact (hides.ofFunction (hC k).1 (hC k).2).map_proj (f := fun p => ((p, t), F.eval k t)) (by fun_prop)
  -- The session key becomes uniform.
  have replace : ((unif T).bind fun t => (unif K).bind fun k => (program (F.puncture k t)).map fun p =>
      ((p, t), F.eval k t)) ≈[S, ε + ε + ε] ((unif T).bind fun t => (unif K).bind fun k =>
        (program (F.puncture k t)).map fun p => (p, t)).prod (unif Y) := by
    refine (Indist.bind (unif T) fun t => (hides.replace cost (G := fun (h : K' × Y) r => F.evalPunctured h.1 (G r))
      (punctured.comp_proj (IsProj.id.fst.fst.prodMk IsProj.id.snd)) (secure t)).map_proj
        (f := fun v => ((v.2, t), v.1.2)) (by fun_prop)).trans (.of_eq ?_) |>.mono le_rfl (add_zero _).le
    exact (unif T).bind_congr fun t => (unif K).bind_congr fun k =>
      (unif Y).bind_comm (program (F.puncture k t)) fun y p => .pure ((p, t), y)
  exact (((agree.trans uniform).trans puncture).trans replace).pseudorandomGiven.mono le_rfl (by linarith)

end

/-- **Obfuscation and a pseudorandom generator give public-key encryption.** -/
theorem ObfuscationExists.encryptionExists {L : Level} [L.IsStandard] (h : ObfuscationExists L)
    (prg : GeneratorExists L) : EncryptionExists L := by
  obtain ⟨_, F, hp, hF, secure, -⟩ := prg.puncturable_on (fun n => Str n × Str n) fun _ => F2
  obtain ⟨G, hG, generator⟩ := prg
  have hp := hp.ptime
  obtain ⟨c, hc, evalCirc⟩ := hF.eval.polySize
  obtain ⟨s, C, hs, hC, implements⟩ := Efficient.exists_netlist (F := fun n k r => (F n).eval k (G n r))
    (by efficient [hF.eval.call₂, hG.call])
  obtain ⟨s', hs', punctured⟩ := Efficient.polySize (f := fun n (p : _ × Str n) => (F n).evalPunctured p.1 (G n p.2))
    (by efficient [hF.evalPunctured.call₂, hG.call])
  obtain ⟨p, O, hp, hO, obfuscator⟩ := h.programs Str (fun _ => F2) (hs.add hs')
  obtain ⟨t, ht, cost⟩ := hO.hasCost (hs.add hs')
  have sparse : L fun n _ ε => (unif (Str n × Str n)).pr (∃ r, G n r = ·) ≤ ε :=
    Level.of_le_inv_two_pow <| .of_forall fun n => (Law.pr_exists_le_card_mul_const _ fun r =>
      ((Law.pr_congr _ fun _ => eq_comm).trans (pr_unif_eq (G n r))).le).trans (by simp)
  refine .of_kem (E := fun n => sahaiWaters (O n) (G n) (F n) (C n)) ?_ (Level.of_reduces
    (Level.and (Level.and obfuscator generator (by monotonic) (by monotonic))
      (Level.and sparse secure (by monotonic) (by monotonic)) (by monotonic) (by monotonic)) ?_)
  · constructor <;> dsimp only [sahaiWaters] <;> efficient [hO.obf.call, hO.eval.call₂, hC.call, hG.call, hF.eval.call₂]
  refine .linear (by monotonic) (by monotonic) (.const 1) (hc.add ht) (.const 14) <|
    .of_forall fun n S ε pos ⟨⟨⟨correct, hides⟩, generator⟩, sparse, secure⟩ => ?_
  have circuits k := (implements n k).imp_left (Nat.le_add_right_of_le (k := s' n))
  exact ⟨(sahaiWaters_error circuits correct).trans (by push_cast; linarith),
    sahaiWaters_secure circuits correct (hides.mono (by omega) le_rfl) (cost n)
      (fun k => (evalCirc n).comp_proj ((IsProj.const k).prodMk IsProj.id)) ((punctured n).mono (Nat.le_add_left ..))
      (generator.mono (by omega) le_rfl) sparse (secure.mono (by omega) le_rfl)⟩

end Cryptography
