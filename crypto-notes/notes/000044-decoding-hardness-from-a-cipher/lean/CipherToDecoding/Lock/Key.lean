import CipherToDecoding.Cipher.Circuits
import CipherToDecoding.Reduction.Setting
import Shared.Probability.Part

/-!
# The key is hard to find on the dense distribution

Lemma 10.5. A key that was found from some pairs can be tested on one more, and that would tell known pairs from uniform
ones.
-/

namespace CipherToDecoding
open Complexity

theorem Secure.hard_key (E : Secure) (I : ℕ → Type) [∀ s, Fintype (I s)] [Few I] :
    Hard fun s => ((E.instances s).prod (unif (I s → Block (E.cipher s).n))).map fun r =>
      (((E.cipher s).entries r.1.2, r.2, fun i => (E.cipher s).encrypt r.1 (r.2 i)), (E.cipher s).finalKey r.1.1) := by
  classical
  intro F hF
  obtain ⟨c, bounded⟩ := E.bounded
  have := E.poly
  have encrypt := Easy.of_circ (fun s => (bounded s).hasCirc_encryptOn) (by unfold circuitSize; feasible)
  have unschedule := Easy.of_circ (fun s => (bounded s).finalKey.2.hasCirc) (by feasible)
  have equal : Easy fun s (p : Block (E.cipher s).n × Block (E.cipher s).n) => if p.1 = p.2 then (1 : F2) else 0 :=
    .of_circ (fun s => (IsProj.id.fst.hasCirc (s := 0)).eqTest (IsProj.id.snd.hasCirc (s := 0))) (by feasible)
  have others : Easy fun s (P : Option (I s) → Block (E.cipher s).n) i => P (some i) :=
    .proj fun _ => .pi fun _ => .apply _
  -- the further pair has the index `none`
  have advantage := E.hidden (fun s => Option (I s)) _ <| equal.comp <| (Easy.id.snd.apply fun _ => none).prodMk <|
    encrypt.comp <| (unschedule.comp <| hF.comp <|
      Easy.id.fst.fst.prodMk ((others.comp Easy.id.fst.snd).prodMk (others.comp Easy.id.snd))).prodMk <|
      Easy.id.fst.fst.prodMk (Easy.id.fst.snd.apply fun _ => none)
  have luck : Negl fun s => 1 / 2 ^ (E.cipher s).n := by
    simpa only [pow_zero] using Negl.two_pow_div (f := fun _ => 0) (by simpa only [zero_add] using E.long)
  have chain {success real ideal chance : ℝ} (h : success ≤ real) (h' : ideal ≤ chance) :
      success ≤ |real - ideal| + chance := by
    linarith [le_abs_self (real - ideal)]
  refine (advantage.add luck).mono fun s => chain ?_ ?_
  · rw [Law.pr_map, Law.pr_prod, Law.pr_bind]
    refine Law.ex_mono _ fun ω => ?_
    rw [pr_law, ← pr_unif_comp (law_restrict (Ω := Block (E.cipher s).n) (Option.some_injective (I s)))]
    refine Law.pr_mono _ fun P found => ite_eq_left ?_
    dsimp only at found ⊢
    rw [found, Equiv.symm_apply_apply, Cipher.encryptOn_entries]
  · rw [Law.pr_prod]
    refine Law.ex_le_const _ fun x =>
      (isPart_update (K := fun _ : Option (I s) => Block (E.cipher s).n) none).pr_le fun C => ?_
    simp only [Function.update_self, Function.update_of_ne (Option.some_ne_none _), ite_eq_left_iff, zero_ne_one,
      imp_false, not_not]
    rw [pr_unif_eq]
    simp

end CipherToDecoding
