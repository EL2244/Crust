import Games.N000006.Ordinary
import Games.N000008.Deployed
import Games.VCVio.N000006
import Games.VCVio.N000008
/-! Notes 000006 and 000008 in VCVio's terms: hashes, some of them fixed, and an ideal cipher. -/
open OracleComp OracleSpec Sylvanite Faest References.Oracle
namespace Games.VCVio

namespace N000006
open Games.N000006
variable (C : Ctx) (det : Bool) (random : Tag → Bool) (H : Query → C.Ans)

/-- FAEST′ where the hashes that `random` does not select are the function `H`. -/
noncomputable def partlyAlg : Alg C where
  keygen := (faestAlg' C det).keygen
  sign pk k m := ofDice (Binding.partly random H (toDice ((faestAlg' C det).sign pk k m)))
  verify pk m s := ofDice (Binding.partly random H (toDice ((faestAlg' C det).verify pk m s)))

/-- A forger of the note, which computes those hashes itself. -/
def partlyForger (B : C.WForger) (pk : PK C.P) : OracleComp (unifSpec + Hash C + (Bits →ₒ Option Bits)) (Bits × Option Bits) :=
  ofForger ((forth C B pk).lift (S := Std C) (S' := Std C) fun
    | .inl q => if random q.tag then Prog.ask (S := Std C) (.inl q) else .pure (H q)
    | .inr m => Prog.ask (S := Std C) (.inr m))

/-- The textbook game in which the chains from ordinary unforgeability end is VCVio's experiment, existential or strong. -/
theorem ordinary (B : C.WForger) :
    (probROM (Binding.partly random H (Checks.cmaGame C false det B)) : ℝ) =
      (SignatureAlg.unforgeableAdv.advantage (sigAlg := partlyAlg C det random H) (model C) ⟨partlyForger C random H B⟩).toReal ∧
    (probROM (Binding.partly random H (Checks.cmaGame C true det B)) : ℝ) =
      (SignatureAlg.strongUnforgeableAdv.advantage (sigAlg := partlyAlg C det random H) (model C) ⟨partlyForger C random H B⟩).toReal := by
  have part {α} (oa : OracleComp (unifSpec + Hash C) α) :
      comp fair (ofDice (Binding.partly random H (toDice oa))) = (comp fair oa).subst (chosen random H) := by
    rw [comp_ofDice, Binding.partly]; erw [dice_lift, dice_toDice]; congr; funext q; unfold chosen; split <;> rfl
  have sub {α} {c c' : Comp Query (fun _ => C.Ans) α} (h : Same c c') : Same (c.subst (chosen random H)) (c'.subst (chosen random H)) :=
    fun _ _ _ => by rw [run_subst, run_subst, h]
  have same : (scheme fair (partlyAlg C det random H)).Same ((scheme' C det).subst (chosen random H)) :=
    ⟨(same' C det).keygen.trans (.refl _), fun pk k m => Same.trans (fun _ _ _ => congrArg (Comp.run _ · _) (part _)) (sub ((same' C det).sign pk k m)),
      fun pk m s => Same.trans (fun _ _ _ => congrArg (Comp.run _ · _) (part _)) (sub ((same' C det).verify pk m s))⟩
  have forger : (fun pk => dice (forger (partlyForger C random H B pk))) = fun pk => (dice (forth C B pk)).subst (withSigner _ _ (chosen random H)) := by
    funext pk; rw [partlyForger, forger_ofForger]; erw [dice_lift]; congr; funext q
    rcases q with q | m
    · simp only [withSigner, chosen]; split <;> rfl
    · rfl
  rw [euf_rom same, suf_rom same, forger, partly_eq, partly_eq, ← back_forth C B, cma_eq, cma_eq, back_forth, if_pos rfl, if_neg Bool.false_ne_true, Scheme.suf]
  exact ⟨congrArg (fun c => (rom _ c true).toReal) (Scheme.forge_subst ..),
    congrArg (fun c => (rom _ c true).toReal) (Scheme.forge_subst ..)⟩

end N000006

namespace N000008
open Selection Games.N000008
variable (G : Protocol) (A : G.S.PK → Prog (Std G) (Bits × G.S.Signature))

/-- A forger that calls all functions, with the other functions given. -/
def given (o : G.S.Others) : (ownerAlg G o).unforgeableAdv := ⟨fun pk =>
  ofForger ((A pk).lift (S := Std G) (S' := ⟨_, SumR (Hashes G.S).R fun _ : Bits => G.S.Signature⟩) fun
    | .inl (.other q) => .pure (o q)
    | .inl (.g j x) => .query (.inl (.inl (j, x))) .pure
    | .inl (.last ι μ c) => .query (.inl (.inr (ι, μ, c))) .pure
    | .inr m => .query (.inr m) .pure)⟩

/-- The game over an ideal cipher is the mean of VCVio's advantage over a uniform family of permutations. -/
theorem cipherGame_mean {κ n} (fns : Selection.Cipher κ n → G.S.Others) : cipherGame G A fns true =
    Ex (idealCipher (BitVec κ) (BitVec n)) fun π => (given G A (fns (ofPerms π))).advantage (model G.S) := by
  rw [cipherGame, PMF.bind_apply]
  refine tsum_congr fun π => congrArg _ ?_
  beta_reduce
  rw [euf_rom (same G _), Scheme.euf, Scheme.forge_subst]
  simp only [given, forger_ofForger]
  congr; funext pk; erw [dice_lift]; congr; funext q
  rcases q with (_ | _ | _) | _ <;> rfl

end N000008
end Games.VCVio
