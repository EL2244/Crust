import PathHiding.Netlists
import Shared.Complexity.PolyTime.Bits.Renaming
import Shared.Complexity.PolyTime.Calculus.Strings
import Shared.Cryptography.Efficient
import Shared.Cryptography.Monotonic
import Shared.Cryptography.Pseudorandom.OracleCircuits
import Shared.Cryptography.Spaces

/-!
# A scheme that depends on a random setup

Key generation draws the coins `w` of the setup and adds them to both keys. An attacker against the resulting scheme, with
`w` wired in, is an attacker against the scheme for `w`. Keys and ciphertexts are also written as strings of fixed lengths.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography

section OneLength
variable {r n b c : ℕ} {p : Str r → ℕ} {PK : Str r → Type} {C : Type} (E : ∀ w, Encryption (PK w) (Str n) F2 C)
  (key : ∀ w, PK w ≃ Str (p w)) (text : C ≃ Str c)

def withSetup (b : ℕ) : Encryption (Str (r + b)) (Str (r + n)) F2 (Str c) where
  gen := (unif (Str r)).bind fun w => (E w).gen.map fun k => (Fin.append w (resize _ b (key w k.1)), Fin.append w k.2)
  enc pk m := ((E (left pk)).enc ((key _).symm (resize b _ (right pk))) m).map text
  dec sk y := (E (left sk)).dec (right sk) (text.symm y)

variable {E key text} (short : ∀ w, p w ≤ b)
include short

theorem withSetup_enc (w : Str r) (pk : PK w) (m : F2) :
    (withSetup E key text b).enc (Fin.append w (resize _ b (key w pk))) m = ((E w).enc pk m).map text := by
  have same (w' v) (hw : w' = w) (hv : v = resize _ b (key w pk)) :
      (E w').enc ((key w').symm (resize b _ v)) m = (E w).enc pk m := by
    subst hw hv
    rw [resize_resize (short _), Equiv.symm_apply_apply]
  exact congrArg (Law.map · text) (same _ _ (left_append ..) (right_append ..))

omit short in
theorem withSetup_dec (w : Str r) (sk : Str n) :
    (withSetup E key text b).dec (Fin.append w sk) = fun y => (E w).dec sk (text.symm y) :=
  congrArg₂ (fun w sk y => (E w).dec sk (text.symm y)) (left_append w sk) (right_append w sk)

variable {bad : Str r → Prop} {S : ℕ} {ε : ℝ}

theorem withSetup_correct (nonneg : 0 ≤ ε) (h : ∀ w, ¬bad w → (E w).CorrectForMostKeys ε) :
    (withSetup E key text b).CorrectForMostKeys (ε + (unif _).pr bad) := by
  refine (unif (Str r)).ex_le_add_pr nonneg (fun w => ((E w).gen.map _).pr_le_one _) fun w good =>
    le_trans (le_of_eq ((E w).gen.pr_congr fun k => ?_)) (h w good)
  simp only [Encryption.error, withSetup_enc short, withSetup_dec, Law.pr_map, Equiv.symm_apply_apply]

theorem withSetup_cca [∀ w, Bits (PK w)] [Bits C] (hkey : ∀ w, IsProj (key w)) (htext : IsRenaming text) (nonneg : 0 ≤ ε)
    (h : ∀ w, ¬bad w → (E w).CCA (3 * S) ε) : (withSetup E key text b).CCA S (ε + (unif _).pr bad) := by
  intro σ choose guess hchoose hguess
  have translate {X X' Y : Type} [Bits X] [Bits X'] [Bits Y] {A : (Str c → Option F2) → X → Y} {f : X' → X}
      (hA : HasOracleCirc A S) (hf : IsProj f) :
      HasOracleCirc (fun (O : C → Option F2) x => A (fun y => O (text.symm y)) (f x)) (3 * S) :=
    ((hA.subst (sim := fun (O : C → Option F2) (_ : Unit) y => O (text.symm y))
      (HasOracleCirc.query.comp ((htext.proj_symm.comp IsProj.id.snd).hasCirc (s := 0)).hasOracleCirc)).comp
        (((IsProj.const ()).prodMk hf).hasCirc (s := 0)).hasOracleCirc).mono (by rw [len_option, len_F2]; omega)
  have game (β : F2) : (withSetup E key text b).ccaGame choose guess β = (unif (Str r)).bind fun w =>
      (E w).ccaGame (fun O pk => choose (fun y => O (text.symm y)) (Fin.append w (resize _ b (key w pk))))
        (fun O q => guess (fun y => O (text.symm y)) (q.1, text q.2)) β := by
    have gen : (withSetup E key text b).gen = (unif (Str r)).bind fun w =>
        (E w).gen.map fun k => (Fin.append w (resize _ b (key w k.1)), Fin.append w k.2) := rfl
    simp only [Encryption.ccaGame, gen, Law.bind_bind, Law.map_bind, withSetup_enc short, withSetup_dec, Law.map_map,
      Equiv.symm_apply_eq]
    all_goals congr!
  rw [game, game]
  exact ((unif (Str r)).abs_ex_sub_le fun _ => le_rfl).trans <| (unif (Str r)).ex_le_add_pr nonneg
    (fun w => abs_sub_le_of_nonneg_of_le (Law.pr_nonneg ..) (Law.pr_le_one ..) (Law.pr_nonneg ..) (Law.pr_le_one ..))
    fun w good => h w good σ _ _
      (translate hchoose ((IsProj.const w).append (isProj_resize.comp (hkey w))))
      (translate hguess (IsProj.id.fst.prodMk (htext.proj.comp IsProj.id.snd)))

end OneLength

variable {r : ℕ → ℕ} {PK : (Σ n, Str (r n)) → Type} {C : ℕ → Type} [∀ a, Bits (PK a)] [∀ a, Coded (PK a)]
  [∀ a, Coded (Idx (PK a))] [∀ a, AddCommGroup (PK a)] [∀ a, LinearBits (PK a)] [∀ n, Bits (C n)] [∀ n, Coded (C n)]
  [∀ n, Coded (Idx (C n))] [∀ n, AddCommGroup (C n)] [∀ n, LinearBits (C n)]

/-- It is enough to have an efficient scheme for each outcome of a setup, if almost all of these are correct and secure. -/
theorem ccaEncryptionExists_of_setup {L : Level} [L.IsStandard] (E : ∀ a, Encryption (PK a) (Str a.1) F2 (C a.1))
    (hr : PTime enc r) (keys : PSpace (ext enc fun n => Str (r n)) PK) (texts : PSpace enc C)
    (gen : PSample (ext enc fun n => Str (r n)) fun a => (E a).gen)
    (encrypt : PSample (ext (ext enc fun n => Str (r n)) fun a => PK a × F2) fun p => (E p.1).enc p.2.1 p.2.2)
    (decrypt : PTime (ext (ext enc fun n => Str (r n)) fun a => Str a.1 × C a.1) fun p => (E p.1).dec p.2.1 p.2.2)
    (good : L fun n S ε => ((unif (Str (r n))).pr fun w => ¬((E ⟨n, w⟩).CorrectForMostKeys ε ∧ (E ⟨n, w⟩).CCA S ε)) ≤ ε) :
    CCAEncryptionExists L := by
  obtain ⟨p, key, hp, hkey⟩ := keys.exists_rename
  obtain ⟨c, text, hc, htext⟩ := texts.exists_rename
  obtain ⟨b₀, hb₀, le₀⟩ := hp.pbound.exists_forall_le (by ptime)
  obtain ⟨b, hb, le⟩ := hb₀.exists_ptime
  have short (n) (w : Str (r n)) : p ⟨n, w⟩ ≤ b n := (le₀ _).trans (le n)
  refine ⟨_, _, c, fun n => withSetup (fun w => E ⟨n, w⟩) (fun w => key ⟨n, w⟩) (text n) (b n), ?_, ?_⟩
  · have : PTime enc fun n : ℕ => n := .self
    obtain ⟨-, fwd, bwd⟩ := hkey
    obtain ⟨-, fwd', bwd'⟩ := htext
    refine ⟨samplable_iff.2 ?_, ppt_iff.2 ?_, efficient_iff.2 ?_⟩ <;> simp only [withSetup, Function.uncurry] <;> ptime
  · refine Level.of_reduces good (.linear (fun _ _ _ _ _ h hS hε => (Law.pr_mono _ fun _ bad good =>
      bad ⟨good.1.mono hε, good.2.mono hS hε⟩).trans (h.trans hε)) (by monotonic) (.const 3) (.const 0) (.const 2)
      (.of_forall fun n S ε pos rare => ?_))
    have total := (add_le_add (le_refl ε) rare).trans_eq (show ε + ε = (2 : ℕ) * ε by push_cast; ring)
    exact ⟨(withSetup_correct (short n) pos.le fun _ h => (not_not.1 h).1).mono total,
      (withSetup_cca (short n) (fun w => (hkey.isRenaming _).proj) (htext.isRenaming n) pos.le
        fun _ h => (not_not.1 h).2).mono le_rfl total⟩

end PathHiding
