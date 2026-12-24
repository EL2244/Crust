import LpnObfuscation.General.Machines
import LpnObfuscation.General.Numbers
import LpnObfuscation.General.Translate
import LpnObfuscation.ThreeXors.QuotedConstruction
import Bridges.ThreeXors.Conclusions

/-! # The encryption schemes of the general construction (Theorem 8.6 (a))

Like `Obfuscators`, this file only translates. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Bridges
open Generic (Large Setting U)
open ThreeXors (Scheme append)

theorem correctForMostKeys_of_rare {E : Scheme} {δ : ℚ}
    (h : ThreeXors.prob (ThreeXors.bits E.coins)
      (fun ρ => ∃ m r, E.dec (append ρ (E.ct m ρ r)) ≠ append (fun _ => 1) m) ≤ δ) :
    (toEncryption E).CorrectForMostKeys δ := by
  refine le_trans (Law.pr_mono (unif (Str E.coins)) fun ρ ⟨m, errs⟩ => ?_) (((describes_bits E.coins).prob_le_iff _ _).1 h)
  by_contra right
  refine errs (Law.pr_eq_zero (unif (Str E.encCoins)) fun r wrong => wrong ?_)
  have dec : E.dec (append ρ (E.ct (fun _ => m) ρ r)) = append (fun _ => 1) fun _ => m := not_not.1 fun h => right ⟨_, _, h⟩
  exact (congrArg Bridges.answer dec).trans rfl

variable {T : ℕ → ℕ}

theorem runsIn_toEncryption {E : ℕ → Scheme} (clock : Clocked T) (coins : PTime (paddedBy T) fun a => (E a).coins)
    (keyLen : PTime (paddedBy T) fun a => (E a).keyLen) (encCoins : PTime (paddedBy T) fun a => (E a).encCoins)
    (key : PTime (ext (paddedBy T) fun a => Str (E a).coins) (β := fun p => Str (E p.1).keyLen) fun p => (E p.1).key p.2)
    (enc : PTime (ext (paddedBy T) fun a => Str ((E a).keyLen + 1 + (E a).encCoins)) (β := fun p => Str (E p.1).ctLen)
      fun p => (E p.1).enc p.2)
    (dec : PTime (ext (paddedBy T) fun a => Str ((E a).coins + (E a).ctLen)) (β := fun _ => Str (1 + 1))
      fun p => (E p.1).dec p.2) :
    EncryptionRunsIn T fun a => toEncryption (E a) where
  gen :=
    have gen : PSample (paddedBy T) fun a => (toEncryption (E a)).gen :=
      ⟨_, fun a ρ => ((E a).key ρ, ρ), coins, key.pair .var, fun _ => rfl⟩
    clock.randomizedIn (gen.pull _ ptree_ext) (.const _)
  enc := by
    let e := ext (ext (paddedBy T) fun a => Str (E a).keyLen × F2) fun p => Str (E p.1).encCoins
    have input : PTime e fun p => p.1.2 := PTime.var.weaken
    have message : PTime e fun p (_ : Fin 1) => p.1.2.2 := .lam (.const _) input.snd.weaken
    have ρ : PTime e fun p => p.2 := .var
    exact clock.randomizedIn ⟨fun p => (E p.1).encCoins, fun p r => (E p.1).enc (append (append p.2.1 fun _ => p.2.2) r),
      encCoins.weaken, enc.pull (e' := e) (fun p => ⟨p.1.1, append (append p.1.2.1 fun _ => p.1.2.2) p.2⟩)
        (PTree.self.fst.fst.node (ptime_append (ptime_append input.fst message) ρ)), fun _ => rfl⟩ (by ptime)
  dec := by
    let e := ext (paddedBy T) fun a => Str (E a).coins × Str (E a).ctLen
    have input : PTime e fun p => p.2 := .var
    have output := dec.pull (e' := e) (fun p => ⟨p.1, append p.2.1 p.2.2⟩) (ptree_ext.node (ptime_append input.fst input.snd))
    exact clock.efficientIn (PTime.subst (f := fun _ y => Bridges.answer y) (.of_finite Bridges.answer) output)

/-- **Theorem 8.6 (a), against extra gates.** Parameters that are not valid are replaced by fixed ones. -/
theorem exists_schemes {G : GateSet} {κ c₀ a₀ : ℕ} {H : ℕ × ℕ × ℕ → ℕ → Prop} {P : ℕ → Parameters}
    (h : Quoted.Encrypts G (fun i : ℕ × ℕ × ℕ => Setting c₀ i.1 i.2.1 ∧ c₀ ≤ i.2.2) (fun i => [i.1, i.2.1, i.2.2]) a₀
      (fun i => U κ i.2.1 ^ 2 * i.2.2) (fun i => i.2.2) H) (affordable : Affordable κ T P) :
    ∃ E : ℕ → Scheme, (EncryptionRunsIn T fun a => toEncryption (E a)) ∧ ∀ a, (P a).Valid c₀ →
      (toEncryption (E a)).CorrectForMostKeys (1 / 2 ^ 2 ^ (P a).m) ∧
        ∀ β, H (P a).triple β → ExtraGates.CCA G (E a) (2 ^ β) ∧ ThreeXors.AgainstGates.Punctured G (E a) (2 ^ β) := by
  classical
  obtain ⟨S, key, enc, dec, good⟩ := h
  obtain ⟨P', valid, same, code⟩ : ∃ P' : ℕ → Parameters, (∀ a, (P' a).Valid c₀) ∧ (∀ a, (P a).Valid c₀ → P a = P' a) ∧
      PTime (paddedBy T) fun a => ((P' a).triple, 2 ^ (P' a).coordinates κ) := by
    obtain ⟨P₀, valid⟩ := Parameters.exists_valid c₀
    exact ⟨fun a => if (P a).Valid c₀ then P a else P₀, fun a => by dsimp only; split_ifs <;> assumption,
      fun a h => (ite_eq_left h).symm, (PTime.ite (pdec_valid (c₀ := c₀) affordable.code.fst) affordable.code (.const _)).congr
        fun a => apply_ite (fun P : Parameters => (P.triple, 2 ^ P.coordinates κ)) ..⟩
  let index (a : ℕ) := (P' a).triple
  refine ⟨fun a => S (index a), ?_, fun a h => ?_⟩
  · have args := code.fst.fst.cons (code.fst.snd.fst.cons (code.fst.snd.snd.cons .nil))
    have length {f : Scheme → ℕ} (hf : ∀ E : Scheme, f E ∈ [E.coins, E.keyLen, E.encCoins, E.ctLen]) :
        PTime (paddedBy T) fun a => f (S (index a)) :=
      (code.snd.two_pow_mul a₀).congr fun a => (good (index a) (valid a)).1 _ (hf _)
    have keyLen := length (f := Scheme.keyLen) (by simp)
    have ctLen := length (f := Scheme.ctLen) (by simp)
    have key := ptime_runs_on key index valid args code.snd.pbound keyLen
    have enc := ptime_runs_on enc index valid args code.snd.pbound ctLen
    have dec := ptime_runs_on dec index valid args code.snd.pbound (.const (1 + 1))
    exact runsIn_toEncryption (E := fun a => S (index a)) (clocked_of_constructible affordable.constructible)
      (length (f := Scheme.coins) (by simp)) keyLen (length (f := Scheme.encCoins) (by simp)) key enc dec
  · obtain ⟨-, correct, secure⟩ := good (index a) (valid a)
    rw [same a h, ← Quoted.inv_eq]
    exact ⟨correctForMostKeys_of_rare correct, secure⟩

end LpnObfuscation
