import PathHiding.FunctionalEncryption.FromObfuscation.Security
import PathHiding.Netlists
import Shared.Complexity.PolyTime.Bits.Renaming
import Shared.Cryptography.Pseudorandom.Functions

/-!
# Obfuscation and a generator give functional encryption

This known implication is not in the paper. It shows that the hypothesis of Corollary 1.2, as we have defined it, follows
from standard assumptions.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography Filter Shared FunctionalEncryption OneTime

namespace FunctionalEncryption
variable {τ q : ℕ} {ε : ℝ} {MK FK C C' : Type} {F : FunctionalEncryption τ MK FK C} {φ : C ≃ C'}

/-- The same scheme with its ciphertexts written in another way. -/
def rename (F : FunctionalEncryption τ MK FK C) (φ : C ≃ C') : FunctionalEncryption τ MK FK C' :=
  ⟨F.setup, F.keyGen, fun k x => (F.enc k x).map φ, fun fk c => F.dec fk (φ.symm c)⟩

theorem Correct.rename (h : F.Correct) : (F.rename φ).Correct := fun k hk f x fk issued _ encrypted => by
  obtain ⟨c, hc, rfl⟩ := Law.mem_support_map.1 encrypted
  exact (congrArg (F.dec fk) (φ.symm_apply_apply c)).trans (h k hk f x fk issued c hc)

theorem Secure.rename [Bits FK] [Bits C] [Bits C'] (h : F.Secure q ε) (wires : IsProj φ) : (F.rename φ).Secure q ε := by
  intro m hm n hn f x x' same
  simp only [view, FunctionalEncryption.rename, Law.pi_map]
  exact (h m hm n hn f x x' same).map_proj
    (IsProj.id.fst.prodMk (.pi fun j => wires.comp ((IsProj.apply j).comp IsProj.id.snd)))

end FunctionalEncryption

theorem functionalEncryptionExists_of_obfuscation {L : Level} [L.IsStandard] (obfuscation : PerfectObfuscationExists L)
    (generator : GeneratorExists L) : FunctionalEncryptionExists L := by
  obtain ⟨a, F, ha, hF, function, -⟩ := generator.puncturable_on Str Key
  obtain ⟨G, hG, generator⟩ := generator
  replace ha := ha.ptime
  have circuits : Bounded Coded.enc fun τ => Gates (Fin τ) Unit τ := Padding.bounded_gates (by ptime) (.const _) .self
  -- The programs and the reductions have polynomial size.
  obtain ⟨s, C, hs, hC, implements⟩ := Efficient.exists_netlist
    (F := fun τ (p : Str τ × Gates (Fin τ) Unit τ) => program (G τ) (F τ) p.1 p.2)
    (by unfold program evaluate verifier; efficient [hF.eval.call₂, hG.call])
  obtain ⟨u, hu, punctured⟩ := PTime.hasCirc (e := ext Coded.enc fun τ => Str τ × Gates (Fin τ) Unit τ)
    (f := fun p (v : _ × _) => puncturedProgram (G p.1) (F p.1) p.2.1 p.2.2 v.1 v.2)
    (by unfold puncturedProgram evaluate verifier; ptime [hF.evalPunctured.call₂, hG.call]) (by ptime) (by ptime)
  obtain ⟨s', hs', le⟩ := hu.exists_forall_le (by ptime)
  obtain ⟨c, hc, others⟩ := Efficient.polySize
    (f := fun τ (p : Str (a τ) × Str τ × Str τ) => sealed ((F τ).evalPunctured p.1 p.2.1) p.2.2)
    (by unfold sealed; efficient [hF.evalPunctured.call₂])
  obtain ⟨c', hc', challenge⟩ := Efficient.polySize (f := fun τ (p : Key τ × Str τ) => (verifier (G τ) p.1, sealed p.1 p.2))
    (by unfold verifier sealed; efficient [hG.call])
  -- The obfuscator is chosen for programs of that size.
  replace hs := hs.add (polyBounded_of_pbound hs')
  obtain ⟨b, O, hb, hO, correct, hides⟩ := obfuscation.programs Ciphertext (fun _ => F2) hs
  obtain ⟨t, ht, cost⟩ := hO.hasCost hs
  obtain ⟨w, φ, -, hφ⟩ := PSpace.exists_rename (e := Coded.enc) (Y := Ciphertext) (by ptime)
  have fits τ p := (implements τ p).imp_left (Nat.le_add_right_of_le (k := s' τ))
  refine ⟨fun τ => τ, b, w, fun τ => (ofObfuscator (O τ) (F τ) (C τ)).rename (φ τ), ?_, ?_, ?_, ?_,
    fun τ => (ofObfuscator_correct (fits τ) (correct τ)).rename, ?secure⟩
  case secure =>
    have long : L fun τ _ ε => (1 / 2 ^ τ : ℝ) ≤ ε := Level.of_le_inv_two_pow (.of_forall fun _ => le_rfl)
    obtain ⟨B, hB, bound⟩ := (pbound_of_polyBounded (ht.add (hc.add hc'))).exists_ptime
    have hB : PTime Coded.enc fun p : ℕ × ℕ => B p.1 := hB.pull Prod.fst PTime.self.fst
    refine Level.of_reduces (Level.and (Level.and hides function (by monotonic) (by monotonic))
      (Level.and generator long (by monotonic) (by monotonic)) (by monotonic) (by monotonic)) <|
        .of_polynomial_loss (fun τ q => q + q * B τ + B τ) (fun τ q => 2 * q + q * (4 * q + 3 * τ + 2) + q ^ 2)
          (.of_forall fun τ q ε _ ⟨⟨hides, function⟩, generator, long⟩ => ?_) (by ptime)
    have once : t τ + (c τ + c' τ) ≤ B τ := bound τ
    have often : q * t τ + q * (c τ + c' τ) ≤ q * B τ := mul_add q _ _ ▸ Nat.mul_le_mul_left q once
    refine (ofObfuscator_secure (c := c τ + c' τ) ?_ (fits τ) (t := t τ)).rename (hφ.isRenaming τ).proj
    exact {
      cost := cost τ
      program := fun r f => (punctured ⟨τ, r, f⟩).mono ((le _).trans (Nat.le_add_left ..))
      others := fun r x => ((others τ).comp_proj (IsProj.id.prodMk (.const (r, x)))).mono (Nat.le_add_right ..)
      challenge := fun x => ((challenge τ).comp_proj (IsProj.id.prodMk (.const x))).mono (Nat.le_add_left ..)
      hides := hides.mono (by omega) le_rfl
      function := function.mono (by omega) le_rfl
      generator := generator.mono (by omega) le_rfl
      long }
  all_goals
    dsimp only [FunctionalEncryption.rename, ofObfuscator, sealed]
    efficient [hO.obf.call, hO.eval.call₂, hC.call, hF.eval.call₂, hφ.fwd, hφ.bwd]

end PathHiding
