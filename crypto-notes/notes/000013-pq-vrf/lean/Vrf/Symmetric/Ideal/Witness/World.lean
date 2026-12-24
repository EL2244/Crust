import Vrf.Symmetric.Ideal.Witness.Games
/-! # The ideal world keeps one permutation -/
noncomputable section
namespace Vrf.Symmetric.Ideal.Witness
open Common hiding right
open Classical Vrf.Core Qrom Function
theorem world_ge {Z G K : Type} {V : Z → Type} {RG : G → Type} (M : Mode V RG K) {ν E} (hE : Whole E) (p : Prog M.Call M.Ans Prop) (ω : PMF Prop)
    (h : ∀ g P, mean ω ind ≤ mean (fixed (join g (both P)) p) ind) : (ω True).toReal ≤ (M.world ν E).Pr p := by
  rw [Env.Pr, Mode.world, idealPerm, law_table, ← Env.law_sample (Core.beside (.random ν) E) ω]
  refine Proof.pr_le (tabled hE) fun g => ?_
  simp only [← mean_ind_true, mean_fixed_sample, fixed_drop]
  exact (congrArg (mean · ind) (PMF.bind_pure ω)).trans_le ((mean_const _ _).ge.trans (mean_mono _ fun P _ => h g P))
end Vrf.Symmetric.Ideal.Witness

namespace Vrf.Symmetric.AsconVrf
open Common hiding right
open Classical Vrf.Core Qrom Function _root_.Vrf.Symmetric.Ideal.Witness _root_.Vrf.Symmetric.Ideal
open Keys (Key place)
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (X : Keys.Expand T V') (In : Type) (e : (z : Z') → Prog Z V (V' z))
/-- It computes the value at x under the key k, hands it in as a guess, and then asks for the value. -/
def tries (k : Key) (x : In) : (keyedOn X In e).values.guessing.Player (List (Vole.Bits (Fin 128))) := fun pk =>
  .ask (.inl (.inl (.inl (.inr (pk, x))))) fun h : Block => .ask (.inl (.inr (true, h + place k))) fun y : Block =>
    .ask (.inr (.act (.inr (x, y + mask k)))) fun _ => .ask (.inr (.output x)) fun _ => .ret []
/-- One call of P under a guessed key wins with the chance 2^-136 of that key, so the owner and the player call one permutation.
The games are those of the mode that meets the premises of the general bounds. -/
def Tries : Prop := EachWorld fun X In e E =>
  (∀ k x, 1 / 2 ^ 136 ≤ (keyedOn X In e).listing (idealWorld X In E) (tries X In e k x) ∧ Budget (tries X In e k x) 0 0 1 0 0 2 1) ∧
  idealWorld X In E = (mode X In e).world (law X In) E ∧ ∀ E', (∀ B, (keyedOn X In e).listing E' B = (mode X In e).keyed.listing E' B) ∧
    ∀ ν η B, (keyedOn X In e).telling E' ν η B = (mode X In e).keyed.telling E' ν η B
theorem tries_holds : Tries := fun Z Z' V V' X In e E _ _ _ hE => by
  refine ⟨fun k x => ⟨?_, fun pk => (Counted.classical ?_).mono zero_le_one le_rfl le_rfl le_rfl,
    fun pk => (Counted.classical ?_).mono zero_le_one le_rfl le_rfl le_rfl, fun pk => ?_⟩, rfl, games In⟩
  · rw [(games In _).1]
    refine le_trans (le_of_eq ?_) (world_ge (mode X In e) hE _ ((unif Key).map (· = k)) fun g P => ?_)
    · rw [← mean_ind_true, mean_map, mean_ind_eq]; simp [unif, Key, Ascon.Lane]; norm_num
    · simp only [System.game, Quantum.Code.run, bind_map_left, mean_map]
      refine ((keygen_mean (mode X In e) g P _).ge.trans (mean_mono _ fun y _ => (ind_mono fun h => ?_).trans (mean_pure _ _).ge)).trans
        (mean_fixed ..).ge
      exact .inr ⟨x, _, [], List.suffix_cons .., ⟨fun ⟨_, _, h⟩ => h, by simp⟩, h ▸ List.mem_cons_self⟩
  · exact ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  · exact ⟨one_le_two, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  · exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
end Vrf.Symmetric.AsconVrf
