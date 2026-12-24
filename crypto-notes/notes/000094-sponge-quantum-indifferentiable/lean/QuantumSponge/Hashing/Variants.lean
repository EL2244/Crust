import QuantumSponge.Hashing.MultiRate

/-! # Three variants of the sponge theorem

The sponge without padding, the sponge with a rate below 8, and sponges that are kept apart by their first blocks. -/

noncomputable section
namespace QuantumSponge
open Shared.Quantum
variable {r c : ℕ}

/-- Every path is a message. Since only one block is output, no two hashes are read from the same path. -/
@[reducible] def Scheme.bare (pos : 0 < r) (iv : Word (r + c)) :
    Scheme (Equiv.Perm (Word (r + c))) (Bool × Word (r + c)) (Word r) (Word (r + c)) (Word c) {p : List (Word r) // p ≠ []} (r + c) :=
  { Scheme.permutationSponge (pad := Empty.elim) pos iv ⟨nofun, nofun⟩ r with
    length _ := r
    rate _ := r
    rate_pos _ _ := pos
    rate_le _ := Nat.le_add_right r c
    path p j := p.val ++ List.replicate j 0
    path_ne_nil p _ := List.append_ne_nil_of_left_ne_nil p.2 _
    path_prefix _ _ _ le := by simpa [List.prefix_replicate_iff] using le
    path_injective h h' e := by
      have first {j : ℕ} (h : (j * r : ℕ) < (r : ℕ∞)) : j = 0 := by nlinarith [Nat.cast_lt.1 h]
      obtain rfl := first h
      obtain rfl := first h'
      exact ⟨Subtype.ext (List.append_cancel_right e), rfl⟩
    not_terminal _ := id
    outer _ h := Word.setPart_of_lt h }

theorem without_padding : WithoutPadding := fun r c iv wide => by
  obtain ⟨e, close, -⟩ := IdealOracle.exists_permutation_embedding (Word (r + c))
  have pos : 0 < r := by omega
  exact ⟨_, ((Scheme.bare pos iv).simulates (c := c) (by simp) (by omega) e close (shown := id) (Scheme.three_queries _ affine_id)).map id
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) fun _ => by simp [sponge]⟩

/-- A sponge with a small rate is a sponge with seven more outer bits, which its messages never touch and its hashes never show. -/
theorem every_rate : EveryRate := fun r c iv pad d pos compliant => by
  have le := Nat.le_add_right r 7
  have inj : (Word.resize (r + 7) : Word r → _).Injective := fun m m' e => funext fun i => by
    simpa only [Word.bit_resize le, Word.bit_val] using congrArg (Word.bit · i) e
  have widened : SpongeCompliant fun M => (pad M).map (Word.resize (r + 7)) :=
    ⟨fun M e => compliant.ne_nil M (List.map_eq_nil_iff.1 e), fun M M' j e => compliant.eq_of_append M M' j
      (inj.list_map (by rw [List.map_append, List.map_replicate, Word.resize_zero]; exact e))⟩
  exact ⟨_, (Scheme.sponge_simulates (c := c) (by omega) (by omega) iv widened (fun _ => r) (fun _ => ⟨pos, le⟩) fun _ => d).map id
    (fun _ => rfl) (fun _ => rfl) (fun φ M i _ => congrArg (Word.bit · (i % r)) (absorb_squeeze_resize le _ _ _ _).symm)
    fun _ => by simp [sponge]⟩

/-- The whole family is one sponge, whose padding rule begins with the fixed blocks. -/
theorem ascon_family : AsconFamily := fun ι _ r c iv start pad d wide apart compliant => by
  have joint : SpongeCompliant fun x : ι × List Bit => start x.1 ++ pad x.1 x.2 := by
    refine ⟨fun x => List.append_ne_nil_of_right_ne_nil _ ((compliant x.1).ne_nil _), fun ⟨k, M⟩ ⟨k', M'⟩ j e => ?_⟩
    rw [List.append_assoc] at e
    obtain rfl : k = k' := (List.prefix_or_prefix_of_prefix (List.prefix_append _ _) ⟨_, e.symm⟩).elim
      (apart _ _) fun h => (apart _ _ h).symm
    rw [(compliant k).eq_of_append M M' j (List.append_cancel_left e)]
  exact ⟨_, (Scheme.sponge_simulates wide le_rfl iv joint (fun _ => r) (fun _ => by omega) (d ·.1)).map id (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ => rfl) fun ⟨⟨_, _⟩, _⟩ => by simp [sponge, Nat.add_assoc]⟩

end QuantumSponge
