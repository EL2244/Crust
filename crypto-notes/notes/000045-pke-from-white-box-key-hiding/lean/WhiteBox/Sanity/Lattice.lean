import WhiteBox.Lattice
import WhiteBox.Sanity.Circuits
import WhiteBox.Sanity.Hardness

/-!
# For circuits, our LWE assumption follows from the shared library's

That library's circuits also read residues in binary. The one difference is that their outputs must be reduced modulo `Q`,
which takes a few more gates. The assumption is also a computational one: it fails against a strong enough oracle.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography Filter Lattice Shared

/-- Those circuits see a residue as its `digits`. -/
theorem Lattice.bits_eq_digits {q : ℕ} [NeZero q] (x : ZMod q) : bits x = digits x := funext fun (i : Fin _) => by
  change ((x.val / 2 ^ i.val : ℕ) : F2) = binDigit x.val i
  rw [← ZMod.natCast_mod, ← Nat.toNat_testBit, binDigit]
  cases x.val.testBit i <;> rfl

theorem Lattice.unpredictable_inBinary {q m t S S' : ℕ} [NeZero q] {ε : ℝ} {μ : Law (Samples q m t × (Fin t → ZMod q))}
    (reduces : HasCirc (fun (z : Fin t → Str (Nat.clog 2 q)) j => digits (residue q (z j))) S')
    (hard : Unpredictable μ (S' + S) ε) : Unpredictable (μ.map inBinary) S ε := by
  intro A circuit
  let write (x : Samples q m t) : BinarySamples q m t := (fun i j => digits (x.1 i j), fun i => digits (x.2 i))
  have wires : IsProj (digits (q := q)) := funext (bits_eq_digits (q := q)) ▸ (IsProj.id (α := ZMod q)).bits
  have writes : IsProj (α := (Fin m → Fin t → ZMod q) × (Fin m → ZMod q)) write := by unfold write; fun_prop
  obtain ⟨n, few, all, gates, outputs⟩ := (reduces.comp circuit).comp_proj writes
  have solves : HasCirc (fun x j => residue q (A (write x) j)) (S' + S) := ⟨n, few, all, gates,
    fun ⟨j, i⟩ => Set.mem_of_eq_of_mem (funext fun _ => congrFun (bits_eq_digits _) i) (outputs ⟨j, i, ()⟩)⟩
  refine le_trans (μ.pr_mono fun x found => funext fun j => ?_) (hard _ solves)
  exact (congrArg (residue q) (congrFun found j)).trans (residue_digits _)

theorem Lattice.polySize_reduction {q : ℕ → ℕ} [∀ t, NeZero (q t)] (hq : BTime enc q) :
    PolySize fun t (z : Fin t → Str (Nat.clog 2 (q t))) j => digits (residue (q t) (z j)) := by
  have length := (BTime.const 2).clog hq
  exact Efficient.polySize (efficient_iff.2 (by ptime))

theorem usual_lwe_suffices : UsualLWESuffices := by
  intro χ hard c
  obtain ⟨size, poly, reduces⟩ := polySize_reduction (q := modulus) (by unfold modulus wordLength; ptime)
  refine nonuniform_unpredictable fun d => ?_
  obtain ⟨k, fits⟩ := polyBounded_iff_eventually.1 (poly.add (PolyBounded.id.pow d))
  filter_upwards [hard (k + c), fits, eventually_gt_atTop 0] with t hard fits pos
  refine unpredictable_inBinary (reduces t) (Unpredictable.mono hard ?_ ?_)
  · exact fits.trans (Nat.pow_le_pow_right pos (Nat.le_add_right k c))
  · exact_mod_cast one_div_natCast_le (Nat.pow_pos pos) (Nat.pow_le_pow_right pos (Nat.le_add_left c k))

/-- There are enough samples to determine the secret, so the assumption does not hold for lack of information. -/
theorem search_lwe_needs_hardness (O : Oracle) : ∃ B : Oracle, ¬SearchLWE (.oracles O B) gaussianNoise := by
  obtain ⟨B, -, -, noEncryption⟩ := public_keys_need_hardness O
  refine ⟨B, fun hard => ?_⟩
  obtain ⟨p, G, efficient, secure, -, shape⟩ := compiler_from_lwe _ hard
  exact noEncryption (key_hiding_gives_public_keys _ ⟨p, G, efficient, secure, fun t => (shape t).1⟩).1

end WhiteBox
