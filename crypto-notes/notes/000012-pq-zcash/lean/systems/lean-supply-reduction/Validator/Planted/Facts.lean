import Validator.Planted.PlantedWeak
import Validator.Planted.PricedRuns
import Planted.KernelFacts
/-! The facts on values of H that the faulty validators need, and their failures with no hypothesis left. -/
namespace ByteValidator.PlantedCases
open Kernel
/-- The public strings of a chain and one note, less those under the note's names. -/
def near (c : Cfg) (ch : Chain) (o : Note) : List Str := pubs c ch [] ++ [o.nkc c, o.pkc c, o.owc c, o.call c]
theorem pubs_one {c ch o s} (m : s ∈ pubs c ch [o]) : s ∈ near c ch o ∨
    ∃ f < 1024, s = two 10 f (o.kx c ++ c.pid) (wd (o.cm c) 0) ∨ s = two 12 0 (H (two 10 f (o.kx c ++ c.pid) (wd (o.cm c) 0))) [] := by
  simp only [near, pubs, List.mem_append, List.mem_flatMap, List.mem_singleton, exists_eq_left, List.mem_range, List.not_mem_nil, false_and, exists_false,
    or_false] at m ⊢
  rcases m with m | m | m | m | m | ⟨f, l, m⟩
  iterate 4 simp only [m, true_or, or_true]
  · exact .inl (.inr m)
  · exact .inr ⟨f, l, by simpa using m⟩
theorem clean {c ch o} (h : spread (near c ch o) (o.kx c ++ c.pid) (wd (o.cm c) 0) = true) : Clean (pubs c ch [o]) := spread_ok h fun _ => pubs_one
fast spread parted near parse purse bsA bsB chA chB out o0 m0 b0 c0 Note.nf Chain.file Mint.cm
theorem factA : FactA := by
  refine ⟨?_, ?_, ?_, ?_, ?_, clean ?_⟩ <;> (try unfold Leaves) <;> (try unfold Names) <;> fast_decide
theorem factB : FactB := by
  refine ⟨?_, ?_, ?_, clean ?_⟩ <;> (try unfold Leaves) <;> fast_decide
/-- The empty chain. -/
theorem factE : Clean (pubs c0 ⟨0, [], []⟩ []) := parted_ok (by fast_decide)
theorem noNil : NoNil := fun s h => by
  obtain ⟨a, e, n⟩ := zero_call
  have := h _ (.head _)
  have := congrArg (kp.In 3 <| bits ·) ((St.bit_ext fun i l => (this i l).trans (by simp [St.bit, ubit, show i / 64 < 25 by omega])).trans e.symm)
  simp only [In_mid] at this
  rw [← bits_inj this, absorb_get _ _ (by decide)] at n
  exact n (by simp)
variable (W : Validator) (fl : W.Files)
include fl
theorem noProof_loses (os) : ¬ Last (plant W noProof ⟨[], os⟩) := noProof_fails W fl os factA
theorem noName_loses (os) : ¬ Last (plant W noName ⟨[], os⟩) := noName_fails W fl os factB
/-- On sound bases, with any report; the bases of mkV are sound. -/
theorem seals_lose (b : Sound W) (R) : ¬ Last (all W R) ∧ ¬ Last (plant W noProof R) ∧ ¬ Last (plant W noName R) :=
  ⟨all_seals W fl b noNil R, noProof_seals W fl b noNil R factA, noName_seals W fl b noNil R factB⟩
omit fl
theorem mkV_seals_lose {X} (M : Mods X) (fl : (mkV M).Files) (R) : ¬ Last (all (mkV M) R) ∧ ¬ Last (plant (mkV M) noProof R) ∧ ¬ Last (plant (mkV M) noName R) :=
  seals_lose _ fl (sound M) R
/-- A limit of the statement: the validator of hole meets Supply, and takes the inflating chain when block i of p answers k c0. -/
theorem hole_inflates {X} (M : Mods X) (p i) (k : Cfg → Wd 64) : let V := guard (mkV M) fun c _ g => (g p).map (· i) = some (k c)
    Supply V ∧ (∀ fl r g, (g p).map (· i) = some (k c0) → V.run c0 fl r g bsA ≠ none) ∧ ∀ ch ∈ parse c0 bsA, ch.Sup c0 [out 1 0 100] ∨ ch.Dbl c0 [out 1 0 100] :=
  ⟨hole M p i k, fun fl r g e => hole_takes M _ fl r g factA (decide_eq_true e), fun ch m => (badA factA ch m).2⟩
/-- The two hypotheses of Level hold for theV on the empty chain. -/
theorem empty_level (c fl) {A} (a : Fixed A [] []) (T N : ℕ) :
    short theV c fl A T N ≤ T / 2 ^ 127 ∧ wide theV c fl A T N ≤ T * (1 + reruns theV c fl A T N) / (0.7071 * 2 ^ 240) := empty_priced factE c fl a T N
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.factA
#print axioms ByteValidator.PlantedCases.factB
#print axioms ByteValidator.PlantedCases.noNil
#print axioms ByteValidator.PlantedCases.mkV_seals_lose
#print axioms ByteValidator.PlantedCases.hole_inflates
#print axioms ByteValidator.PlantedCases.empty_level
