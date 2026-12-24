import PathHiding.Encoding.Descent
import PathHiding.Encoding.RunningTime
import PathHiding.Statements.Steps
import Shared.Complexity.PolyTime.Bridge

/-!
# Path hiding from a compressing obfuscator (Theorem 11.1)

Two roots that agree off a path have the same simulation. What remains is to choose the exponent.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography Garbling

/-- **Theorem 11.1(b).** -/
theorem Encoder.encode_hides_path : ∃ k, ∀ I : Encoder, I.HasRoom → (I.size + 2) ^ k ≤ I.s → ∀ S B ε,
    (I.size + 2 * 2 ^ I.l + I.O.work + 2) ^ k ≤ B → Pseudorandom (law I.G.run) (S + B) ε → I.O.Hides (S + B) ε →
      ∀ (z : Str I.d) a a', I.P.program.AgreeOff z a a' → law (I.encode a) ≈[S, B * ε] law (I.encode a') := by
  obtain ⟨k, simulated⟩ := Setting.encode_alike_simulation
  refine ⟨k + k + 1, fun I room large S B ε loss generator obfuscator z a a' ⟨output, siblings⟩ => ?_⟩
  let A : Setting := ⟨I, S + B, ε, k + k + 1, room, large, generator, obfuscator, fun i => if h : i < I.d then z ⟨i, h⟩ else 0,
    fun i => if h : i < I.d then I.P.program.coPath a z ⟨i, h⟩ else 0⟩
  have side (root) (same : I.P.program.coPath a z = I.P.program.coPath root z) :
      law (I.encode root) ∼[A.budget, k] A.simulation (I.P.program.value root z) := by
    refine (simulated A (fun i => I.P.program.walk root ((List.ofFn z).take i)) fun i (lt : i < I.d) => ?_).congr rfl ?_
    · simp only [A, dite_eq_left lt, same]
      simp only [TreeProgram.coPath, sibling,
        List.take_succ_eq_append_getElem (l := List.ofFn z) (i := i) (by simpa using lt), TreeProgram.walk_append,
        List.getElem_ofFn, TreeProgram.walk_cons, TreeProgram.walk_nil, and_self]
    · rw [List.take_of_length_le (l := List.ofFn z) List.length_ofFn.le]
      rfl
  have : 2 ^ I.gateBits ≤ 2 ^ I.l := Nat.pow_le_pow_right two_pos (Nat.sub_le ..)
  exact ((side a rfl).trans (output ▸ (side a' siblings).symm)).indist_of_le le_rfl
    (le_trans (Nat.pow_le_pow_left (by simp only [A, Setting.budget, room.address_length]; omega) _) loss) le_rfl

def Ingredients.encoder (I : Ingredients) : Encoder := ⟨⟨I.d, I.m, I.N, I.l, I.P, I.G⟩, I.s, I.O⟩

theorem Ingredients.known : Encoder.Known enc Ingredients.encoder :=
  have self : PTime enc fun I : Ingredients => (I.toPrimitives, I.d, I.m, I.P) := PTree.self
  ⟨self.snd.fst.pair <| self.snd.snd.fst.pair <| (Primitives.ptime_N self.fst).pair <| (Primitives.ptime_l self.fst).pair <|
    self.snd.snd.snd.pair (Primitives.ptime_G self.fst), Primitives.ptime_s self.fst, Primitives.ptime_O self.fst,
    (Primitives.ptime_table self.fst).pbound⟩

theorem Ingredients.psize :
    PSize (fun I : Ingredients => enc (I.P.size + I.N + I.G.1 + 2 ^ I.l + I.O.work + I.O.evalCircuit.1)) fun I => I := by
  show PSize _ fun I : Ingredients => (I.toPrimitives, I.d, I.m, I.P)
  refine .pair (Primitives.psize (pbound_of_le ?_)) <| .pair (pbound_of_le ?_).size_enc_nat <|
    .pair (pbound_of_le ?_).size_enc_nat (ProgramCircuits.psize (pbound_of_le ?_)) <;>
    exact fun I => by have := Nat.two_pow_pos I.l; simp only [ProgramCircuits.size]; omega

/-- **Theorem 11.1.** -/
theorem path_hiding_from_obfuscator : PathHidingFromObfuscator := by
  obtain ⟨E, written, lengths, same⟩ := Ingredients.known.exists_circuits
  obtain ⟨k₁, program⟩ := Plan.small_nodeCircuit
  obtain ⟨k₂, size⟩ := exists_atMost (e := enc) (n := fun I => (E I).size) (by unfold EncodingCircuits.size; ptime) Ingredients.psize
  obtain ⟨k₃, hides⟩ := Encoder.encode_hides_path
  refine ⟨k₁ + 2 * k₂ + 2 * k₃ + 1, E, written.polyTime, fun I O eq => ?_, fun I large compressing => ?_⟩
  · simp only [lengths]
    exact ⟨rfl, congrArg (fun n => len (I.encoder.Slots × I.encoder.KnownLabels × Str n)) eq⟩
  replace large {k : ℕ} (le : k ≤ k₁ + 2 * k₂ + 2 * k₃ + 1) : (I.P.size + I.l + I.N + I.G.1 + 2) ^ k ≤ I.s :=
    (Nat.pow_le_pow_right (by omega) le).trans large
  have plan_le := (pow_one _).ge.trans (large (k := 1) (by omega))
  have work_le : 4 * I.O.work ≤ 2 ^ I.l := (Nat.mul_le_mul_right _ (by omega)).trans compressing
  have := I.O.le_work
  have room : I.encoder.HasRoom := ⟨(program _).le.trans (large (by omega)), compressing, show 0 < I.s by omega⟩
  obtain ⟨coins, text, proj, enc_eq, read_eq⟩ := same I
  refine ⟨I.le_bound (size I) (by omega) (by omega) (by omega), fun correct a ρ z => ?_,
    fun S ε generator obfuscator z a a' agree => ?_⟩
  · exact (congrArg ((E I).encoding.read · z) (enc_eq a ρ)).trans ((read_eq _ z).trans (Encoder.read_encode room correct ..))
  · have renamed (a) : law ((E I).encoding.enc a) = (law (I.encoder.encode a)).map text :=
      (law_congr (enc_eq a)).trans (law_equiv coins fun c => text (I.encoder.encode a c))
    have hidden := (hides I.encoder room (large (by omega)) S _ ε
      (I.le_bound (B := I.P.size + I.l + I.N + I.G.1 + 2 * 2 ^ I.l + I.O.work) (k := k₃) ⟨le_rfl⟩ (by omega) (by omega)
        (e := k₁ + 2 * k₂ + 2 * k₃ + 1) (by omega)) generator obfuscator z a a' agree).map_proj proj
    exact (congrArg₂ (Indist S _) (renamed a) (renamed a')).mpr hidden

end PathHiding
