import QuantumSponge.Definitions.Constructions

/-! # From an inner collision to colliding messages

If two paths reach the same inner part, one more block makes their whole states agree. From then on the two messages collide under
every common suffix. -/

noncomputable section
namespace QuantumSponge.Attack
variable {r c ℓ j : ℕ}

/-- The first `r` bits of a state. -/
def outerPart (s : Word (r + c)) : Word r := fun i => s (Fin.castAdd c i)

/-- Its last `c` bits. -/
def innerPart (s : Word (r + c)) : Word c := fun i => s (Fin.natAdd r i)

/-- Absorbing its own outer part clears that part of a state. -/
theorem addBlock_outerPart {s s' : Word (r + c)} (h : innerPart s = innerPart s') :
    addBlock s (outerPart s) = addBlock s' (outerPart s') := by
  funext i
  cases i using Fin.addCases with
  | left i => simp [addBlock, Word.bit, outerPart, CharTwo.add_self_eq_zero]
  | right i => simpa [addBlock, Word.bit, innerPart] using congrFun h i

/-- A path of `ℓ` blocks and one more. -/
abbrev Stem (r ℓ : ℕ) : Type := (Fin ℓ → Word r) × Word r

def Stem.path (v : Stem r ℓ) : List (Word r) := List.ofFn v.1 ++ [v.2]

/-- The bits of a stem, followed by a tag of `j` bits. -/
def tagged (x : Stem r ℓ × Word j) : List Bit := x.1.path.flatMap List.ofFn ++ List.ofFn x.2

theorem blocks_cons (hr : 0 < r) (m : Word r) (s : List Bit) : blocks r (List.ofFn m ++ s) = m :: blocks r s := by
  have count : ((List.ofFn m ++ s).length + r - 1) / r = (s.length + r - 1) / r + 1 := by
    rw [← Nat.add_div_right _ hr, List.length_append, List.length_ofFn]
    congr 1; omega
  rw [blocks, count, List.range_succ_eq_map, List.map_cons, List.map_map, blocks]
  refine congrArg₂ _ (funext fun i => ?_) (List.map_congr_left fun n _ => funext fun i => ?_)
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left]
  · rw [Function.comp_apply, Nat.succ_mul, List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; omega), List.length_ofFn]
    congr 2; omega

theorem blocks_path (hr : 0 < r) (p : List (Word r)) (s : List Bit) : blocks r (p.flatMap List.ofFn ++ s) = p ++ blocks r s := by
  induction p with
  | nil => rfl
  | cons m p ih => rw [List.flatMap_cons, List.append_assoc, blocks_cons hr, ih, List.cons_append]

theorem length_tagged (x : Stem r ℓ × Word j) : (tagged x).length = (ℓ + 1) * r + j := by
  simp [tagged, Stem.path, Function.comp_def, add_mul, add_assoc]

theorem tagged_injective (hr : 0 < r) : (tagged (r := r) (ℓ := ℓ) (j := j)).Injective := by
  rintro ⟨v, tag⟩ ⟨v', tag'⟩ h
  obtain ⟨stems, tags⟩ := List.append_inj' h (by simp)
  have paths := blocks_path hr v.path []
  rw [show v.path.flatMap List.ofFn = v'.path.flatMap List.ofFn from stems, blocks_path hr] at paths
  obtain ⟨first, last⟩ := List.append_inj' (List.append_cancel_right paths).symm rfl
  exact Prod.ext (Prod.ext (List.ofFn_injective first) (List.head_eq_of_cons_eq last)) (List.ofFn_injective tags)

/-- A sponge whose padding appends a string that depends only on the length of the message. -/
abbrev suffixSponge (iv : Word (r + c)) (suffix : ℕ → List Bit) (d : ℕ∞) : Mode (Equiv.Perm (Word (r + c))) (List Bit) :=
  permutationSponge iv (fun M => blocks r (M ++ suffix M.length)) d

variable {iv : Word (r + c)} {suffix : ℕ → List Bit} {d : ℕ∞}

theorem pad_tagged (hr : 0 < r) (x : Stem r ℓ × Word j) :
    blocks r (tagged x ++ suffix (tagged x).length) = x.1.path ++ blocks r (List.ofFn x.2 ++ suffix ((ℓ + 1) * r + j)) := by
  rw [length_tagged, tagged, List.append_assoc, blocks_path hr]

theorem hash_tagged (hr : 0 < r) {φ : Equiv.Perm (Word (r + c))} {v v' : Stem r ℓ} (h : absorb φ iv v.path = absorb φ iv v'.path)
    (tag : Word j) (i : ℕ) :
    (suffixSponge iv suffix d).hash φ (tagged (v, tag), i) = (suffixSponge iv suffix d).hash φ (tagged (v', tag), i) := by
  simp only [absorb] at h
  simp only [sponge, pad_tagged hr, absorb, List.foldl_append, h]

theorem evaluations_tagged_le (hr : 0 < r) (short : ∀ m, (suffix m).length ≤ 2 * r) (x : Stem r ℓ × Word j) :
    (suffixSponge iv suffix d).evaluations (tagged x, 1) ≤ ℓ + j + 3 := by
  have tail : (blocks r (List.ofFn x.2 ++ suffix ((ℓ + 1) * r + j))).length < j + 3 := by
    rw [blocks, List.length_map, List.length_range, Nat.div_lt_iff_lt_mul hr, List.length_append, List.length_ofFn, add_mul j]
    have := short ((ℓ + 1) * r + j)
    have := Nat.le_mul_of_pos_right j hr
    omega
  have stem : x.1.path.length = ℓ + 1 := by simp [Stem.path]
  simp only [sponge, pad_tagged hr, List.length_append, Nat.sub_self, Nat.zero_div]
  omega

end QuantumSponge.Attack
