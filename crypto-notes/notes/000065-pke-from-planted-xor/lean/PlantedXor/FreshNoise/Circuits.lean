import Shared.Algebra.Hamming
import Shared.Complexity.Math.F2

/-!
# A circuit that recovers a sparse vector from a few parities (Lemma 15.2(b))

Every input of the garbled circuit takes up room in the plaintext, so the circuit cannot have the bits of the master key
`z` as its inputs. It gets a few parities of `z`: for each of `N` hash functions, the parity of every bucket. If `z` is
sparse, then for most hash functions no other one of `z` shares a bucket with the position `π`. So `z π` is the majority
of `N` inputs, and the circuit finds it by counting.
-/

noncomputable section
namespace PlantedXor.Garbling
open Complexity Finset

/-! ## XOR-AND circuits -/

/-- The wires of a circuit: the constant 1, the inputs `I` and the AND gates `G`. -/
abbrev Wire (I G : Type) : Type := Option (I ⊕ G)

/-- An affine form is a formal sum of wires. If the wires have the values `x`, the form `φ` has the value `φ ⬝ᵥ x`. -/
abbrev Form (I G : Type) : Type := Wire I G → F2

/-- Each gate multiplies two affine forms. -/
abbrev XorAnd (I G : Type) : Type := G → Form I G × Form I G

variable {Z I G V : Type}

/-- A function on the wires, given by its values on the constant, on the inputs and on the gates. -/
def onWires (c : V) (f : I → V) (h : G → V) : Wire I G → V := fun o => o.elim c fun o => Sum.elim f h o

@[simp] theorem onWires_constant (c : V) (f : I → V) (h : G → V) : onWires c f h none = c := rfl
@[simp] theorem onWires_input (c : V) (f : I → V) (h : G → V) (i : I) : onWires c f h (some (.inl i)) = f i := rfl
@[simp] theorem onWires_gate (c : V) (f : I → V) (h : G → V) (g : G) : onWires c f h (some (.inr g)) = h g := rfl

/-- A gate reads only gates of lower rank. -/
def IsOrdered (C : XorAnd I G) (rank : G → ℕ) : Prop :=
  ∀ g g', rank g ≤ rank g' → (C g).1 (some (.inr g')) = 0 ∧ (C g).2 (some (.inr g')) = 0

variable [Fintype Z] [Fintype I] [Fintype G]

theorem sum_wires [AddCommMonoid V] (f : Wire I G → V) :
    ∑ o, f o = f none + (∑ i, f (some (.inl i)) + ∑ g, f (some (.inr g))) := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]

/-- `x` lists the values of the wires in a run of the circuit. -/
structure IsRun (C : XorAnd I G) (x : Wire I G → F2) : Prop where
  constant : x none = 1
  gate : ∀ g, x (some (.inr g)) = ((C g).1 ⬝ᵥ x) * ((C g).2 ⬝ᵥ x)

/-- A circuit whose inputs are parities of a vector `z`, with one output for each bit of `z`. -/
structure Decoder (Z I G : Type) [Fintype Z] [Fintype I] [Fintype G] where
  gates : XorAnd I G
  rank : G → ℕ
  ordered : IsOrdered gates rank
  parity : I → Z → F2
  output : Z → Form I G
  run : (Z → F2) → Wire I G → F2
  isRun : ∀ z, IsRun gates (run z)
  run_input : ∀ z i, run z (some (.inl i)) = parity i ⬝ᵥ z

/-- The circuit recovers every vector of weight at most `t`. -/
def Decoder.Decodes (C : Decoder Z I G) (t : ℕ) : Prop := ∀ z, hammingNorm z ≤ t → ∀ π, C.output π ⬝ᵥ C.run z = z π

/-! ## Counting -/

variable {N : ℕ}

theorem sum_below_succ [AddCommMonoid V] (f : Fin N → V) {i : ℕ} (lt : i < N) :
    (∑ v : Fin N, if v.val < i + 1 then f v else 0) = (∑ v : Fin N, if v.val < i then f v else 0) + f ⟨i, lt⟩ := by
  rw [← Fintype.sum_ite_eq' ⟨i, lt⟩ f, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by grind

/-- The number of ones among the first `i` bits of `b`. -/
def onesBelow (b : Fin N → F2) (i : ℕ) : ℕ := #{v : Fin N | v.val < i ∧ b v ≠ 0}

theorem onesBelow_succ (b : Fin N → F2) {i : ℕ} (lt : i < N) :
    onesBelow b (i + 1) = onesBelow b i + if b ⟨i, lt⟩ = 0 then 0 else 1 := by
  simp only [onesBelow, card_filter, ite_and, ite_not, sum_below_succ _ lt]

theorem onesBelow_le (b : Fin N → F2) (i : ℕ) : onesBelow b i ≤ i := calc
  _ ≤ #{v : Fin N | v.val < i} := card_le_card (monotone_filter_right _ fun _ _ => And.left)
  _ ≤ i := Fin.card_filter_val_lt.trans_le (min_le_right N i)

theorem onesBelow_all (b : Fin N → F2) : onesBelow b N = hammingNorm b := by simp [onesBelow, hammingNorm]

/-- The count has reached `k > 0` if one of the bits so far raised it to `k`, and at most one bit does that. -/
theorem reached_eq_sum (b : Fin N → F2) (k : ℕ) : ∀ i ≤ N, (if k ≤ onesBelow b i then 1 else 0 : F2) =
    (if k = 0 then 1 else 0) + ∑ v : Fin N, if v.val < i then b v * (if onesBelow b v + 1 = k then 1 else 0) else 0
  | 0, _ => by simp [onesBelow]
  | i + 1, le => by
    rw [sum_below_succ _ le, ← add_assoc, ← reached_eq_sum b k i (by omega), onesBelow_succ b le]
    obtain h | h := F2.eq_zero_or_one (b ⟨i, le⟩)
    · simp [h]
    · simp only [h, one_ne_zero, ite_false, one_mul]
      split_ifs <;> first | rfl | omega

/-! ## The decoder -/

variable {Y : Type} [Fintype Y] [DecidableEq Y] [DecidableEq Z] (hash : Z → Fin N → Y)

/-- The input `(v, y)` is the parity of the bucket `y` of the hash function number `v`. -/
def bucket : Fin N × Y → Z → F2 := fun i π => if hash π i.1 = i.2 then 1 else 0

/-- The parities of the `N` buckets that contain the position `π`. -/
def votes (z : Z → F2) (π : Z) : Fin N → F2 := fun v => bucket hash (v, hash π v) ⬝ᵥ z

/-- The gate `(π, v, k)` says that vote number `v` raises the count for `π` from `k` to `k + 1`. -/
def countingRun (z : Z → F2) : Wire (Fin N × Y) (Z × Fin N × Fin N) → F2 :=
  onWires 1 (fun i => bucket hash i ⬝ᵥ z)
    fun g => votes hash z g.1 g.2.1 * if onesBelow (votes hash z g.1) g.2.1.val = g.2.2.val then 1 else 0

/-- The form which says that at least `k` of the first `i` votes for `π` are ones. -/
def atLeast (N : ℕ) (Y : Type) (π : Z) (i k : ℕ) : Form (Fin N × Y) (Z × Fin N × Fin N) :=
  onWires (if k = 0 then 1 else 0) (fun _ => 0) fun g => if g.1 = π ∧ g.2.1.val < i ∧ g.2.2.val + 1 = k then 1 else 0

theorem atLeast_value (z : Z → F2) (π : Z) {i : ℕ} (le : i ≤ N) (k : ℕ) :
    atLeast N Y π i k ⬝ᵥ countingRun hash z = if k ≤ onesBelow (votes hash z π) i then 1 else 0 := by
  rw [reached_eq_sum _ k i le, dotProduct, sum_wires]
  simp only [atLeast, countingRun, onWires_constant, onWires_input, onWires_gate, mul_one, zero_mul, sum_const_zero,
    zero_add, add_right_inj]
  rw [Fintype.sum_prod_type, sum_eq_single π (fun π' _ ne => by simp [ne]) (by simp), Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  have lt : onesBelow (votes hash z π) v < N := (onesBelow_le _ v).trans_lt v.2
  rw [sum_eq_single (⟨_, lt⟩ : Fin N) (fun k' _ ne => by simp [Fin.val_ne_of_ne ne.symm]) (by simp)]
  by_cases h : v.val < i <;> simp [h]

/-- The circuit that outputs the majority of the votes for each position. -/
def countingDecoder : Decoder Z (Fin N × Y) (Z × Fin N × Fin N) where
  gates g := (Pi.single (some (.inl (g.2.1, hash g.1 g.2.1))) 1,
    atLeast N Y g.1 g.2.1 g.2.2 + atLeast N Y g.1 g.2.1 (g.2.2 + 1))
  rank g := g.2.1.val
  ordered g g' le := by simp [atLeast, -Fin.val_fin_lt, le.not_gt]
  parity := bucket hash
  output π := atLeast N Y π N (N / 2 + 1)
  run := countingRun hash
  isRun z := by
    refine ⟨rfl, fun g => congrArg₂ (· * ·) ?_ ?_⟩
    · rw [single_one_dotProduct]
      rfl
    · rw [add_dotProduct, atLeast_value hash z _ g.2.1.2.le, atLeast_value hash z _ g.2.1.2.le]
      split_ifs <;> first | rfl | omega
  run_input _ _ := rfl

variable {hash} {t h : ℕ}

omit [Fintype Y] in
/-- A vote is wrong only if another one of `z` lies in the same bucket. -/
theorem wrong_votes_le (agree : Pairwise fun π π' => #{v | hash π v = hash π' v} ≤ h) (z : Z → F2) (π : Z) :
    #{v | votes hash z π v ≠ z π} ≤ hammingNorm z * h := by
  let others := erase {π' | z π' ≠ 0} π
  have cover : ({v | votes hash z π v ≠ z π} : Finset _) ⊆ others.biUnion fun π' => {v | hash π' v = hash π v} := by
    intro v wrong
    by_contra alone
    refine (mem_filter.1 wrong).2 ((sum_eq_single π (fun π' _ ne => ?_) (by simp)).trans (by simp [bucket]))
    by_cases zero : z π' = 0
    · rw [zero, mul_zero]
    · have apart : hash π' v ≠ hash π v := fun eq => alone (mem_biUnion.2 ⟨π', by simp [others, ne, zero], by simp [eq]⟩)
      simp [bucket, apart]
  calc _ ≤ #others * h :=
        (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ fun π' mem => agree (ne_of_mem_erase mem))
    _ ≤ hammingNorm z * h := Nat.mul_le_mul_right _ card_erase_le

/-- If two positions collide under at most `h` of the hash functions, then the majority is right. -/
theorem countingDecoder_decodes (agree : Pairwise fun π π' => #{v | hash π v = hash π' v} ≤ h) (many : 2 * (t * h) < N) :
    (countingDecoder hash).Decodes t := by
  intro z sparse π
  have few := (wrong_votes_le agree z π).trans (Nat.mul_le_mul_right h sparse)
  refine (atLeast_value hash z π le_rfl _).trans ?_
  rw [onesBelow_all]
  obtain eq | eq := F2.eq_zero_or_one (z π) <;> rw [eq] at few ⊢
  · have few : hammingNorm (votes hash z π) ≤ t * h := few
    exact ite_eq_right (by omega)
  · have total := card_zero_add_hammingNorm (votes hash z π)
    simp only [F2.ne_one_iff] at few
    rw [Fintype.card_fin] at total
    exact ite_eq_left (by omega)

end PlantedXor.Garbling
