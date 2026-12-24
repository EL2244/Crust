import CipherToDecoding.Programs.Nodes
import CipherToDecoding.Programs.Weights

/-!
# One program calls another

The calls of Section 10.2. In `HasProgram.call`, each non-zero output of one program starts a second program. In
`HasProgram.subst`, each non-zero node of one program runs a second program to obtain its input. Only the non-zero nodes
pay for their calls, so the cost stays small even when the width is not.
-/

namespace CipherToDecoding
open Complexity Matrix Fintype

variable {X J K L : Type} [Bits X] {c c' m m' w : ℕ}

/-! ## The outputs of `P` start the programs `Q k` -/

namespace Call
variable (P : Program X c m) (out : Matrix K P.Node F2) (Q : K → Program X c' m')

/-- The nodes are those of `P`, and those of each `Q k` multiplied by the output that starts it. -/
def value (x : X) : P.Node ⊕ (Σ k, (Q k).Node) → F2
  | .inl v => P.value x v
  | .inr q => (out *ᵥ P.value x) q.1 * (Q q.1).value x q.2

/-- All the programs `Q k` run side by side, after `P`. -/
def depth : P.Node ⊕ (Σ k, (Q k).Node) → ℕ
  | .inl v => P.depth v
  | .inr q => c + (Q q.1).depth q.2

theorem next (v) : Next (value P out Q) (depth P Q · < depth P Q v) (value P out Q · v) := by
  have edge (u) (h : depth P Q u < depth P Q v) {ℓ : X → F2} (hℓ : IsAffine ℓ) :
      Next (value P out Q) (depth P Q · < depth P Q v) fun x => ℓ x * value P out Q x u := .edge u hℓ h
  rcases v with v | ⟨k, v⟩
  · exact (P.next v).map id (fun _ _ _ => rfl) (fun _ => .source) fun ℓ u hℓ hu => edge (.inl u) hu hℓ
  refine ((Q k).next v).map (fun f x => (out *ᵥ P.value x) k * f x) (fun _ _ _ => mul_add _ _ _) (fun ℓ hℓ => ?_)
    fun ℓ u hℓ hu => (edge (.inr ⟨k, u⟩) (Nat.add_lt_add_left hu c) hℓ).congr fun x => mul_left_comm _ _ _
  -- an edge from the source of `Q k` becomes an edge from each node in the output `k`
  refine (Next.sum Finset.univ fun u =>
    edge (.inl u) ((P.depth_lt u).trans_le (Nat.le_add_right _ _)) (hℓ.const_mul (out k u))).congr fun x => ?_
  rw [mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ => mul_right_comm _ _ _

theorem hasProgram [Fintype K] (pos : 0 < w) (sparse : ∀ x, hammingNorm (out *ᵥ P.value x) ≤ w) :
    HasProgram (value P out Q) (c + w * c') (m + card K * m') := by
  refine .of_values _ (depth P Q) (next P out Q) ?_ (fun x => ?_) ?_
  · rintro (v | ⟨k, v⟩)
    · exact (P.depth_lt v).trans_le (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left (((Q k).depth_lt v).trans_le (Nat.le_mul_of_pos_left _ pos)) c
  · exact (Weight.sum_type _).trans_le (Nat.add_le_add (P.sparse x)
      ((Weight.sigma_le (out *ᵥ P.value x) fun k => (Q k).sparse x).trans (Nat.mul_le_mul_right _ (sparse x))))
  · rw [card_sum, card_sigma]
    exact Nat.add_le_add P.card_le ((Finset.sum_le_sum fun k _ => (Q k).card_le).trans (by simp))

end Call

/-- **A call.** Each output `k` of `a`, of which at most `w` are non-zero, starts the program `b k`, and the results are
added. -/
theorem HasProgram.call [Fintype K] {a : X → K → F2} {b : K → X → L → F2} (ha : HasProgram a c m) (pos : 0 < w)
    (sparse : ∀ x, hammingNorm (a x) ≤ w) (hb : ∀ k, HasProgram (b k) c' m') :
    HasProgram (fun x => ∑ k, a x k • b k x) (c + w * c') (m + card K * m') := by
  obtain ⟨P, out, ea⟩ := ha
  choose Q out' eb using hb
  refine ((Call.hasProgram P out Q pos fun x => ea x ▸ sparse x).linear
    (fun v => ∑ k, out' k *ᵥ fun u => v (.inr ⟨k, u⟩)) fun u v => ?_).congr fun x => ?_
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => mulVec_add (out' k) (fun q => u (.inr ⟨k, q⟩)) fun q => v (.inr ⟨k, q⟩)
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [ea, eb, ← mulVec_smul]
    rfl

/-! ## The program `P` reads the outputs of `Q` -/

namespace Subst
variable [Finite J] (P : Program ((J → F2) × X) c m) (Q : Program X c' m') (out : Matrix J Q.Node F2)

/-- The source and each node of `P` are *callers*, with these values. -/
def caller (x : X) : Unit ⊕ P.Node → F2 := Sum.elim (fun _ => 1) (P.value (out *ᵥ Q.value x, x))

/-- The source calls first, and then the nodes in the order of their depths. -/
def turn : Unit ⊕ P.Node → ℕ := Sum.elim (fun _ => 0) fun u => P.depth u + 1

/-- The nodes are those of `P`, and a copy of `Q` for each caller, multiplied by the value of the caller. -/
def value (x : X) : P.Node ⊕ (Unit ⊕ P.Node) × Q.Node → F2 :=
  Sum.elim (P.value (out *ᵥ Q.value x, x)) fun p => caller P Q out x p.1 * Q.value x p.2

/-- There is room for a run of `Q` before each layer of `P`. -/
def depth : P.Node ⊕ (Unit ⊕ P.Node) × Q.Node → ℕ :=
  Sum.elim (fun v => P.depth v * (c' + 1) + c') fun p => turn P p.1 * (c' + 1) + Q.depth p.2

theorem next_caller (u) {d : ℕ} (le : turn P u * (c' + 1) ≤ d) {ℓ : X → F2} (hℓ : IsAffine ℓ) :
    Next (value P Q out) (depth P Q · < d) fun x => ℓ x * caller P Q out x u := by
  rcases u with u | u
  · exact (Next.source hℓ).congr fun _ => mul_one _
  · have before : P.depth u * (c' + 1) + c' < (P.depth u + 1) * (c' + 1) := by rw [Nat.succ_mul]; omega
    exact Next.edge (value := value P Q out) (earlier := (depth P Q · < d)) (Sum.inl u) hℓ (before.trans_le le)

/-- An edge of `P` whose label reads the outputs of `Q` becomes edges from the caller and from its copy of `Q`. -/
theorem next_edge (u) {v} (le : turn P u ≤ P.depth v) {ℓ : (J → F2) × X → F2} (hℓ : IsAffine ℓ) :
    Next (value P Q out) (depth P Q · < depth P Q (.inl v)) fun x => ℓ (out *ᵥ Q.value x, x) * caller P Q out x u := by
  have le := Nat.mul_le_mul_right (c' + 1) le
  obtain ⟨ℓ₁, ℓ₂, h₁, h₂, split⟩ := hℓ.exists_add
  obtain ⟨b, a, e⟩ := isAffine_iff.1 (h₁.comp (.of_additive (f := fun v => out *ᵥ v) (mulVec_add out)))
  refine ((next_caller P Q out u (le.trans (Nat.le_add_right _ c')) ((IsAffine.const b).add h₂)).add
    (.sum Finset.univ (f := fun i x => a i * value P Q out x (Sum.inr (u, i.1))) fun i => ?_)).congr fun x => ?_
  · exact .edge _ (.const (a i)) (Nat.add_lt_add_of_le_of_lt le (Q.depth_lt i.1))
  rw [split, e, add_right_comm, add_mul, Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).trans (congrArg _ (mul_comm _ _)))

theorem next (v) : Next (value P Q out) (depth P Q · < depth P Q v) (value P Q out · v) := by
  rcases v with v | ⟨u, q⟩
  · exact (P.next v).map (fun h x => h (out *ᵥ Q.value x, x)) (fun _ _ _ => rfl)
      (fun ℓ hℓ => (next_edge P Q out (.inl ()) (Nat.zero_le _) hℓ).congr fun _ => (mul_one _).symm)
      fun ℓ u hℓ hu => next_edge P Q out (.inr u) hu hℓ
  · exact (Q.next q).map (fun h x => caller P Q out x u * h x) (fun _ _ _ => mul_add _ _ _)
      (fun ℓ hℓ => (next_caller P Q out u (Nat.le_add_right _ _) hℓ).congr fun _ => mul_comm _ _)
      fun ℓ r hℓ hr => (Next.edge (.inr (u, r)) hℓ (Nat.add_lt_add_left hr _)).congr fun _ => mul_left_comm _ _ _

theorem hasProgram : HasProgram (value P Q out) ((c + 1) * (c' + 1)) ((m + 1) * (m' + 1)) := by
  refine .of_values _ (depth P Q) (next P Q out) ?_ (fun x => ?_) ?_
  · have bound {l d : ℕ} (hl : l ≤ c) (hd : d ≤ c') : l * (c' + 1) + d < (c + 1) * (c' + 1) := by
      have := Nat.mul_le_mul_right (c' + 1) hl
      rw [Nat.succ_mul]
      omega
    rintro (v | ⟨u | u, q⟩)
    exacts [bound (P.depth_lt v).le le_rfl, bound (Nat.zero_le c) (Q.depth_lt q).le,
      bound (P.depth_lt u) (Q.depth_lt q).le]
  · have callers : hammingNorm (caller P Q out x) ≤ 1 + c :=
      (Weight.sum_type _).trans_le (Nat.add_le_add hammingNorm_le_card_fintype (P.sparse _))
    exact (Weight.sum_type _).trans_le ((Nat.add_le_add (P.sparse (out *ᵥ Q.value x, x))
      (Weight.tensor_le callers fun _ => Q.sparse x)).trans (by linarith))
  · rw [card_sum, card_prod, card_sum, card_unit]
    exact (Nat.add_le_add P.card_le (Nat.mul_le_mul (Nat.add_le_add_left P.card_le 1) Q.card_le)).trans (by linarith)

end Subst

/-- **Substitution.** A program may read the outputs of another program as if they were input bits. -/
theorem HasProgram.subst [Finite J] {g : (J → F2) × X → K → F2} {f : X → J → F2} (hg : HasProgram g c m)
    (hf : HasProgram f c' m') : HasProgram (fun x => g (f x, x)) ((c + 1) * (c' + 1)) ((m + 1) * (m' + 1)) := by
  obtain ⟨P, out, eg⟩ := hg
  obtain ⟨Q, out', ef⟩ := hf
  refine ((Subst.hasProgram P Q out').linear (fun v => out *ᵥ fun u => v (.inl u))
    fun u v => mulVec_add out (fun q => u (.inl q)) fun q => v (.inl q)).congr fun x => ?_
  rw [ef, eg]
  rfl

end CipherToDecoding
