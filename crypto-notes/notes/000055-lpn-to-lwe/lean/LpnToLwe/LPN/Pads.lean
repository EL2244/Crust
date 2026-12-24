import LpnToLwe.LPN.Layers
import LpnToLwe.Circuits.Reader

/-!
# Pads with small errors

Lemma 9.2 applies the trick for columns to the rows. A row is an input `y` of a reader, so a vector is a function of
`y`. Branch on the bits of `y` along a complete tree. The copies of one gate at one depth form a *layer*, and their
coefficients are LPN samples modulo `Q`. An error `2 ^ p` in the coefficient of a gate is the same, modulo the earlier
layers, as one error on each of `2 ^ p` of its checks, and at most two of these fail in any row.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Matrix Finset

variable {Y A B ι R : Type} [CommRing R] {S k m n J : ℕ} {ε η : ℝ}

/-- The copies of the wire `w` on the branches `a`, combined with the coefficients `c a`. -/
def copies (branch : Y → A) (w : Y → R) : (A → R) →ₗ[R] Y → R := .mulRight R w ∘ₗ .funLeft R R branch

theorem copies_apply (branch : Y → A) (w : Y → R) (c : A → R) : copies branch w c = fun y => c (branch y) * w y := rfl

/-- The functions whose copies on all branches lie in `V`. -/
def onBranches (branch : Y → A) (V : Submodule R (Y → R)) : Submodule R (Y → R) :=
  ⨅ c : A → R, V.comap (LinearMap.mulLeft R fun y => c (branch y))

theorem mem_onBranches {branch : Y → A} {V : Submodule R (Y → R)} {w : Y → R} :
    w ∈ onBranches branch V ↔ ∀ c, copies branch w c ∈ V := Submodule.mem_iInf _

section
variable [Fintype Y] [Fintype A] {V V₀ : Submodule (ZMod (2 ^ J)) (Y → ZMod (2 ^ J))}

/-- The coefficient of an input wire is stored in the key. -/
theorem Masks.add_input (h : Masks S ε k η n V) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hk : 0 < k) (w : Y → ZMod (2 ^ J)) :
    ∃ V' ≥ V, Masks S ε k η (n + 1) V' ∧ w ∈ V' := by
  let f := LinearMap.toSpanSingleton (ZMod (2 ^ J)) _ w
  refine ⟨_, le_sup_left, h.add_layer f (layer := .pure (Pi.single ⟨0, hk⟩ w)) (coins := .pure ()) (small := 0)
    (large := 0) ((AffIndist.of_eq ?_).le hε) (by simp) (NoiseLevel.zero.mono hη),
    Submodule.mem_sup_right ⟨1, one_smul _ w⟩⟩
  ext φ
  simpa [linearPad, Law.ex_prod, Pi.single_apply, unif_fun, f] using
    Law.ex_pi_apply (fun _ : Fin k => unif (ZMod (2 ^ J))) ⟨0, hk⟩ fun c => φ (Pi.single ⟨0, hk⟩ w, c • w)

variable (lpn : HardLPN S ε k m η) (h0 : 0 ≤ η) (h1 : η ≤ 1)
include lpn h0 h1

/-- The layer of one gate. -/
theorem Masks.add_gate (h : Masks S (J * ε) k (J * η) n V) (hA : Fintype.card A ≤ m) {branch : Y → A} {g : Gate Y}
    (fits : g.Fits (2 ^ J) 2) (checked : g.IsChecked (onBranches branch V)) :
    Masks S (J * ε) k (J * η) (n + 1) (V ⊔ LinearMap.range (copies branch fun y => -𝟙[g.wire y])) := by
  let f := copies branch fun y => (-𝟙[g.wire y] : ZMod (2 ^ J))
  let count (p : Fin J) (y : Y) := #(range (2 ^ p.val) ∩ g.fails y)
  refine h.add_layer f (layer := law fun (H : Matrix A (Fin k) (ZMod (2 ^ J))) l => f fun a => H a l)
    (coins := (bernoulliBits A η).iid (Fin J)) (large := fun e => f (digitSum e))
    (small := fun e y => ∑ p, ((count p y * (e p (branch y)).val : ℕ) : ZMod (2 ^ J))) ?_ (fun e => ?_) fun y => ?_
  · have affine := Affine.of_hom f.toAddMonoidHom
    refine ((lpn.digits hA J).map (fun q => (fun l => f fun a => q.1 a l, f q.2))
      (.prodMk (.pi fun l p q r => affine (p.1 · l) (q.1 · l) (r.1 · l))
        (affine.comp Affine.id.snd))).congr ?_ ?_ <;> ext φ <;>
      simp only [system, linearPad, Law.ex_map, Law.ex_bind, Law.ex_prod, ex_law, ex_unif_pair,
        Law.ex_comm _ (unif (Matrix A (Fin k) (ZMod (2 ^ J)))), ← map_smul, ← map_sum, ← map_add]
    iterate 3 refine Law.ex_congr _ fun _ => ?_
    congr 4
    ext
    simp [mulVec, dotProduct, mul_comm]
  · -- The difference of the two noises is a combination of the forms `uᵢ` in the checks.
    convert V.sum_mem (t := univ) fun (p : Fin J) _ => V.sum_mem (t := range (2 ^ p.val)) fun i hi => mem_onBranches.1
      (checked i ((mem_range.1 hi).trans_le ((Nat.pow_le_pow_right two_pos p.2.le).trans fits.1))) (lift (e p)) using 1
    ext y
    simp only [f, copies_apply, digitSum, lift, Pi.sub_apply, Finset.sum_apply, sum_mul, Pi.smul_apply, smul_eq_mul,
      ← sum_sub_distrib, ← mul_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [sum_add_distrib, ind_eq (_ ∈ g.fails y), sum_ite_mem, sum_const, card_range, nsmul_eq_mul, count]
    push_cast
    ring
  · -- A row sees one noise bit for each digit, at most twice.
    rw [Law.map_map, pi_map_sum _ fun p (e : A → F2) => ((count p y * (e (branch y)).val : ℕ) : ZMod (2 ^ J))]
    refine (SmallError.sum (η := fun _ => η) _ fun p _ => ?_).mono (by simp)
    have := SmallError.bernoulli (Q := 2 ^ J) (c := count p y) h0 h1
      ((card_le_card inter_subset_right).trans (fits.2 y))
    rwa [← Law.pi_map_apply (fun _ : A => bernoulliBit η) (branch y)] at this

/-- The layers of a circuit, copied to every branch. -/
theorem Masks.add_circuit (h : Masks S (J * ε) k (J * η) n V) (hA : Fintype.card A ≤ m) {branch : Y → A}
    {gs : List (Gate Y)} (fits : ∀ g ∈ gs, g.Fits (2 ^ J) 2) (circuit : IsCircuit ∅ V₀ gs)
    (start : V₀ ≤ onBranches branch V) :
    ∃ V', Masks S (J * ε) k (J * η) (n + gs.length) V' ∧ extend V₀ gs ≤ onBranches branch V' := by
  induction gs generalizing n V V₀ with
  | nil => exact ⟨V, h, by simpa using start⟩
  | cons g gs ih =>
    rw [List.forall_mem_cons] at fits
    rw [List.length_cons, ← add_assoc, add_right_comm, ← List.singleton_append, extend_append]
    refine ih (h.add_gate lpn h0 h1 hA fits.1 fun i hi => start (withPublic_empty.le (circuit.1 i hi))) fits.2 circuit.2
      (extend_le.2 ⟨fun w hw => ?_, List.forall_mem_singleton.2 ?_⟩) <;> refine mem_onBranches.2 fun c => ?_
    · exact Submodule.mem_sup_left (mem_onBranches.1 (start hw) c)
    · exact Submodule.mem_sup_right ⟨-c, funext fun _ => neg_mul_neg _ _⟩

/-- **Lemma 9.2.** A reader for the index of a row, with gates of order 2, turns LPN into a pad with small errors. The
number `n` bounds the number of layers. -/
theorem HardLPN.hasPad [Fintype B] [DecidableEq B] [Fintype ι] (ρ : Reader (ZMod (2 ^ J)) B) (fits : ρ.Fits (2 ^ J) 2)
    (rows : Fintype.card ι ≤ 2 ^ Fintype.card B) (samples : 2 ^ Fintype.card B ≤ m) (hε : 0 ≤ ε) (hk : 0 < k) {d : ℕ}
    (layers : (Fintype.card B + 1) * ρ.size ≤ n) (hd : J * (n * k) ≤ d) :
    HasPad (2 ^ J) ι S (n * (J * ε)) d 1 (n * (J * η)) := by
  classical
  have inputs (s : Finset ρ.Input) :
      ∃ V, Masks (Q := 2 ^ J) S (J * ε) k (J * η) #s V ∧ ∀ i ∈ s, (fun y => 𝟙[ρ.input i y]) ∈ V := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⊥, .bot, by simp⟩
    | insert i s new ih =>
      obtain ⟨V, masks, old⟩ := ih
      obtain ⟨V', le, masks', mem⟩ := masks.add_input (by positivity) (by positivity) hk fun y => 𝟙[ρ.input i y]
      exact ⟨V', by rwa [card_insert_of_notMem new], (forall_mem_insert _ _ _).2 ⟨mem, fun i hi => le (old i hi)⟩⟩
  -- After branching on the bits in `s`, every branch has its own copy of the input wires.
  have tree (s : Finset B) : ∃ V, Masks S (J * ε) k (J * η) (Fintype.card ρ.Input + #s * ρ.gates.length) V ∧
      forms (ZMod (2 ^ J)) (Set.range ρ.input) ≤ onBranches (fun y : B → F2 => s.piecewise y 0) V := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨V, masks, mem⟩ := inputs univ
      exact ⟨V, by simpa using masks, forms_le.2 <| Set.forall_mem_range.2 fun i => mem_onBranches.2 fun c => by
        simpa [copies_apply, Pi.smul_def] using V.smul_mem (c 0) (mem i (mem_univ i))⟩
    | insert r s new ih =>
      obtain ⟨V, masks, frames⟩ := ih
      obtain ⟨V', masks', gates⟩ := masks.add_circuit lpn h0 h1 (by simpa using samples) fits ρ.isCircuit frames
      refine ⟨V', by rwa [card_insert_of_notMem new, Nat.succ_mul, ← add_assoc],
        forms_le.2 <| Set.forall_mem_range.2 fun i => mem_onBranches.2 fun c => ?_⟩
      convert add_mem (mem_onBranches.1 (gates (le_extend (mem_forms ⟨i, rfl⟩))) fun a => c (Function.update a r 0))
        (mem_onBranches.1 (gates (ρ.products i r))
          fun a => c (Function.update a r 1) - c (Function.update a r 0)) using 1
      ext y
      simp only [copies_apply, Pi.add_apply, piecewise_insert]
      rcases F2.eq_zero_or_one (y r) with h | h <;> simp [h, sub_mul]
  -- By (Constant), the leaves give every vector.
  obtain ⟨V, masks, leaves⟩ := tree univ
  obtain rfl : V = ⊤ := eq_top_iff.2 fun v _ => by simpa [copies_apply] using mem_onBranches.1 (leaves ρ.constant) v
  obtain ⟨row⟩ : Nonempty (ι ↪ (B → F2)) := Function.Embedding.nonempty_of_card_le (by simpa using rows)
  have few : Fintype.card ρ.Input + #(univ : Finset B) * ρ.gates.length ≤ n := by
    rw [card_univ]; rw [Reader.size] at layers; nlinarith [Nat.zero_le (Fintype.card B * Fintype.card ρ.Input)]
  exact (masks.hasPad row (le_trans (by gcongr) hd)).mono (by gcongr) (by gcongr)

end
end LpnToLwe
