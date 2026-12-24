import OneHardCode.Blocks.Amplification
import OneHardCode.Blocks.Decoding

/-!
# A uniform code of low rate (Stages 1 and 2)

Apply many parity-check matrices to one secret. Each cuts the secret into blocks in its own way, and after each the secret is changed
by an error that is sparse for that cut. The error masks its own equations. It disturbs only a few of the later ones, because two
cuts have little overlap. Amplification with this code gives a uniform matrix with many more equations than unknowns.
-/

noncomputable section
namespace OneHardCode
open Complexity Matrix Fintype Function

/-- `j` ways to arrange the set `Z` as a table with rows `Θ` and columns `I`. A column of one meets few rows of a later one:
at most `total`, summed over all pairs. -/
structure Design (Θ I Z : Type) (j total : ℕ) where
  table : Fin j → Θ × I ≃ Z
  overlap : Fin j → Fin j → ℕ
  meets : ∀ i i' r, ∃ S : Finset Θ, S.card ≤ overlap i i' ∧ ∀ θ, ((table i).symm (table i' (θ, r))).1 ∈ S
  small : ∑ i, ∑ i' with i' < i, overlap i i' ≤ total

/-- The row of a string consists of one bit from each of its `l` segments. Random choices of these bits have little overlap. -/
theorem exists_design (κ : Type) [Fintype κ] (l j : ℕ) {m : ℕ} (mean : (1 + 1 / (card κ + 1) : ℝ) ^ l ≤ m) :
    Nonempty (Design (Fin l → F2) (Fin l → κ → F2) (Fin l → Option κ → F2) j (j * (j * m))) := by
  classical
  let overlap (Q Q' : Fin l → Option κ) : ℕ := ∏ x, if Q x = Q' x then 2 else 1
  have average (Q') : ((unif (Fin l → Option κ)).ex fun Q => overlap Q Q') ≤ m := by
    have one (o : Option κ) : ((unif _).ex fun o' => if o' = o then 2 else 1) = 1 + 1 / (card κ + 1 : ℝ) := by
      rw [Law.ex_ite, pr_unif_eq, card_option]; push_cast; ring
    simp only [overlap]
    push_cast
    rw [ex_unif_prod fun x o => if o = Q' x then 2 else 1]
    simpa only [one, Finset.prod_const, Finset.card_univ, card_fin] using mean
  obtain ⟨Q, best⟩ := (unif (Fin j → Fin l → Option κ)).exists_le_ex fun Q => ∑ i, ∑ i' with i' < i, (overlap (Q i) (Q i') : ℝ)
  let table (Q : Fin l → Option κ) : (Fin l → F2) × (Fin l → κ → F2) ≃ (Fin l → Option κ → F2) :=
    { toFun p x o := (Equiv.swap none (Q x) o).elim (p.1 x) (p.2 x)
      invFun z := (fun x => z x (Q x), fun x k => z x (Equiv.swap none (Q x) (some k)))
      left_inv p := by simp
      right_inv z := funext fun x => funext <| (Equiv.swap none (Q x)).surjective.forall.2 fun o => by cases o <;> simp }
  refine ⟨fun i => table (Q i), fun i i' => overlap (Q i) (Q i'), fun i i' r =>
    ⟨piFinset fun x => if Q i x = Q i' x then Finset.univ else {table (Q i') (0, r) x (Q i x)}, ?_,
      fun θ => mem_piFinset.2 fun x => ?_⟩, ?_⟩
  · simp only [card_piFinset, apply_ite Finset.card, Finset.card_univ, ZMod.card, Finset.card_singleton, overlap, le_rfl]
  · split_ifs with e
    · exact Finset.mem_univ _
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 fun h : Equiv.swap none (Q i' x) (Q i x) = none =>
      e (by simpa using congrArg (Equiv.swap none (Q i' x)) h)
    exact Finset.mem_singleton.2 (show Option.elim _ _ _ = Option.elim _ _ _ by rw [hk]; rfl)
  · refine (Nat.cast_le (α := ℝ)).1 ?_
    push_cast
    refine best.trans ?_
    simp only [Law.ex_sum]
    refine (Finset.sum_le_sum (g := fun _ => (j * m : ℝ)) fun i _ => ?_).trans (by simp)
    rw [Finset.sum_filter]
    refine (Finset.sum_le_sum (g := fun _ => (m : ℝ)) fun i' _ => ?_).trans (by simp)
    split_ifs with lt
    · rw [unif_fun, Law.iid, Law.ex_pi_update _ i]
      exact Law.ex_le_const _ fun Q => by simpa only [update_self, update_of_ne lt.ne] using average (Q i')
    · positivity

variable {Ω R R' Θ I I' Z B C Q : Type} [Fintype R] [Fintype R'] [Fintype Θ] [Fintype I] [Fintype I']
  [Fintype Z] [Fintype B] [Fintype C] [Fintype Q] {j total u u' g : ℕ} {ε : ℝ}

theorem Fresh.pseudorandom {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Finite X] [Finite Y] {ρ : Law Ω} {f : Ω → X → Y}
    (h : Fresh ε ρ f) : Pseudorandom ε ((unif X).prod ρ) (fun p => p.1) fun p => f p.2 p.1 := Near.congr h (by reorder) (by reorder)

namespace Design
variable (D : Design Θ I Z j total)

/-- The secret in the blocks of the table `i`. -/
def cut (i : Fin j) (S : Matrix (Z × B) C F2) (r : I) : Matrix B (Θ × C) F2 := .of fun x c => S (D.table i (c.1, r), x) c.2

/-- The inverse rearrangement. -/
def uncut (i : Fin j) (W : I → Matrix B (Θ × C) F2) : Matrix (Z × B) C F2 :=
  .of fun z c => W ((D.table i).symm z.1).2 z.2 (((D.table i).symm z.1).1, c)

/-- All syndromes in one matrix, with a set of rows for each table and each of its rows. -/
def stack (Y : Fin j → Matrix R (Θ × C) F2) : Matrix ((Fin j × Θ) × R) C F2 := .of fun x c => Y x.1.1 x.2 (x.1.2, c)

open Classical in
/-- The generator matrix of the code applies `A i` to each row of the table `i`. -/
def generator (A : Fin j → I → Matrix R B F2) : Matrix ((Fin j × Θ) × R) (Z × B) F2 :=
  .of fun x z => if ((D.table x.1.1).symm z.1).1 = x.1.2 then A x.1.1 ((D.table x.1.1).symm z.1).2 x.2 z.2 else 0

/-- What the errors of the earlier tables add to each syndrome. -/
def noise (A : Fin j → I → Matrix R B F2) (W : Fin j → I → Matrix B (Θ × C) F2) : Matrix ((Fin j × Θ) × R) C F2 :=
  stack fun i => dot (A i) (D.cut i (∑ i' with i' < i, D.uncut i' (W i')))

theorem generator_mul (A : Fin j → I → Matrix R B F2) (S : Matrix (Z × B) C F2) :
    D.generator A * S = stack fun i => dot (A i) (D.cut i S) := by
  ext x c
  rw [Matrix.mul_apply, Fintype.sum_prod_type, ← (D.table x.1.1).sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single x.1.2 (by simp +contextual [generator]) (by simp)]
  simp [generator, stack, cut, dot, Matrix.sum_apply, Matrix.mul_apply]

/-- The secret that the table `i` sees, in terms of the last secret `S`. -/
def secret (S : Matrix (Z × B) C F2) (W : Fin j → I → Matrix B (Θ × C) F2) (i : Fin j) : I → Matrix B (Θ × C) F2 :=
  W i + D.cut i (S + ∑ i' with i < i', D.uncut i' (W i'))

/-- The error `W i` occurs only in the syndromes up to the `i`-th. So they can be replaced in order. -/
theorem syndromes_pseudorandom {μ : Law (I → Matrix B (Θ × C) F2)} (hard : Hard R μ ε) (S : Matrix (Z × B) C F2) :
    Pseudorandom (card (Fin j) * ε) ((unif (Fin j → I → Matrix R B F2)).prod (μ.iid (Fin j))) (fun p => p.1)
      fun p i => dot (p.1 i) (D.secret S p.2 i) := by
  refine .chain Fin.val fun i => ?_
  rw [Law.iid, ← Law.pi_resample_one _ i]
  refine .bind_right _ fun W _ => ?_
  have later (k V) (le : i ≤ k) :
      D.secret S (update W i V) k = update W i V k + D.cut k (S + ∑ i' with k < i', D.uncut i' (W i')) :=
    congrArg (fun E => _ + D.cut k (S + E))
      (Finset.sum_congr rfl fun i' h => by rw [update_of_ne (le.trans_lt (Finset.mem_filter.1 h).2).ne'])
  have own := (Fresh.pullback hard (fun A : Fin j → I → Matrix R B F2 => A i) (fun _ _ => rfl) fun H => ⟨fun _ => H, rfl⟩)
  refine (own.pseudorandom.add (Y' := fun p => dot (p.1 i) (D.secret S (update W i p.2) i))
    (σ' := fun p => (p.1, fun k => if k ≠ i ∧ i.1 ≤ k.1 then dot (p.1 k) (D.secret S W k) else 0))
    (fun p => dot (p.1 i) (D.cut i (S + ∑ i' with i < i', D.uncut i' (W i'))))
    (fun p => by rw [later _ _ le_rfl, update_self, dot_add]) (by affine [add_dot]) (by affine [add_dot])).of_eq
    (each% (unif (Fin j → I → Matrix R B F2)) fun A _ => μ.map_congr fun V => Prod.ext (Prod.ext rfl (funext fun k => ?_)) rfl)
  refine ite_congr rfl (fun h => ?_) fun _ => rfl
  rw [later _ _ h.2, update_of_ne h.1, secret]

/-- In terms of the first secret, the syndromes are a noisy codeword. -/
theorem syndromes_eq (A : Fin j → I → Matrix R B F2) (W : Fin j → I → Matrix B (Θ × C) F2) (S : Matrix (Z × B) C F2) :
    stack (fun i => dot (A i) (D.secret S W i)) = D.generator A * (S + ∑ i, D.uncut i (W i)) + D.noise A W := by
  rw [generator_mul]
  refine congrArg stack (funext fun i => Eq.trans (congrArg _ ?_) (dot_add _ _ _) :
    _ = fun i => dot (A i) (D.cut i (S + ∑ i, D.uncut i (W i))) + dot (A i) (D.cut i (∑ i' with i' < i, D.uncut i' (W i'))))
  have three (E : Fin j → Matrix (Z × B) C F2) : ∑ i, E i = ∑ i' with i' < i, E i' + E i + ∑ i' with i < i', E i' := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (· < i), add_assoc, ← Finset.sum_insert (f := E) (by simp)]
    exact congrArg _ (Finset.sum_congr (by ext k; simp; omega) fun _ _ => rfl)
  have back : D.cut i (D.uncut i (W i)) = W i := by ext; simp [cut, uncut]
  have linear (X Y : Matrix (Z × B) C F2) : D.cut i (X + Y) = D.cut i X + D.cut i Y := rfl
  simp only [secret, three, linear, back]
  cancel_pairs

/-- **Stage 1.** The noisy codewords look uniform. -/
theorem pseudorandom {μ : Law (I → Matrix B (Θ × C) F2)} (hard : Hard R μ ε) :
    Pseudorandom (j * ε) ((unif (Fin j → I → Matrix R B F2)).prod ((μ.iid (Fin j)).prod (unif (Matrix (Z × B) C F2))))
      (fun p => p.1) fun p => D.generator p.1 * p.2.2 + D.noise p.1 p.2.1 := by
  have chain := D.syndromes_pseudorandom hard
  have uniform : law (stack (j := j) (R := R) (Θ := Θ) (C := C)) = unif _ :=
    law_onto (fun Y => ⟨fun i => .of fun r c => Y ((i, c.1), r) c.2, rfl⟩) ((AffineIn.refl _).additive _ fun _ _ => rfl)
  rw [card_fin] at chain
  refine (Near.bind (unif (Matrix (Z × B) C F2)) fun S _ => Near.map (chain S) fun x => (x.1, stack x.2)).congr ?_ ?_
  · exact each% (unif (Fin j → I → Matrix R B F2)) fun A _ => each% (μ.iid (Fin j)) fun W _ =>
      (law_congr fun S => congrArg (Prod.mk A) (D.syndromes_eq A W S)).trans
        (law_shift _ fun S => (A, D.generator A * S + D.noise A W))
  · unfold law
    rw [← uniform]
    reorder

/-- The noise meets few sets of rows, because the tables have little overlap. -/
theorem noise_sparse {W : Fin j → I → Matrix B (Θ × C) F2} (sparse : ∀ i, BlockSparse u (W i)) :
    ∃ S : Finset (Fin j × Θ), S.card ≤ u * total ∧ ∀ x ∉ S, ∀ (A : Fin j → I → Matrix R B F2) r c, D.noise A W (x, r) c = 0 := by
  classical
  choose active few zero using fun i => (sparse i).2
  choose rows short meets using D.meets
  refine ⟨Finset.univ.biUnion fun i => (Finset.univ.filter (· < i)).biUnion fun i' =>
      (active i').biUnion fun r => (rows i i' r).image (i, ·),
    le_trans ?_ (Nat.mul_le_mul_left u D.small), fun x outside A ρ c => ?_⟩
  · simp only [Finset.mul_sum]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i' _ => ?_))
    exact (Finset.card_biUnion_le_card_mul _ _ _ fun r _ => Finset.card_image_le.trans (short i i' r)).trans
      (Nat.mul_le_mul_right _ (few i'))
  have quiet (r b) : D.cut x.1 (∑ i' with i' < x.1, D.uncut i' (W i')) r b (x.2, c) = 0 := by
    simp only [cut, uncut, of_apply, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun i' before => ?_
    obtain ⟨⟨θ', r'⟩, e⟩ := (D.table i').surjective (D.table x.1 (x.2, r))
    rw [← e, Equiv.symm_apply_apply, zero i' r' fun h => outside ?_]
    · rfl
    exact Finset.mem_biUnion.2 ⟨x.1, by simp, Finset.mem_biUnion.2 ⟨i', before, Finset.mem_biUnion.2 ⟨r', h,
      Finset.mem_image.2 ⟨x.2, by simpa [e] using meets x.1 i' r' θ', rfl⟩⟩⟩⟩
  simp only [noise, stack, of_apply, dot, Matrix.sum_apply, Matrix.mul_apply, quiet, mul_zero, Finset.sum_const_zero]

end Design

/-- Uniform equations in the unknowns `N`, in sets of rows `R` that are indexed by `J`, look uniform with some noise in at most
`w` sets. -/
def FewNoisySets (J R N : Type) [Fintype J] [Fintype R] [Fintype N] (w : ℕ) (ε : ℝ) : Prop :=
  ∃ ρ : Law ((N → F2) × (J → R → F2)), (∀ p ∈ ρ.support, ∃ S : Finset J, S.card ≤ w ∧ ∀ j ∉ S, p.2 j = 0) ∧
    Fresh ε ρ fun p (A : J → Matrix R N F2) j => A j *ᵥ p.1 + p.2 j

/-- **Stage 2.** A second instance of block decoding, amplified by the code of Stage 1, has a uniform matrix. -/
theorem Design.fewNoisySets [Nonempty Q] (D : Design Θ I Z j total) (first : HardErrors R I B (Θ × C) u ε)
    (second : HardErrors R' I' C Q u' ε) (room : card (Z × B) + (u' * card C + card Q + g) ≤ card R') (small : 1 / 2 ^ g ≤ ε) :
    FewNoisySets (Fin j × Θ) R (I' × C) (u' * (u * total)) (2 * (card I' * (j * ε)) + 3 * ε) := by
  classical
  obtain ⟨μ, sparse, first⟩ := first
  obtain ⟨μ', sparse', second⟩ := second
  obtain ⟨q⟩ := ‹Nonempty Q›
  have linear (W) : Affine fun A : Fin j → I → Matrix R B F2 => D.noise (C := C) A W := by unfold noise; affine [add_dot]
  have code := (D.pseudorandom first).iid (σ := fun A => A)
    (Y := fun A (c : _ × Matrix (Z × B) C F2) => D.generator A * c.2 + D.noise A c.1) I'
    (by simp only [generator_mul]; affine [add_dot])
  rw [Law.iid, Law.pi_prod, ← unif_pi] at code
  have tall := second.amplify (σ := fun A => A) (G := D.generator) (noise := D.noise) (ρ := unif _) (κ := μ.iid (Fin j))
    (fun W h => (sparse' W h).2) linear code room small
  refine ⟨(μ'.prod ((unif _).prod ((μ.iid (Fin j)).iid I'))).map fun p =>
    (fun x => p.1 x.1 x.2 q, fun x r => dot (fun i => D.noise (R := R) p.2.1 (p.2.2 i)) p.1 (x, r) q), fun _ h => ?_, ?_⟩
  · rw [Law.mem_support_map] at h
    obtain ⟨⟨W, A, E⟩, h, rfl⟩ := h
    simp only [Law.mem_support_prod, Law.mem_support_pi] at h
    obtain ⟨-, S, few, zero⟩ := sparse' W h.1
    choose sets short quiet using fun i => D.noise_sparse (R := R) fun k => sparse _ (h.2.2 i k)
    refine ⟨S.biUnion sets, (Finset.card_biUnion_le_card_mul _ _ _ fun i _ => short i).trans (Nat.mul_le_mul_right _ few),
      fun x outside => funext fun r => ?_⟩
    simp only [dot, Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [quiet i x fun h => outside (Finset.mem_biUnion.2 ⟨i, hi, h⟩)]
    · simp [zero i hi]
  · refine Near.congr ((tall.image (fun Y (x : Fin j × Θ) (r : R) => Y (x, r) q) (fun _ => 0)
      fun y => ⟨.of fun x _ => y x.1 x.2, rfl⟩).pullback
      (fun (A : Fin j × Θ → Matrix R (I' × C) F2) i => .of fun x c => A x.1 x.2 (i, c)) (fun _ _ => rfl)
      fun H => ⟨fun x => .of fun r y => H y.1 (x, r) y.2, rfl⟩)
      (each% (μ'.prod _) fun p _ => law_congr fun A => congrArg (Prod.mk A) ?_) rfl
    ext x r
    simp [dot, Matrix.sum_apply, Matrix.mul_apply, mulVec, dotProduct, Fintype.sum_prod_type]

end OneHardCode
