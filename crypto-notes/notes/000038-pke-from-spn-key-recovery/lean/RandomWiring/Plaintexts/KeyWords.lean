import RandomWiring.Plaintexts.Collisions

/-!
# What the two targets reveal

The lower target reveals the key words below an observable node (Lemma 13.3). The upper target reveals the key words at
the inputs of a node of the first round (Lemma 13.4).
-/

noncomputable section
namespace RandomWiring
open Complexity Function Network

variable {F : Type} [Words F] {a h : ℕ} {N : Network F a h} {κ κ' : RoundKeys F a h}

/-! ## The lower target -/

/-- **Lemma 13.3,** without its circuit, for which a table will do. Let each plaintext word below the wire `v` at level
`L` have only one path to `τ`. Then the values of `τ` on the plaintexts with two nonzero words below `v` determine all
key words below `v`. -/
theorem agreeOn_cone_of_target (adm : Admissible N.S N.M) {L n ℓ : ℕ} {v τ : Position a h} (level : ℓ = L + n)
    (stem : N.W.Below n v τ) (one : ∀ u, N.W.Below L u v → N.W.OnePath ℓ u τ)
    (same : ∀ u u', N.W.Below L u v → N.W.Below L u' v →
      N.response κ 0 ℓ τ u u' (κ 0) = N.response κ' 0 ℓ τ u u' (κ' 0)) : AgreeOn (N.W.cone L v) κ κ' := by
  induction L generalizing n v with
  | zero => simp [AgreeOn, Wiring.cone]
  | succ L ih =>
    have up {j u} (below : N.W.Below L u (N.W (v.1, j))) : N.W.Below (L + 1) u v :=
      let ⟨ω, length, ends⟩ := below
      ⟨j :: ω, congrArg (· + 1) length, ends⟩
    have leaf (j : Fin a) : ∃ u, N.W.Below L u (N.W (v.1, j)) := ⟨_, List.replicate L j, List.length_replicate, rfl⟩
    refine Wiring.agreeOn_cone_succ.2 fun j => ?_
    -- The key words below input `j` are known, so the value of that input is known up to its own key word.
    have lower : AgreeOn (N.W.cone L (N.W (v.1, j))) κ κ' :=
      ih (n := n + 1) (by omega) ((N.W.below_down v [j]).trans stem) (fun u below => one u (up below))
        fun u u' below below' => same u u' (up below) (up below')
    obtain ⟨j', ne⟩ := Fintype.exists_ne_of_one_lt_card (by simpa using Nat.lt_of_succ_lt adm.three_le) j
    obtain ⟨u, left⟩ := leaf j
    obtain ⟨u', right⟩ := leaf j'
    have meet : N.W.Meet ℓ τ u u' L v j := ⟨one u (up left), one u' (up right), ⟨n, level, stem⟩, left, j', ne, right⟩
    refine ⟨(sub_eq_zero.1 (eq_zero_of_meet (κ := κ) (κ' := κ') (ℓ := 0) (s := κ 0) (s' := κ' 0) adm meet
      (fun δ => ?_) fun δ δ' => ?_)).symm, lower⟩
    · simpa only [encrypt_eq_rounds (zero_add L), encrypt_zero] using encrypt_congr_cone (x := Pi.single u δ) lower
    · rw [same u u' (up left) (up right)]

/-! ## The upper target -/

/-- The three paths of Figure 5. The node of column `ν` in round 1 has one path to the wire `w` at level `J`. The
injection wire `u` at level `L` joins this path one node before `w`, and `u'` joins it at the node that writes `w`. Both
have only one path to the target `τ` at level `ℓ`. -/
structure Wiring.Approach (W : Wiring a h) (L J ℓ : ℕ) (τ : Position a h) (ν : Fin h) (w u u' : Position a h) :
    Prop where
  levels : 0 < L ∧ L + 2 ≤ J ∧ J ≤ ℓ
  stem : W.Below (ℓ - J) w τ
  one : W.OnePath (ℓ - L) u τ
  one' : W.OnePath (ℓ - L) u' τ
  paths : ∃ (i j i' j' : Fin a) (ρ : List (Fin a)), i' ≠ i ∧ j' ≠ j ∧ ρ.length + 3 = J ∧
    (∀ ω : List (Fin a), ω.length = J - 1 → ((W.down w ω).1 = ν ↔ ω = i :: j :: ρ)) ∧
    W.Below (J - 2 - L) u (W.down w [i, j']) ∧ W.Below (J - 2 - L) u' (W.down w [i', j'])

variable {L J ℓ : ℕ} {τ w u u' : Position a h} {ν : Fin h}

/-- **Lemma 13.4.** Let two plaintexts differ below `w` only at the inputs of `ν`. The injected differences have the
same collisions at the target for both if and only if one particular output of `ν` is the same for both. -/
theorem Wiring.Approach.sameCollisions_iff (approach : N.W.Approach L J ℓ τ ν w u u') (adm : Admissible N.S N.M) :
    ∃ o, ∀ (κ : RoundKeys F a h) (x x' : State F a h), (∀ v, N.W.Below J v w → (N.W.symm v).1 ≠ ν → x v = x' v) →
      (SameCollisions (N.response κ L (ℓ - L) τ u u' (N.encrypt κ L x))
        (N.response κ L (ℓ - L) τ u u' (N.encrypt κ L x')) ↔ N.encrypt κ 1 x (ν, o) = N.encrypt κ 1 x' (ν, o)) := by
  obtain ⟨⟨L_pos, low, high⟩, stem, one, one', i, j, i', j', ρ, i_ne, j_ne, long, path, left, right⟩ := approach
  obtain ⟨k, hk⟩ : ∃ k, J - 2 - L = k := ⟨_, rfl⟩
  rw [hk] at left right
  have up {i j v} (below : N.W.Below k v (N.W.down w [i, j])) : N.W.Below (k + 1) v (N.W (w.1, i)) :=
    let ⟨ω, length, ends⟩ := below
    ⟨j :: ω, congrArg (· + 1) length, ends⟩
  have meet : N.W.Meet (ℓ - L) τ u u' (k + 1) w i := ⟨one, one', ⟨ℓ - J, by omega, stem⟩, up left, i', i_ne, up right⟩
  have column : (N.W.down w (i :: j :: ρ)).1 = ν := (path _ (by simp; omega)).2 rfl
  refine ⟨(N.W.down w (i :: j :: ρ)).2, fun κ x x' agree => ?_⟩
  rw [show (ν, (N.W.down w (i :: j :: ρ)).2) = N.W.down w (i :: j :: ρ) from Prod.ext column.symm rfl]
  -- After one round, the two states differ below `w` at most at the end of the path.
  have first (ω : List (Fin a)) (length : ω.length = J - 1) (ne : ω ≠ i :: j :: ρ) :
      N.encrypt κ 1 x (N.W.down w ω) = N.encrypt κ 1 x' (N.W.down w ω) := by
    have inputs (m) : x (N.W ((N.W.down w ω).1, m)) = x' (N.W ((N.W.down w ω).1, m)) :=
      agree _ ⟨ω ++ [m], by simp; omega, by simp [Wiring.down_append]⟩ (by simpa [path ω length] using ne)
    simp only [encrypt, Network.round, Pi.add_apply, inputs]
  have from_one (x : State F a h) (t t') (level : L + t = 1 + t') :
      N.rounds κ L t (N.encrypt κ L x) = N.rounds κ 1 t' (N.encrypt κ 1 x) := by
    rw [← encrypt_eq_rounds level, encrypt_eq_rounds (ℓ := 1) rfl]
  constructor
  · intro same
    have middle : N.W.Below (ℓ - J + 1) (N.W (w.1, i)) τ := (N.W.below_down w [i]).trans stem
    have misses {m} (ne : m ≠ j') : ¬N.W.Below k u (N.W ((N.W (w.1, i)).1, m)) :=
      one.not_below middle (by omega) left ne
    -- The node before `w` sees the plaintext only at its input `j`, and the injected word only at its input `j'`.
    have zero := eq_zero_of_meet adm meet (same := same)
      (d := N.M (N.W (w.1, i)).2 j * (N.S (N.rounds κ L k (N.encrypt κ L x') (N.W ((N.W (w.1, i)).1, j))) -
        N.S (N.rounds κ L k (N.encrypt κ L x) (N.W ((N.W (w.1, i)).1, j))))) fun δ => by
      refine eq_add_of_sub_eq' ((rounds_succ_sub j fun m ne => rounds_congr ?_).trans ?_)
      · rintro _ ⟨ω, length, rfl⟩
        simp only [Pi.add_apply, add_left_inj]
        refine encrypt_congr (ℓ := 1) (t := L - 1) (by omega) ?_
        rintro _ ⟨ω', length', rfl⟩
        simpa [Wiring.down_append] using (first (i :: m :: (ω ++ ω')) (by simp; omega) (by simp [ne])).symm
      · simp only [rounds_add_single (misses j_ne.symm)]
    have same_input := N.S.injective (sub_eq_zero.1 ((mul_eq_zero.1 zero).resolve_left (adm.mds.ne_zero _ _)))
    rw [from_one x k ρ.length (by omega), from_one x' k ρ.length (by omega)] at same_input
    refine (rounds_eq_iff_of_through (t := 0) adm.mds ρ (zero_add _).symm fun ω length differ => ?_).1 same_input.symm
    obtain rfl : ω = ρ := by_contra fun ne => differ (first (i :: j :: ω) (by simp; omega) (by simp [ne]))
    exact List.prefix_refl _
  · intro same_output δ δ'
    have at_w (δ) : N.response κ L (k + 1 + 1) w u u' (N.encrypt κ L x) δ =
        N.response κ L (k + 1 + 1) w u u' (N.encrypt κ L x') δ := by
      refine rounds_congr fun v below => ?_
      simp only [Pi.add_apply, add_left_inj]
      refine encrypt_congr (ℓ := 1) (t := L - 1) (by omega) fun v' below' => ?_
      obtain ⟨ω, length, rfl⟩ := below'.trans below
      by_cases on_path : ω = i :: j :: ρ
      · exact on_path ▸ same_output
      · exact first ω (by omega) on_path
    rw [sameCollisions_meet adm.mds meet, sameCollisions_meet adm.mds meet, at_w, at_w]

/-- Below `w`, the plaintext `x z` has the words `z` at the inputs of `ν` and zeros elsewhere. -/
def Wiring.Isolates (W : Wiring a h) (J : ℕ) (w : Position a h) (ν : Fin h) (x : (Fin a → F) → State F a h) : Prop :=
  ∀ z v, W.Below J v w → x z v = if (W.symm v).1 = ν then z (W.symm v).2 else 0

theorem Wiring.Approach.input_below {W : Wiring a h} (approach : W.Approach L J ℓ τ ν w u u') (m : Fin a) :
    W.Below J (W (ν, m)) w := by
  obtain ⟨i, j, -, -, ρ, -, -, long, path, -⟩ := approach.paths
  refine ⟨i :: j :: ρ ++ [m], by simp; omega, ?_⟩
  rw [W.down_append, W.down_cons _ m, (path (i :: j :: ρ) (by simp; omega)).2 rfl]
  rfl

/-- The values of the upper target determine the key words at the inputs of `ν`. This holds although nothing is known
about the plaintexts outside the part below `w`. -/
theorem Wiring.Approach.key_eq (approach : N.W.Approach L J ℓ τ ν w u u') (adm : Admissible N.S N.M)
    {x x' : (Fin a → F) → State F a h} (isolates : N.W.Isolates J w ν x) (isolates' : N.W.Isolates J w ν x')
    (same : ∀ z, N.response κ L (ℓ - L) τ u u' (N.encrypt κ L (x z)) =
      N.response κ' L (ℓ - L) τ u u' (N.encrypt κ' L (x' z))) (j : Fin a) : κ 0 (N.W (ν, j)) = κ' 0 (N.W (ν, j)) := by
  obtain ⟨o, collisions⟩ := approach.sameCollisions_iff adm
  have output (κ : RoundKeys F a h) {x : (Fin a → F) → State F a h} (isolates : N.W.Isolates J w ν x) (z z') :
      ∑ j, N.M o j * N.S (z j + κ 0 (N.W (ν, j))) = ∑ j, N.M o j * N.S (z' j + κ 0 (N.W (ν, j))) ↔
        SameCollisions (N.response κ L (ℓ - L) τ u u' (N.encrypt κ L (x z)))
          (N.response κ L (ℓ - L) τ u u' (N.encrypt κ L (x z'))) := by
    have inputs (z m) : x z (N.W (ν, m)) = z m := by simpa using isolates z _ (approach.input_below m)
    rw [collisions κ _ _ fun v below ne => by simp only [isolates _ v below, ite_eq_right ne]]
    simp only [encrypt, Network.round, Pi.add_apply, inputs, add_left_inj]
  refine congrFun (adm.eq_of_sameCollisions (i := o) (d := fun j => κ 0 (N.W (ν, j)))
    (d' := fun j => κ' 0 (N.W (ν, j))) fun z z' => ?_) j
  rw [output κ isolates, output κ' isolates', same, same]

end RandomWiring
