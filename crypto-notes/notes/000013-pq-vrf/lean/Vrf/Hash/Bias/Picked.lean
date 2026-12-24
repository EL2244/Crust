import Vrf.Hash.Bias.Main
import Vrf.Hash.Bias.Statement.Picked
/-! # The bounds on bias hold where accounts pick their names -/
noncomputable section
namespace Vrf.Hash.Bias
open Classical Common Quantum Quantum.Textbook Vrf.Core
open scoped ENNReal
theorem keyOf_mem {Name Key : Type} {a : ℕ} {r : Fin a → Name × Key} {n pk} (h : keyOf r n = some pk) : ∃ j, (r j).2 = pk := by
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_of_find?_eq_some hz)
  exact ⟨j, rfl⟩
section
variable {X Y Key In Proof : Type} [Fintype Y] [Nonempty Y] [Fintype In]
  {verify : Key → In → Proof → Program X Y (Option Y)} {P : Paths X Y Key In} {v : ℕ} {γ : ℝ} (ok : P.Ok γ)
  (hV : ∀ pk i π, P.Checks v (fun _ : Unit => some (pk, i)) ((fun y => (y.map ((), ·)).toList) <$> verify pk i π))
include ok hV
theorem picked_of (lt : Late) : Picked ⟨Key, In, Y, Proof, verify⟩ v (1 / Fintype.card Y + γ) := by
  intro Name account beacon a t k W ε hε hW
  let key (f : (Fin a → Name × Key) × (Fin t → Node)) (i : In) := if ∃ j, beacon i = f.2 j then keyOf f.1 (account i) else none
  let place (f : (Fin a → Name × Key) × (Fin t → Node)) (i : In) := (key f i).map (·, i)
  have pl {f i u} (h : u ∈ place f i) : (∃ j, beacon i = f.2 j) ∧ (∃ j, (f.1 j).2 = u.1) ∧ u.2 = i := by
    obtain ⟨pk, g, rfl⟩ := Option.map_eq_some_iff.1 h
    by_cases c : ∃ j, beacon i = f.2 j
    · exact ⟨c, keyOf_mem ((if_pos c).symm.trans g), rfl⟩
    · cases (if_neg c).symm.trans g
  have b := lt X Y Key In In (Fin k → In × Proof) _ _ P (fun _ => unif (Fin t → Node)) place
    (fun f => accepted ⟨Key, In, Y, Proof, verify⟩ (key f) (k := k)) W (k * v) a γ (t / 2 ^ 256) ok (fun f l => ?_)
    (fun f l l' u h h' => (pl h).2.2.symm.trans (pl h').2.2)
    (fun f => ⟨Finset.univ.image fun j => (f j).2, Finset.card_image_le.trans (by simp), fun b l u h => by
      simpa using (pl h).2.1⟩) (fun f u => ?_) (by positivity)
  · have al A := allowed_le (X := X) (Show := Fin k → In × Proof) (β := fun _ => unif (Fin t → Node)) (W := W) hε
      (fun keys => (mean_unif_prod fun u => ind (Meets (W (keys, u.1)) u.2)).symm.trans_le ((pr_le_iff hε).1 (hW keys))) A
    refine ⟨fun A q h => ?_, fun A q d n h => ?_⟩
    · have := (b.1 A q h).mono le_rfl (al A)
      simp only [Within, Bool.false_eq_true, if_false] at this
      refine this.trans (le_of_eq ?_); push_cast; ring
    · have := (b.2 A q d n h).mono le_rfl (al _)
      simp only [Within, if_true] at this
      refine this.trans ?_
      obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℝ) = (q + n : ℕ) + k * v + a := ⟨q + n + k * v + a, by push_cast; rfl⟩
      simp only [Nat.cast_mul, ← hN]
      have : √(N * (t / 2 ^ 256) : ℝ) ≤ t * N / 2 ^ 128 := Real.sqrt_le_iff.2 ⟨by positivity, by
        have : ((t * N : ℕ) : ℝ) ≤ (t * N : ℕ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero _
        rw [div_pow, ← pow_mul, ← mul_div_assoc]; push_cast at this
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)⟩
      rw [show (t * (2 * N / 2 ^ 128) : ℝ) = 2 * (t * N / 2 ^ 128) by ring]; linarith
  · refine (Paths.Checks.each (V := fun j => (key f (l j).1).elim (pure []) fun pk => one verify (l j).1 pk (l j).1 (l j).2)
      fun j => ?_).congr fun H => congrArg _ ?_
    · cases e : key f (l j).1 with
      | none => exact .nil
      | some pk => exact checks_one hV (place := place f) (by simp only [place, e]; rfl) _
    · have : (fun j => (key f (l j).1).elim (pure []) fun pk => one verify (l j).1 pk (l j).1 (l j).2) =
          fun j => Option.toList <$> (key f (l j).1).elim (pure none)
            fun pk => Option.map ((l j).1, ·) <$> verify pk (l j).1 (l j).2 := funext fun j => by
        cases key f (l j).1 <;> simp [one]
      rw [this, each_map, accepted, Functor.map_map]
      exact congrArg (· <$> _) (funext fun u => (flat_toList u).symm)
  · refine (pr_mono _ (E' := fun b : Fin t → Node => ∃ j ∈ Finset.univ, beacon u.2 = b j) ?_).trans
      ((pr_exists Finset.univ _ (fun j (b : Fin t → Node) => beacon u.2 = b j) fun j _ => (pr_coord j _).le).trans (le_of_eq ?_))
    · rintro b ⟨l, h⟩
      obtain ⟨⟨j, e⟩, -, rfl⟩ := pl h; exact ⟨j, Finset.mem_univ _, e⟩
    · rw [card_node]; simp [div_eq_mul_inv]
end
theorem picked : PickedClaim :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ ok hV => picked_of ok hV main.2.1,
   fun _ _ _ e s => three ▸ picked_of (chainPaths_ok e s) (fun pk i π => by
    unfold chainPaths; exact treePaths_checks (a := (pk, i)) (s := π.1) (π := π.2) _ _ _ _ _ (chain_plain ..)) main.2.1,
   fun _ _ _ e _ hh => three ▸ picked_of (tablePaths_ok e hh) (fun pk i π => by
    unfold tablePaths; exact treePaths_checks (a := (pk, i)) (s := π.1) (π := π.2) _ _ _ _ _ (table_plain ..)) main.2.1⟩
end Vrf.Hash.Bias
