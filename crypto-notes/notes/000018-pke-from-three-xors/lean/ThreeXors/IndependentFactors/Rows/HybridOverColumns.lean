import ThreeXors.Background.Probability.HybridOverSubspaces
import ThreeXors.Background.Probability.MasksInRankOrder
import ThreeXors.IndependentFactors.ShallowCircuit.AffineFormsInWires

/-! # Masking the columns

Lemma 20.14. Each column is masked by a pad of its own, and the rest of the column depends only on the pads of later
gates. So the pads can be replaced by uniform tables one at a time: first those of the gates, by decreasing rank, and
then those of the input wires, which reach their columns through the change of origin. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Pke.Keys

section Origin
variable {X V Γ I : Type} [Fintype V] (c : V → F2) {N : Submodule F2 (I → Table X)}

/-- The change of origin on the columns of the input wires, and the identity on those of the gates. -/
private noncomputable def centerInputs : (V × V ⊕ Γ → I → Table X) →ₗ[F2] V × V ⊕ Γ → I → Table X where
  toFun T := Sum.elim (center (Table X) c fun p => T (.inl p)) fun γ => T (.inr γ)
  map_add' T T' := funext fun u => by
    cases u
    exacts [congrFun ((center (Table X) c).map_add _ _) _, rfl]
  map_smul' a T := funext fun u => by
    cases u
    exacts [congrFun ((center (Table X) c).map_smul_of_tower a _) _, rfl]

private theorem centerInputs_centerInputs (T : V × V ⊕ Γ → I → Table X) : centerInputs c (centerInputs c T) = T :=
  funext fun u => by
    cases u
    exacts [congrFun (center_center (R := Table X) c fun p => T (.inl p)) _, rfl]

/-- The change of origin keeps the columns in any subspace that contains them all. -/
private theorem centerInputs_mem {T : V × V ⊕ Γ → I → Table X} (h : ∀ u, T u ∈ N) (u : V × V ⊕ Γ) :
    centerInputs c T u ∈ N := by
  cases u
  exacts [center_mem (R := Table X) c (fun p => h (.inl p)) _, h _]

/-- The change of origin is a linear involution, so it maps uniform columns to uniform columns. -/
private theorem unifOn_map_centerInputs [Finite X] [Finite Γ] [Finite I] :
    (unifOn (.pi Set.univ fun _ : V × V ⊕ Γ => N)).map (centerInputs c) = unifOn (.pi Set.univ fun _ => N) := by
  have keeps {T : V × V ⊕ Γ → I → Table X} (h : T ∈ Submodule.pi Set.univ fun _ => N) :
      centerInputs c T ∈ Submodule.pi Set.univ fun _ => N := fun u _ => centerInputs_mem c (h · trivial) u
  refine (unifOn_map _ (centerInputs c)).trans (congrArg unifOn (le_antisymm ?_ fun T h => ?_))
  exacts [Submodule.map_le_iff_le_comap.2 fun _ => keeps, ⟨_, keeps h, centerInputs_centerInputs c T⟩]

end Origin

/-- **Lemma 20.14.** Let the pads `z u` have independent coins and look uniform in `N`. Let `t`, the rest of the
columns, lie in `N` and depend only on the coins of gates, and at a gate only on those of larger rank. Then the columns
look jointly uniform. -/
theorem indist_columns {X V Γ K I : Type} [Fintype X] [Fintype V] [Fintype Γ] [Finite K] [Nonempty K] [Fintype I]
    {N : Submodule F2 (I → Table X)} {n s s' : ℕ} {ε : ℝ} (rk : Γ → ℕ) (c : V → F2)
    {z : V × V ⊕ Γ → K → I → Table X} (hz : ∀ u, law (z u) ≈[s, ε] unifOn N)
    {t : (V × V ⊕ Γ → K) → V × V ⊕ Γ → I → Table X} (mem : ∀ q u, t q u ∈ N)
    (input : ∀ q q' p, (∀ γ, q (.inr γ) = q' (.inr γ)) → t q (.inl p) = t q' (.inl p))
    (gate : ∀ q q' γ, (∀ γ', rk γ < rk γ' → q (.inr γ') = q' (.inr γ')) → t q (.inr γ) = t q' (.inr γ))
    (hn : len (V × V ⊕ Γ → I → Table X) ≤ n) (hs : s' + n * (n + 1) ≤ s) :
    (law fun q : V × V ⊕ Γ → K => Sum.elim (center (Table X) c fun p => z (.inl p) (q (.inl p)))
      (fun γ => z (.inr γ) (q (.inr γ))) + t q) ≈[s', Fintype.card (V × V ⊕ Γ) * ε]
      unifOn (.pi Set.univ fun _ => N) := by
  -- Undo the change of origin, and replace the pads: first at the gates by decreasing rank, then at the input wires.
  let top := Finset.univ.sup rk
  have le_top (γ) : rk γ ≤ top := Finset.le_sup (Finset.mem_univ γ)
  have filled := indist_unifOn_messages hz (Sum.elim (fun _ => top + 1) fun γ => top - rk γ)
    (θ := fun q => centerInputs c (t q)) (fun q => centerInputs_mem c (mem q)) fun u q q' earlier => by
      obtain p | γ := u
      · exact congrArg (center (Table X) c · p) (funext fun p' => input q q' p' fun γ =>
          earlier (.inr γ) (Nat.lt_succ_of_le (Nat.sub_le _ _)))
      · exact gate q q' γ fun γ' lt => earlier (.inr γ') (Nat.sub_lt_sub_left (lt.trans_le (le_top γ')) lt)
  -- Now apply the change of origin, which is a small linear map and keeps uniform columns uniform.
  have moved := filled.map (IsAffine.linearMap (centerInputs c) .id).hasCirc
    ((Nat.add_le_add_left (Nat.mul_le_mul hn (Nat.add_le_add_right hn 1)) s').trans hs)
  rw [unifOn_map_centerInputs, law_map] at moved
  convert moved using 3 with q
  rw [← centerInputs_centerInputs c (t q)]
  exact (map_add (centerInputs c) (fun u => z u (q u)) _).symm.trans (by rw [centerInputs_centerInputs]; rfl)

end Pke.IndependentFactors
