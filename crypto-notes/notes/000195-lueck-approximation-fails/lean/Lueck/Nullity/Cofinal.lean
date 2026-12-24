import Lueck.Nullity.Chains

/-!
# Cofinal chains exist
-/

noncomputable section

namespace Lueck

variable {Γ : Type*} [Group Γ] [Group.FG Γ]

/-- A finitely generated group has finitely many normal subgroups of index at most `n`, since each is the kernel of an
action on at most `n` points. -/
theorem finite_normal_index_le (n : ℕ) : {N : Subgroup Γ | N.Normal ∧ N.FiniteIndex ∧ N.index ≤ n}.Finite := by
  obtain ⟨T, generates⟩ := Group.FG.out (G := Γ)
  have (m : ℕ) : Finite (Γ →* Equiv.Perm (Fin m)) :=
    .of_injective (fun f (t : T) => f t) fun f f' e =>
      MonoidHom.eq_of_eqOn_dense generates fun t ht => congrFun e ⟨t, ht⟩
  refine (Set.finite_range fun f : Σ m : Fin (n + 1), Γ →* Equiv.Perm (Fin m) => f.2.ker).subset ?_
  rintro N ⟨_, _, le⟩
  let e : Γ ⧸ N ≃ Fin N.index := Finite.equivFin _
  let act : Γ →* Equiv.Perm (Fin N.index) :=
    .mk' (fun g => e.symm.trans ((Equiv.mulLeft (g : Γ ⧸ N)).trans e)) fun g g' =>
      Equiv.ext fun i => by simp [mul_assoc]
  refine ⟨⟨⟨N.index, Nat.lt_succ_of_le le⟩, act⟩, Subgroup.ext fun g => ⟨fun h => ?_, fun h => Equiv.ext fun i => ?_⟩⟩
  · simpa [act] using DFunLike.congr_fun (show act g = 1 from h) (e 1)
  · show e (g * e.symm i) = i
    rw [(QuotientGroup.eq_one_iff g).2 h, one_mul, e.apply_symm_apply]

/-- Intersect the `n`th term of any chain with all the normal subgroups whose index is a power of `p` and at most
`n`. -/
theorem ResidualChain.IsPChain.exists_isCofinal {p : ℕ} [Fact p.Prime] {c : ResidualChain Γ} (hc : c.IsPChain p) :
    ∃ c' : ResidualChain Γ, c'.IsCofinal p := by
  let small (n : ℕ) := {N : Subgroup Γ | (N.Normal ∧ HasPowerIndex p N) ∧ N.index ≤ n}
  have closed (s : Set (Subgroup Γ)) (finite : s.Finite) (h : ∀ N ∈ s, N.Normal ∧ HasPowerIndex p N) :
      (sInf s).Normal ∧ HasPowerIndex p (sInf s) := by
    induction s, finite using Set.Finite.induction_on with
    | empty => rw [sInf_empty]; exact ⟨inferInstance, 0, Subgroup.index_top⟩
    | insert _ _ ih =>
      obtain ⟨⟨_, first⟩, rest⟩ := Set.forall_mem_insert.1 h
      obtain ⟨_, rest⟩ := ih rest
      rw [sInf_insert]
      exact ⟨inferInstance, first.inf rest⟩
  choose normal power using fun n => closed (small n)
    ((finite_normal_index_le n).subset fun N h => ⟨h.1.1, h.1.2.finiteIndex, h.2⟩) fun _ h => h.1
  have := fun n => (power n).finiteIndex
  exact ⟨c.inf (fun n => sInf (small n)) fun _ _ le => sInf_le_sInf fun _ h => ⟨h.1, h.2.trans le⟩,
    fun n => (hc n).inf (power n), fun N hN hp => ⟨N.index, inf_le_right.trans (sInf_le ⟨⟨hN, hp⟩, le_rfl⟩)⟩⟩

end Lueck
