import PermutablePRP.Cipher.Construction

/-!
# The change does not spread (Proposition 8.4)

A rectangle outside the patch has the same table before and after the rearrangement, and so the same margins. It also has the
same coins. Equal margins and equal coins produce the same table, which is the right one.
-/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Equiv Finset

variable {lam N : ℕ}

theorem permuted_agrees (side : Side) (Γ π : Perm (Fin N)) (c : Bool) :
    ∀ x ∉ movedRows side Γ π, permuted side Γ c π x = π x := by
  cases c <;> cases side <;> simp [permuted, movedRows, Equiv.symm_apply_eq]

theorem lookup_patch (π : Perm (Fin N)) (W : Finset Rect) (r : Rect) :
    (patch π W).lookup r = if r ∈ W then some ⟨(tableAt (count π) r).t₀₀⟩ else none := by
  simp only [patch, ← mem_sorted (s := W)]
  induction sorted W <;> grind

/-- **Proposition 8.4.** A permuted key computes the rearranged permutation. -/
theorem Sampler.eval_permute (sampler : Sampler) (G : Str lam → Str lam × Str lam) (k : Str lam) (side : Side)
    (Γ : Perm (Fin N)) (c : Bool) :
    sampler.eval G N (sampler.permute (ggm G k) side Γ c) = permuted side Γ c (sampler.perm N (values (ggm G k))) := by
  refine (Rule.perm_eq_iff _).2 fun r hr => ?_
  simp only [permute, Rule.table, Rule.patched, lookup_patch]
  generalize eq : sampler.perm N (values (ggm G k)) = π
  rw [← (consistent_count _).margins_tableAt hr]
  split_ifs with listed
  · exact Table.table_margins _
  · have kept : name N r ∉ (affected side Γ π).image (name N) := fun h => by
      obtain ⟨r', hr', same⟩ := mem_image.1 h
      exact listed (name_injective (touched_subset hr') hr same ▸ hr')
    rw [table_unchanged (permuted_agrees side Γ π c) listed, (consistent_count π).margins_tableAt hr]
    simp only [Option.getD_none, rule, values_regrow G k kept]
    exact (Rule.perm_eq_iff _).1 eq r hr

theorem PermutedKey.read_write {m : ℕ} {key : PermutedKey lam} (h : codeLength key ≤ m) :
    read lam (List.ofFn (key.write m)) = key := by
  have padded : (List.ofFn (key.write m)).map F2.toBool = encode key ++ List.replicate (m - codeLength key) false :=
    List.ext_getElem (by simp [codeLength] at h ⊢; omega) fun i _ _ => by
      by_cases inside : i < (encode key).length <;> simp [write, List.getElem_append, inside]
  rw [read, padded, ofPrefix_append, Option.getD_some]

/-- The cipher is correct, provided that its permuted keys have room. -/
theorem Sampler.correct_cipher (sampler : Sampler) (G : Str lam → Str lam × Str lam) {e : ℕ}
    (room : ∀ side k (Γ : Perm (Fin N)) c,
      codeLength (sampler.permute (ggm G k) side Γ c) ≤ (lam + width N + #Γ.support + 2) ^ e) :
    (sampler.cipher G e N).Correct := fun side k Γ c => by
  have eq := (congrArg (sampler.eval G N) (PermutedKey.read_write (room side k Γ c))).trans (sampler.eval_permute G k side Γ c)
  exact ⟨congrArg DFunLike.coe eq, congrArg (fun π : Perm (Fin N) => ⇑π.symm) eq⟩

end PermutablePRP
