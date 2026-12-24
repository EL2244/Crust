import Vrf.Hash.Audit.Statement.Bytes
import Vrf.Hash.ChainTree.Proof.Bytes
/-! The byte maps of the audit. -/
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common Function
variable {k : Kind} {s : ℕ}
theorem keyStr_inj : Injective (keyStr (k := k) (s := s)) := fun x y h => by
  obtain ⟨a, b⟩ := Prod.mk.inj ((Fin.appendEquiv k.own (s + 16)).injective (a₁ := (x.1, Fin.append x.2.1 x.2.2)) (a₂ := (y.1, Fin.append y.2.1 y.2.2)) h)
  obtain ⟨b, c⟩ := Prod.mk.inj ((Fin.appendEquiv s 16).injective (a₁ := (x.2.1, x.2.2)) (a₂ := (y.2.1, y.2.2)) b)
  exact Prod.ext a (Prod.ext b c)
theorem head_length (v : k.Heads) : (headBytes v).length = 32 * 2 ^ k.h := by simp [headBytes, List.length_flatMap, mul_comm, List.sum_ofFn]
theorem head_inj {v v' : k.Heads} (h : headBytes v = headBytes v') : v = v' := List.ofFn_inj.1 (flat_inj (by simp) h)
theorem rekey_inj {A B S M : Type} {f : A → B} (hf : Injective f) : Injective (rekey (S := S) (M := M) f) := by
  intro x y h
  cases x <;> cases y <;> simp only [rekey, reduceCtorEq, Point.output.injEq, hf.eq_iff] at h <;> simp_all
theorem bytes_label {a b : ℕ} (p : Point (Str a) (Str b) Bytes) : ∃ i < 7, ∃ r, p.bytes = be 4 i ++ r := by
  cases p <;> simp only [Point.bytes, List.append_assoc] <;> exact ⟨_, by decide, _, rfl⟩
theorem bytes_apart {x y : Pt k (Str s) Bytes} (h : x.bytes <+: y.bytes) : x = y ∨ ∃ p q, x = .wide p ∧ y = .wide q := by
  have n {i j : ℕ} (a : i < 7) (b : j = 7 ∨ j = 8) : be 4 i ≠ be 4 j := fun e => by
    have := be_inj (by omega) (by omega) e; omega
  rcases x with p | ⟨t, a, x⟩ | v <;> rcases y with q | ⟨t', a', x'⟩ | v' <;> first | exact .inr ⟨_, _, rfl, rfl⟩ | skip
  all_goals simp only [Pt.bytes, List.append_assoc] at h
  all_goals try (obtain ⟨i, hi, r, e⟩ := bytes_label (rekey keyStr p); rw [e] at h)
  all_goals try (obtain ⟨i, hi, r, e⟩ := bytes_label (rekey keyStr q); rw [e] at h)
  all_goals rw [prefix_app (by simp)] at h
  all_goals first | exact absurd h.1 (n hi (by simp)) | exact absurd h.1.symm (n hi (by simp)) | exact absurd h.1 (by decide) | skip
  · simp (disch := simp) only [prefix_app] at h
    simp (disch := simp) only [prefix_eq, List.ofFn_inj] at h
    exact .inl (by rw [h.2.1, be_ix h.2.2.1, h.2.2.2])
  · exact .inl (by rw [head_inj (h.2.eq_of_length (by simp [head_length]))])
theorem separated : Separated := fun k s x y => by
  refine ⟨fun h => ?_, fun l h => ?_⟩
  · rcases bytes_apart (h ▸ List.prefix_rfl : x.bytes <+: y.bytes) with e | ⟨p, q, rfl, rfl⟩
    exacts [e, congrArg _ (rekey_inj keyStr_inj ((Hash.separated _ _ _ _).1 h))]
  · rcases bytes_apart h with e | ⟨p, q, rfl, rfl⟩
    · exact e
    refine congrArg _ (rekey_inj keyStr_inj ((Hash.separated _ _ _ _).2 (fun z hz pk c j v m e => ?_) h))
    obtain ⟨w, hw, rfl⟩ : ∃ w ∈ [p, q], rekey keyStr w = z := by simpa [eq_comm] using hz
    cases w <;> cases e
    exact l (.wide _) (by simpa using hw) _ _ _ _ _ rfl
theorem encoded : Encoded := by
  refine ⟨fun k s => ⟨keyStr_inj, fun m m' h => ?_⟩, fun r hr => ?_⟩
  · obtain ⟨a, b⟩ := List.append_inj h (by simp)
    exact Prod.ext (List.ofFn_inj.1 a) (head_inj b)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨fun _ => List.length_ofFn, fun _ => List.length_ofFn, fun m => by
      rw [sent, List.length_append, List.length_ofFn, head_length]; rfl⟩
end Vrf.Hash.Audit
