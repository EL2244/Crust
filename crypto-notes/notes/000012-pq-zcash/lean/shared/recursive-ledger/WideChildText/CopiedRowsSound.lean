import WideChildText.CopiedFileCheck
import GenericNodeText.LoggedCalls
import LedgerRules.RowsToNodeStep
/-! Rows of all copies => the text holds, on calls of blocks. -/
namespace GenericNodeText
open CompiledCircuits TowerField RowChecker Leaf RecursiveVerifier.NodeText LedgerRules.BackendDecider List
attribute [local irreducible] matC offs wd parts WideChildrenModel.ren List.range in
theorem tabF_sub {b xb f} : ∀ r ∈ tabF b xb f, ∃ q ∈ tableC b, WideChildrenModel.ren xb q = r := fun r m => by
  obtain ⟨q, u, rfl⟩ := Array.mem_map.1 m
  refine ⟨q, ?_, rfl⟩
  simp only [tableC, mem_toArray, mem_cons, mem_flatMap] at u ⊢
  exact u.imp_right fun ⟨a, p, e⟩ => ⟨a, by
    unfold rowsG glueF at p; unfold rowsG glueC; exact ((((filter_sublist.map _).map _).append ((filter_sublist.map _).map _)).append ((filter_sublist.map _).map _)).subset p, e⟩
theorem deal_mem {α n} (p : 0 < n) (f : α → ℕ) (l : List α) : ∀ x ∈ l, ∃ y < n, x ∈ (deal n f l).getD y [] := by
  have : ∀ (l : List α) (A : Array (List α)), A.size = n → ∀ x, (x ∈ l ∨ ∃ y < n, x ∈ A.getD y []) → ∃ y < n, x ∈ (l.foldl (fun A x => A.modify (f x % n) (x :: ·)) A).getD y [] := fun l => by
    induction l with
    | nil => exact fun _ _ _ h => h.resolve_left nofun
    | cons a l ih =>
      refine fun A e x h => ih _ (by simpa using e) x ?_
      obtain (_ | ⟨_, h⟩) | ⟨y, u, h⟩ := h
      · exact .inr ⟨_, Nat.mod_lt (f a) p, by simp [e, Nat.mod_lt _ p, Array.getElem_modify]⟩
      · exact .inl h
      · exact .inr ⟨y, u, by simp [e, u, Array.getElem_modify] at h ⊢; split <;> simp [h]⟩
  exact fun x m => this l _ (by simp) x (.inl m)
variable {Lg : Calls} {w : ℕ → K} {c : Cf} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → c t lf k p q = (lo, hi)) (X : ℕ → List K → List K) {cap : ℕ} (one : w 168 = 1#64) (bk : ∀ b < cap, BK Lg (blk w b))
include hL one bk
attribute [local irreducible] tabF chkS deal index in
/-- as chkS_sat on the whole renamed table -/
theorem chkC_sat {b xb s pub port pc a} (h : chkC b xb cap s pub port pc a = true) (rows : ∀ r ∈ tableC b, (WideChildrenModel.ren xb r).Holds w) : let ρ : Env := ⟨fun i => CompiledCircuits.ev w (a.var i), c, X⟩
    Sat ρ (fun _ => On Lg) s ∧ (∀ i t, pub[i]? = some t → w (169 + i) = t.v ρ) ∧ vk ρ port = pc.map w := by
  simp only [chkC, LedgerRules.BackendDecider.par, Array.all_eq_true_iff_forall_mem, Array.forall_mem_map, Array.mem_range, Task.spawn, id, Bool.and_eq_true, decide_eq_true_eq] at h
  have k := fun y l => chkS_sat hL X one bk (h.2 y l) fun r m => by rcases Array.mem_append.1 m with m | m <;> obtain ⟨q, u, rfl⟩ := tabF_sub r m <;> exact rows q u
  have p := Nat.two_pow_pos (min (wd b 4) 13)
  exact ⟨⟨fun z m => have ⟨y, l, u⟩ := deal_mem p _ _ z m; (k y l).1.1 z u, fun z m => have ⟨y, l, u⟩ := deal_mem p _ _ z m; (k y l).1.2 z u⟩, (k 0 p).2.1, by
    refine (congrArg (vk _) (map_fst_zip h.1.le)).symm.trans (.trans ?_ (congrArg (map w) (map_snd_zip h.1.ge))); rw [vk, map_map, map_map]
    exact map_congr_left fun z m => have ⟨y, l, u⟩ := deal_mem p _ _ z m; map_inj_left.1 (map_map.symm.trans ((k y l).2.2.trans map_map)) z u⟩
omit hL one bk in
/-- a narrow file is read as it is -/
theorem ren_no {b} (s : (glueC b).Sat w) : ∀ r ∈ tableC b, (WideChildrenModel.ren (fun _ => false) r).Holds w := fun r m => by simpa [WideChildrenModel.ren, holds_norm] using tableC_holds s r m
#print axioms chkC_sat
end GenericNodeText
