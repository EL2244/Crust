import TowerProofs.IopCompilation
/-! Log time: if no new entry takes a digest that an older entry holds or names (the flip set), a tree's table is read in the log as it was BEFORE the coin's call. -/
open Classical
attribute [-instance] instDecidableEqProd
namespace TowerProofs
variable {In Out X Msg S : Type} {σ : Sig In Out}
noncomputable def fs (l : List (In × Out)) : Finset (In × Out) := l.toFinset
theorem mem_fs {l} {x : In × Out} : x ∈ fs l ↔ x ∈ l := List.mem_toFinset
theorem fs_cons {l} {x : In × Out} : fs (x :: l) = insert x (fs l) := List.toFinset_cons
/-- l = the log in time order, newest first -/
def Sig.NoFlip (σ : Sig In Out) : List (In × Out) → Prop | [] => True | n :: l => (n ∈ l ∨ σ.dg n ∉ σ.L1 (fs l) n.1) ∧ NoFlip σ l
theorem Sig.before {e l} (n : e ∉ l) : ∀ {m}, σ.NoFlip (m ++ e :: l) → σ.Reach (· ∈ fs (m ++ e :: l)) (σ.W e.1) = σ.Reach (· ∈ fs l) (σ.W e.1)
  | [], h => by rw [List.nil_append, fs_cons]; exact reach_insert (h.1.resolve_left n) (Finset.mem_insert_self ..)
  | x :: m, h => by
    rw [← before n h.2, List.cons_append, fs_cons]; obtain a | a := h.1
    · rw [Finset.insert_eq_of_mem (mem_fs (l := m ++ e :: l).2 a)]
    · exact reach_insert a (e0 := e) (by simp [mem_fs])
theorem Fmt.tab_before (F : Fmt σ X Msg S) {e l m x tr j r} (n : e ∉ l) (h : σ.NoFlip (m ++ e :: l)) (c : F.Chain (· ∈ fs (m ++ e :: l)) x tr e.1) (t : (roots tr)[j]? = some r) :
    F.Chain (· ∈ fs l) x tr e.1 ∧ F.tab (· ∈ fs (m ++ e :: l)) x j r = F.tab (· ∈ fs l) x j r := by
  have b := Sig.before n h; have d := F.chain_mono (fun _ => Sig.Reach.mem) (b ▸ F.chain_cl c); refine ⟨d, ?_⟩
  unfold tab; rw [← Sig.reach_reach (F.chain_ptr c t), b, Sig.reach_reach (F.chain_ptr d t)]
end TowerProofs
