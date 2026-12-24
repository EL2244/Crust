import TowerBytes.UnionImageEnd
/-! The three steps meet on bytes: each log holds the true calls that the next check makes on what the step above decoded. -/
namespace TowerProofs.ByteImages.FTwoLanes.Im
open TowerProofs.BlakeCipher SliceQuantum Bt Nt TLanes TL
theorem run_of {α β γ : Type} {F : α → β} {p : OP α β γ} {a} (r : p.Runs (fun g => g.2 = F g.1) a) : p.run F = a := by
  induction r with
  | ret => rfl
  | ask m _ ih => dsimp only at m; subst m; exact ih
variable {I : Im} {t : TLanes} {s} (h : t.Ok)
/-- CHAIN. A block passes; then its bare leaves and all claims of its seals and tops are met by decoded witnesses of the two cells. -/
theorem chainSeal {DG ptr pa lf ev} (g : I.DownG' t s DG) (r : (I.block (I.pre ptr pa) lf ev).Runs (GSeal.prim (· ∈ DG)) true) : ∃ L V, I.Gotc t s DG ev L V ∧
    ∀ DH, (∀ v ∈ V, ∀ c ∈ (I.cli v.1 v.2).calls Rows.E, prim t.π (· ∈ DH) c) → I.DownC t DH → ∃ L' : TLanes.Lv, L'.length ≤ V.length * I.nb ∧ (∀ y ∈ L', ∃ f J, t.Dec DH 0 f ∧ y.2 = t.lz (t.vk 0) (t.la 0) (t.em 0) f J) ∧
    ∀ DK, (∀ b ∈ lf, ∀ c ∈ (I.leaf b).calls KeccakPerm.kL, KeccakPrograms.ByteWires.onL (FamilyFormats.prim t.κ2 (· ∈ DK)) c) → (∀ y ∈ L ++ L', ∀ c < (t.lf y.1.1).KP.ncall, RealK (KeccakPrograms.gate y.2 c) → FamilyFormats.prim t.κ2 (· ∈ DK) (KeccakPrograms.gate y.2 c)) → I.DownK h DK →
    ∃ W : List (ℕ × (ℕ → TowerField.K)), W.length ≤ lf.length + (L ++ L').length ∧ (∀ w ∈ W, DecK h DK w.1 w.2) ∧ let e := fun y : SliceQuantum.Ty => ∃ w, (y.1, w) ∈ W ∧ (t.lf y.1).Cell y.2 w
      (∀ b ∈ lf, e (b.1, itemB b.2)) ∧ ∀ o ∈ ev, I.claim e o := by
  obtain ⟨-, L, V, a, b⟩ := g _ _ _ _ r
  refine ⟨L, V, a, fun DH c d => (d V).imp fun L' x => ⟨x.1, fun y m => have ⟨_, _, f, J, u, v⟩ := x.2.1 y m; ⟨f, J, u, v ▸ rfl⟩, fun DK u v k => (k lf (L ++ L')).imp fun W w => ⟨w.1, w.2.1, fun b m => w.2.2 _ (.inl ?_), fun o m => claim.mono (fun y z => w.2.2 y (.inr ?_)) (b o m)⟩⟩⟩
  · have := Bool.and_eq_true_iff.1 (List.all_eq_true.1 (GSeal.ImagePinning.gd_ok r).1 b m)
    exact ⟨b, m, of_decide_eq_true this.1, this.2 ▸ OP.runs_of_calls _ _ (u b m), rfl⟩
  · obtain ⟨l, _, n, q⟩ : t.EvBase RealK (L ++ L') y := z.elim (fun ⟨l, _, n, q⟩ => ⟨l, _, List.mem_append_left _ n, q⟩) fun ⟨e, n, p, q⟩ =>
      have ⟨l, _, n, q⟩ := x.2.2 y ⟨e, n, run_of p ▸ OP.runs_of_calls _ _ (c e n), q⟩; ⟨l, _, List.mem_append_right _ n, q⟩
    exact ⟨l, _, n, q.1, fun i j => v _ n i j (q.2 i j)⟩
#print axioms chainSeal
end TowerProofs.ByteImages.FTwoLanes.Im
