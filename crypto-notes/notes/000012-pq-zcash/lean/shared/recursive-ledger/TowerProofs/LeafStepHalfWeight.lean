import TowerProofs.TowerLeafRank
import TowerProofs.ShakeLeafHalfWeight
/-! The leaf step at weight 1/2 (128.43 bits): NL's seeds hang on the last step of the cap. -/
namespace TowerProofs.SliceQuantum
open ReferenceVerifier NL GeneratorTree FamilyFormats
theorem loc_ok {π : FamilyFormats.Par} {n0 nc cap sd} : ∀ l (v : Array Q) m nz j n, GeneratorTree.Ok l m = true → Loc n0 (KeccakPrograms.iop (π := π) #[] nc l v nz cap j sd) n
  | [], _, _, _, _, _, _ => trivial
  | .step .. :: l, _, _, _, _, _, k => fun _ => ⟨fun _ _ _ e => by beta_reduce; rw [e], fun _ => loc_ok l _ _ _ _ _ k⟩
  | .seed _ :: l, _, _, _, _, _, k => loc_ok l _ _ _ _ _ k
  | .qry .. :: l, _, _, _, _, _, k => fun _ => by beta_reduce; split; trivial; exact loc_ok l _ _ _ _ _ (Bool.and_eq_true_iff.1 k).2
  | .ar _ :: _, _, _, _, _, _, k | .cap _ :: _, _, _, _, _, _, k | .stm _ :: _, _, _, _, _, _, k => by cases k
theorem loc_cap {π : FamilyFormats.Par} {n0 nc l u m j} {v : Array Q} (k : GeneratorTree.Ok l m = true) : ∀ (A : List _) nz cap sd, nz + A.length = n0 + 1 → Loc n0 (KeccakPrograms.iop (π := π) #[] nc (A.map .cap ++ .stm u :: l) v nz cap j sd) nz
  | [], _, _, _, _ => by rw [List.map_nil, List.nil_append, KeccakPrograms.iop]; split; trivial; exact loc_ok _ _ _ _ _ _ k
  | a :: A, nz, cap, _, e => fun z => by
    have : Loc n0 (.coin 0 fun c : Cell0 π => KeccakPrograms.iop #[] nc (A.map .cap ++ .stm u :: l) v (nz + 1) (cap ++ KeccakPrograms.rdz (ln z) a 4) j c.2) nz :=
      ⟨fun n _ _ _ => by cases A; exact (n (Nat.succ.inj e)).elim; rfl, fun _ => loc_cap k A _ _ _ (by rw [List.length_cons] at e; omega)⟩
    dsimp only; split <;> exact this
namespace Lf
variable {l : Lf} (h : l.Ok)
include h in
theorem loc : Loc (l.ncap - 1) l.tree 0 := by
  obtain ⟨A, a, e, -⟩ := evs_eq (s := l.nl)
  have a : A.length = l.ncap := a.trans List.length_range
  have k := h.ok; have := h.lay.1
  rw [e, ← a, ← List.length_map (f := KeccakPrograms.HI.cap), List.drop_length_add_append] at k
  rw [tree, treeK, e]
  exact (loc_cap k A 0 _ _ (by omega)).bind fun _ _ => by unfold finK; split <;> trivial
@[reducible] noncomputable def I1 (l : Lf) := FamilyFormats.ideal1 l.κ hK (l.ncap - 1)
variable {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129) (A : OP (FamilyFormats.St ⊕ FamilyFormats.St) (FamilyFormats.St × FamilyFormats.Cell l.κ) β) (hQ : ∀ ω, (A.calls (l.I1.ans ω)).length ≤ Q)
include q0 hQ
theorem step0' : l.I1.Pr (fun ω => ¬ Know h (l.I1.log ω A ∅)) ≤ BlakeCipher.NF.b1 (1 / 2 ^ 132) (1 / 2) Q :=
  (l.I1.Pr_mono fun _ => mt (know h)).trans (FamilyFormats.KFm.knowK1 hK rfl (fun _ => loc h) (fun _ => safe h) (by norm_num) q0 A hQ)
/-- the leaf failure bound at weight 1/2 -/
theorem leaf_fail_bound' {c : Ce} (k : c.Ok l) : l.I1.Pr (fun ω => ¬ GoodProof h c (l.I1.log ω A ∅)) ≤ BlakeCipher.NF.b1 (1 / 2 ^ 132) (1 / 2) Q := (l.I1.Pr_mono fun _ => mt (good0 k)).trans (step0' h q0 A hQ)
end Lf
#print axioms Lf.leaf_fail_bound'
end TowerProofs.SliceQuantum
