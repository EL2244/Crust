import TowerProofs.IdealOracleImages
/-! Bounds at every moment of a run; the pinned digest is the digest by calls. -/
open Classical
namespace TowerProofs.Ideal
variable {Qy Ent α : Type} (I : Ideal Qy Ent) (R : Finset Ent → Prop)
/-- R holds at some moment of the run -/
def Ever (ω : I.Ω) : OP Qy Ent α → Finset Ent → Prop
  | .ret _, D => R D
  | .ask q k, D => R D ∨ Ever ω (k (I.ans ω q)) (insert (I.ans ω q) D)
noncomputable def stop : OP Qy Ent α → Finset Ent → OP Qy Ent Unit
  | .ret _, _ => .ret ()
  | .ask q k, D => if R D then .ret () else .ask q fun e => stop (k e) (insert e D)
theorem stop_ok (ω) (A : OP Qy Ent α) : ∀ D, ((stop R A D).calls (I.ans ω)).length ≤ (A.calls (I.ans ω)).length ∧ (I.Ever R ω A D → R (I.log ω (stop R A D) D)) := by
  induction A with
  | ret => exact fun _ => ⟨le_rfl, id⟩
  | ask q k ih => intro D; unfold stop; split; exacts [⟨Nat.zero_le _, fun _ => ‹_›⟩, ⟨Nat.succ_le_succ (ih _ _).1, fun e => (ih _ _).2 (e.resolve_left ‹_›)⟩]
/-- given the set-up log D0, every program of Q calls meets R at any moment with chance at most b -/
def Rare (D0 : Finset Ent) (Q : ℕ) (b : ℝ) : Prop := ∀ (β : Type) (A : OP Qy Ent β), (∀ ω, (A.calls (I.ans ω)).length ≤ Q) → I.PrC D0 (fun ω => I.Ever R ω A D0) ≤ b
theorem rare {R R' : Finset Ent → Prop} {D0 Q b} (i : ∀ D, R D → R' D) (h : ∀ A : OP Qy Ent Unit, (∀ ω, (A.calls (I.ans ω)).length ≤ Q) → I.PrC D0 (fun ω => R' (I.log ω A D0)) ≤ b) : I.Rare R D0 Q b :=
  fun _ A a => (I.PrC_mono fun ω _ e => i _ ((I.stop_ok R ω A D0).2 e)).trans (h _ fun ω => (I.stop_ok R ω A D0).1.trans (a ω))
end TowerProofs.Ideal
namespace TowerProofs.GSeal.ImagePinning
theorem imgP_eq {n b G} : ∀ h i k, (i + 1) * 2 ^ h ≤ 2 ^ 32 → (imgP n b h i k).run G = (k (img G n b h i)).run G := by
  have q : ∀ h i c x y k, (i + 1) * 2 ^ h ≤ 2 ^ 32 → (q7 h i c x y k).run G = (k (G (nd (tg 7 0 h 0 0 i) c x y)).lo).run G := fun h i c x y k l => by
    have : h ≤ 32 := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ i.succ_pos).trans l)
    have : i + 1 ≤ 2 ^ 32 := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos h)).trans l
    rw [q7, gd, if_pos (by simp only [kind, tree, ht, ix, nd, tg, BitVec.toNat_ofNat]; omega)]; rfl
  intro h; induction h with
  | zero => exact fun _ _ => q _ _ _ _ _ _
  | succ h ih =>
    intro i k l; have e : (2 * i + 1 + 1) * 2 ^ h ≤ 2 ^ 32 := by rwa [pow_succ', ← mul_assoc, mul_comm _ 2] at l
    rw [imgP, ih _ _ (le_trans (by gcongr; omega) e), img]; split; exacts [by rw [ih _ _ e, q _ _ _ _ _ _ l], q _ _ _ _ _ _ l]
theorem fdP_eq {b G k} (s : b.size < 2 ^ 37) : (fdP b k).run G = (k (fdOf G b)).run G := imgP_eq _ _ _ (by
  rw [zero_add, one_mul]; refine Nat.pow_le_pow_right two_pos ?_; unfold ReferenceVerifier.lg; split; omega
  exact (Nat.log2_lt (by omega)).2 (by omega))
end TowerProofs.GSeal.ImagePinning
