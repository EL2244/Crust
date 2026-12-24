import TowerBytes.OneAttacker
import TowerBytes.RealInIdeal
import TowerProofs.KeccakPermutationLemmas
/-! The premises of wins are met: the real hashes are points, small extractors exist, and the three programs make the attacker's calls plus few. -/
open Classical
namespace TowerProofs
variable {A B C D E F β γ : Type}
/-- at most n calls, every output has P -/
inductive OP.Dp (P : β → Prop) : OP A B β → ℕ → Prop
  | ret {x n} : P x → Dp P (.ret x) n
  | ask {q k n} : (∀ y, Dp P (k y) n) → Dp P (.ask q k) (n + 1)
inductive P3.Dp (P : β → Prop) : P3 A B C D E F β → ℕ → Prop
  | ret {x n} : P x → Dp P (.ret x) n
  | a {q k n} : (∀ y, Dp P (k y) n) → Dp P (.a q k) (n + 1)
  | b {q k n} : (∀ y, Dp P (k y) n) → Dp P (.b q k) (n + 1)
  | c {q k n} : (∀ y, Dp P (k y) n) → Dp P (.c q k) (n + 1)
namespace OP.Dp
variable {P : β → Prop} {p : OP A B β} {n m : ℕ}
theorem len (h : Dp P p n) (f) : (p.calls f).length ≤ n := by induction h with | ret => exact Nat.zero_le _ | ask _ i => exact Nat.succ_le_succ (i _)
theorem le (h : Dp P p n) : ∀ {m}, n ≤ m → Dp P p m := by
  induction h with
  | ret a => exact fun _ => .ret a
  | ask _ i => rintro (_ | m) l; omega; exact .ask fun y => i y (by omega)
theorem bind {P' : γ → Prop} {k} (h : Dp P p n) (g : ∀ x, P x → Dp P' (k x) m) : Dp P' (p.bind k) (m + n) := by induction h with | ret a => exact (g _ a).le (by omega) | ask _ i => exact .ask i
theorem seq : ∀ {l : List (OP A B β)}, (∀ p ∈ l, Dp P p n) → Dp (fun _ => True) (.seq l) (l.length * n)
  | [], _ => .ret trivial
  | _ :: _, h => ((h _ (.head _)).bind fun _ _ => seq fun p m => h p (.tail _ m)).le (Nat.succ_mul ..).ge
end OP.Dp
theorem P3.Dp.to {P : β → Prop} {p : P3 A B C D E F β} {n f g h} (d : Dp P p n) : (p.p1 g h).Dp P n ∧ (∀ u, (p.p2 f h u).Dp (P ·.1) n) ∧ ∀ u v, (p.p3 f g u v).Dp (P ·.1.1) n := by
  induction d with
  | ret a => exact ⟨.ret a, fun _ => .ret a, fun _ _ => .ret a⟩
  | a _ i => exact ⟨.ask fun y => (i y).1, fun _ => ((i _).2.1 _).le (by omega), fun _ _ => ((i _).2.2 _ _).le (by omega)⟩
  | b _ i => exact ⟨(i _).1.le (by omega), fun _ => .ask fun y => (i y).2.1 _, fun _ _ => ((i _).2.2 _ _).le (by omega)⟩
  | c _ i => exact ⟨(i _).1.le (by omega), fun _ => ((i _).2.1 _).le (by omega), fun _ _ => .ask fun y => (i y).2.2 _ _⟩
namespace ByteImages.FTwoLanes
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum GSeal.ImagePinning Leaf Bt Nt TLanes TL Im
abbrev Any : β → Prop := fun _ => True
theorem dG {p : OP _ _ β} {n} (d : p.Dp Any n) : (GSeal.up p).Dp Any n := by induction d with | ret => exact .ret trivial | ask _ i => exact .ask fun _ => i _
theorem dH {π} {p : OP _ _ β} {n} (d : p.Dp Any n) : (BlakeCipher.up π (fw (sl p))).Dp Any n := by
  induction d with
  | ret => exact .ret trivial
  | ask _ i => rw [sl]; split; exacts [.ask fun _ => i _, (i _).le (by omega)]
theorem dK {κ} {p : OP _ _ β} {n} (d : p.Dp Any n) : (liftK κ (lk p)).Dp Any n := by induction d with | ret => exact .ret trivial | ask _ i => exact .ask fun _ => i _
theorem run_dp {R tv inp} (l) : ∀ w fv i, (run R tv inp l w fv i).Dp Any l.length := by
  induction l with
  | nil => exact fun _ _ _ => .ret trivial
  | cons o l ih => intro w fv i; rcases o with _ | ⟨_, _, _ | _, _⟩ | _ | _ | _ | _ | _ <;> rw [run] <;> (try dsimp only) <;> (repeat' split) <;> first | exact .ret trivial | exact (ih ..).le (Nat.le_succ _) | exact .ask fun _ => ih ..
theorem ph1_dp {b k} (l) : ∀ ln rc, (KeccakPrograms.ByteWires.ph1 b k l ln rc).Dp Any l.length := by
  induction l with
  | nil => exact fun _ _ => .ret trivial
  | cons o l ih => intro ln rc; rw [KeccakPrograms.ByteWires.ph1]; split; exact .ask fun _ => ih ..; split; exacts [.ret trivial, (ih ..).le (Nat.le_succ _)]
variable {σ τ ρ : Type} (i : (fam σ τ ρ).ι)
theorem points : ∃ (g : GSeal.ideal.Ω) (h : (wH i).Ω) (k : (wK i).Ω), GSeal.gv g = gB ∧ fwd (cph _ _ h) = Rows.E ∧ ⇑(k none) = KeccakPerm.f :=
  have ⟨g, a⟩ := @IOP.Bal.surj _ _ (_) (_) ⟨fun _ => default⟩ _ GSeal.gv_unif gB; have ⟨_, b, c⟩ := realC; have ⟨o, c⟩ := c _ (TL.hJ (hk i)); have ⟨z, d⟩ := KeccakPerm.f_perm; ⟨g, o, fun _ => z, a, c ▸ b, d⟩
variable (X : TShort.LgShort → Ob → TLanes.Lv × List (List Dg × ByteArray)) (Y : ((fam σ τ ρ).t i).toBt.Lg → List (List Dg × ByteArray) → TLanes.Lv)
def Small : Prop := (∀ u e, (X u e).1.length ≤ e.2.2.1.length ∧ (X u e).2.length ≤ e.2.2.1.length) ∧ ∀ v V, (Y v V).length ≤ V.length * (opn i.1).nb
attribute [local irreducible] opn gs tLanes pinF Im.claim Fam.Dec in
theorem small : ∃ X Y, Finds i X Y ∧ Small i X Y := by
  have s : ∀ {α : Type} {p q r : α → Prop} (z : α), r z → (∀ x, p x → r x) → ∃ y, ((∃ x, p x ∧ q x) → q y) ∧ r y := fun z a b => (Classical.em _).elim (fun ⟨x, u, v⟩ => ⟨x, fun _ => v, b x u⟩) fun n => ⟨z, (n ·|>.elim), a⟩
  choose X a using fun D (e : Ob) => s (p := fun p : TLanes.Lv × _ => Got i D e p.1 p.2) (q := fun p => (opn i.1).claim (fun y => ((fam σ τ ρ).t i).EvBase RealK p.1 y ∨ (opn i.1).EvC RealB p.2 y) e)
    (r := fun p => p.1.length ≤ e.2.2.1.length ∧ p.2.length ≤ e.2.2.1.length) ([], []) ⟨Nat.zero_le _, Nat.zero_le _⟩ fun _ ⟨x, _, _, u, _, v, w, _⟩ => have l : x.L.length = e.2.2.1.length := congrArg (·.2.2.length) u; ⟨v.1.trans_eq l, w.trans_eq l⟩
  choose Y b using fun D V => s (p := GotH i D V) (q := fun L => ∀ y, (opn i.1).EvC (prim _ (· ∈ D)) V y → ((fam σ τ ρ).t i).EvBase RealK L y) (r := fun L => L.length ≤ V.length * (opn i.1).nb) [] (Nat.zero_le _) fun _ x => x.1
  exact ⟨X, Y, ⟨fun D e ⟨l, v, g⟩ => (a D e).1 ⟨(l, v), g⟩, fun D V => (b D V).1⟩, fun D e => (a D e).2, fun D V => (b D V).2⟩
theorem fm_len {α β : Type} {l : List α} {f : α → List β} {n m} (a : l.length ≤ n) (b : ∀ x ∈ l, (f x).length ≤ m) : (l.flatMap f).length ≤ n * m := by
  rw [List.length_flatMap]; exact (List.sum_le_card_nsmul _ m (List.forall_mem_map.2 b)).trans (by simpa using Nat.mul_le_mul_right m a)
variable {i X Y}
attribute [local irreducible] opn gs tLanes pinF chkAt in
/-- q calls of A; blocks of at most N objects and lists of N words, c calls a check under G; w bounds the op lists and calls of the leaf programs -/
theorem calls {ptr pa g h k A q N c w} (s : Small i X Y) (a : P3.Dp (fun x : Blk => x.1.length ≤ N ∧ x.2.length ≤ N ∧ ∀ e ∈ x.2, e.2.2.1.length ≤ N ∧ (chkAt i.1 ptr pa e).Dp Any c) A q)
    (b : ∀ j, ((opn i.1).kp j).hop.size < w ∧ (((fam σ τ ρ).t i).lf j).KP.ncall ≤ w) : (aG i ptr pa h k A).Dp Any (N * c + q) ∧ (aH i ptr pa X g k A).Dp Any (N * N * (opn i.1).R.op.size + q) ∧
    (aK i ptr pa X Y g h A).Dp Any ((N + N * ((N + N * (opn i.1).nb) * w)) * w + q) := by
  refine ⟨(a.to (f := GSeal.ideal.ans g)).1.bind fun x u => (OP.Dp.seq (List.forall_mem_map.2 fun e m => dG (u.2.2 e m).2)).le (Nat.mul_le_mul_right _ (by simpa using u.2.1)),
    ((a.to (g := (wH i).ans h)).2.1 _).bind fun x u => (OP.Dp.seq (P := Any) (List.forall_mem_flatMap.2 fun e _ => List.forall_mem_map.2 fun v _ => ?_)).le (Nat.mul_le_mul_right _ (fm_len u.2.1 fun e m => by simpa using (s.1 _ e).2.trans (u.2.2 e m).1)),
    ((a.to (h := (wK i).ans k)).2.2 _ _).bind fun x u => (OP.Dp.seq (P := Any) (List.forall_mem_map.2 (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun y _ => dK ?_,
      List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_map.2 fun _ _ => (OP.Dp.ask fun _ => .ret trivial).le (b 0).1⟩))).le (Nat.mul_le_mul_right _ ?_)⟩
  · rw [cli, GSeal.ImagePinning.gd]; split; swap; exact .ret trivial
    refine dH ?_; rw [nodeCheck]; split; exacts [run_dp _ _ _ _, .ret trivial]
  · rw [leaf, KeccakPrograms.ByteWires.check]; split; exacts [.ret trivial, (ph1_dp _ _ _).le (b _).1.le]
  · rw [List.length_map, List.length_append, List.length_map]
    exact Nat.add_le_add u.1 (fm_len u.2.1 fun e m => fm_len (by have := s.1 (GSeal.ideal.log g (vG i ptr pa x.1.1) x.1.2) e; have l := (u.2.2 e m).1; rw [List.length_append]; exact Nat.add_le_add (this.1.trans l) ((s.2 _ _).trans (Nat.mul_le_mul_right _ (this.2.trans l)))) fun y _ => by simpa using (b _).2)
#print axioms points
#print axioms small
#print axioms calls
end ByteImages.FTwoLanes
end TowerProofs
