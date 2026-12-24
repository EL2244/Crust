import LedgerRules.MaskedRowsAccept
import CellCircuit.RealBlake3World
/-! The step down to the child, and the link from the tree of the text to any oracle proof that it follows. -/
namespace CompiledCircuits.MaskedVerifierText
open TowerField TowerProofs Classical Finset
open Leaf hiding Out
open TowerProofs.ChildLayoutSteps
open CompiledCircuits.HiddenVerifierText (Bd On Map cv outs)
open Rows (In Out)
def Slice (u lf : K) : Prop := lf = 0x1b00000040 ∧ u.toNat / 281474976710656 = 0x332
/-- calls on the slice are read in B, all others are real BLAKE3 -/
def Hy (B : In × Out → Prop) : Calls := fun u lf k p q lo hi => if Slice u lf then B (⟨cv k, cT u, cv p, cv q⟩, ⟨cv lo, cv hi⟩) else RealLg u lf k p q lo hi
def RB (g : In × Out) : Prop := ∃ u k p q lo hi, RealLg u 0x1b00000040 k p q lo hi ∧ g = (⟨cv k, cT u, cv p, cv q⟩, ⟨cv lo, cv hi⟩)
def Tb (Lg : Calls) (T : Array RowChecker.Row) (cap : ℕ) (w : ℕ → K) : Prop := w 168 = 1#64 ∧ (∀ b < cap, BK Lg (RowChecker.blk w b)) ∧ ∀ r ∈ T, r.Holds w
/-- what StepK leaves is evidence for this step, under the real function -/
theorem real_hy {T cap w} (h : Tb RealLg T cap w) : Tb (Hy RB) T cap w := ⟨h.1, fun b c => ⟨fun x => ((h.2.1 b c).1 x).imp fun y z => ⟨by unfold Hy; split; exacts [⟨_, _, _, _, _, _, ‹Slice _ _›.1 ▸ z.1, rfl⟩, z.1], z.2⟩, (h.2.1 b c).2⟩, h.2.2⟩
/-- a log that is a function gives a compression function, real off the slice (for check_sound) -/
theorem hy_fun {B} (f : ∀ z y y', B (z, y) → B (z, y') → y = y') : ∃ c : Cf, (∀ u lf k p q lo hi, Hy B u lf k p q lo hi → c u lf k p q = (lo, hi)) ∧ ∀ u lf k p q, ¬ Slice u lf → RealLg u lf k p q (c u lf k p q).1 (c u lf k p q).2 := by
  have : Nonempty (Dg × Dg) := ⟨(Z, Z)⟩
  refine ⟨fun u lf k p q => epsilon fun y => Hy B u lf k p q y.1 y.2, fun u lf k p q lo hi h => ?_, fun u lf k p q n => (if_neg n).mp (epsilon_spec (p := fun y : Dg × Dg => Hy B u lf k p q y.1 y.2) ⟨(_, _), (if_neg n).mpr ⟨rfl, rfl⟩⟩)⟩
  have := epsilon_spec (p := fun y : Dg × Dg => Hy B u lf k p q y.1 y.2) ⟨(lo, hi), h⟩
  dsimp only; generalize epsilon (fun y : Dg × Dg => Hy B u lf k p q y.1 y.2) = y at this; obtain ⟨⟨⟩, ⟨⟩⟩ := y; cases lo; cases hi; unfold Hy at h this; split at h <;> simp only [*, if_true, if_false] at this
  exacts [by cases f _ _ _ h this; rfl, Prod.ext (this.1.trans h.1.symm) (this.2.trans h.2.symm)]
variable (t : Text) (A : (ℕ → K) → Prop) (Ψ : (ℕ → K) → List (Tab (List K)) → Prop)
/-- THE HYPOTHESIS: no hash in it. Ψ σ U = the relation holds for the port words of σ and a table near U. -/
def Sound (ε : ℝ) : Prop := (go t A t.sp 0 []).Safe ε (fun U a => ∀ σ, On σ a ∧ σ t.mc &&& .ofNat 64 (2 ^ 64 - 2 ^ t.jm) = 0#64 ∧ A σ → Ψ σ U) []
def Down (T : Array RowChecker.Row) (cap : ℕ) (m : Map) (D : Finset (In × Cell)) : Prop := (∀ z y y', prim (· ∈ D) (z, y) → prim (· ∈ D) (z, y') → y = y') ∧
  ∀ w, Tb (Hy (prim (· ∈ D))) T cap w → ∃ tr a, (hf t).fmt.Acc (· ∈ D) () (norm (go t A t.sp 0 []) default) [] tr a ∧ Ψ (w ∘ m.c) ((hf t).fmt.tabs (· ∈ D) () tr)
variable {t A Ψ}
/-- THE STEP DOWN TO THE CHILD. BLAKE3's cipher ideal, Q calls both ways: every witness of the leaf has its child's rows, decoded from the log. -/
theorem stepC {T cap find m ε} (h : check t T cap find m = true) (hA : ∀ (Lg : Calls) (c : Cf) w, (∀ u lf k p q lo hi, Lg u lf k p q lo hi → c u lf k p q = (lo, hi)) → Tb Lg T cap w → (∀ r ∈ t.rows, r.Holds (w ∘ m.c)) → A (w ∘ m.c))
    (s : Sound t A Ψ ε) (e : 1 / 2 ^ 192 ≤ ε) {β : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (P : OP _ (In × Cell) β) (hQ : ∀ ω, (P.calls (bun.ideal.ans ω)).length ≤ Q) :
    bun.ideal.Pr (fun ω => ¬ Down t A Ψ T cap m (bun.ideal.log ω P ∅)) ≤ BlakeCipher.ρ * (Q * ε + 1 / 2 * Q ^ 2 / 2 ^ 256) := by
  refine (Ideal.Pr_mono _ fun ω => mt fun k => ?_).trans (knowH (N := hf t) s e q P hQ)
  have g := bun.ideal.log_gr ω P ∅ fun _ m => (notMem_empty _ m).elim
  have f : ∀ z y y', prim (· ∈ bun.ideal.log ω P ∅) (z, y) → prim (· ∈ bun.ideal.log ω P ∅) (z, y') → y = y' := fun z y y' ⟨c, a, b⟩ ⟨c', a', b'⟩ => by cases show c = c' from (g _ a).symm.trans (g _ a'); exact b.symm.trans b'
  refine ⟨f, fun w x => ?_⟩
  obtain ⟨c, hc, -⟩ := hy_fun f
  obtain ⟨o, a, b⟩ := rows_ex (fun _ _ _ _ _ _ y z => (if_pos ⟨rfl, z⟩).mp y) h x.1 x.2.1 x.2.2 (hA _ c w hc x)
  exact (k o b).imp fun _ z => ⟨o, z.1, z.2 _ a⟩
/-! An oracle proof p on whole messages; Rn σ = p accepts on the values that σ gives the words of the text. b = words since the last coin. -/
variable {α : Type} (t) (σ : ℕ → K)
def Sees (s : Sp) (c : Cell) : Prop := (c 0).hi.d &&& .ofNat 64 (2 ^ s.g - 1) = 0#64 ∧ (c 0).hi.l = (List.range' (256 * s.b + 180) 4).map σ ∧ sqw s c = (s.sq.flatMap outs).map σ
def nx (s : Sp) (μ : K) : K := if s.b = t.mb then σ (256 * s.b + 168 + t.mi) else μ
def Rq (l : ℕ) (f : IOP (List K) Cell (List K) α → Prop) : List (Qr × ℕ × ℕ) → IOP (List K) Cell (List K) α → Prop
  | [], p => f p
  | q :: r, p => ∃ k, p = .read l (q.2.1 + 2 ^ t.dp l * q.1.j) k ∧ (On σ (bd q) → ∀ w, On σ (q.1.cols.zip (pad (t.nw l) w)) → Rq l f r (k w))
/-- the shape of one round: the message, a table if c, empty messages, the coin -/
inductive Rd (m : List K) : Bool → Bool → IOP (List K) Cell (List K) α → (Cell → IOP (List K) Cell (List K) α) → Prop
  | coin {u n k} : Rd m u false (.coin n k) k
  | com {u n p k} : Rd m u false p k → Rd m u true (.commit n p) k
  | snd {u c n f k} : Rd m false c (f (if u then m else [])) k → Rd m u c (.send n f) k
def Rn (φ : α → Prop) : List Sp → K → List K → IOP (List K) Cell (List K) α → Prop
  | [], _, _, p => ∃ a, p = .ret a ∧ φ a
  | s :: l, μ, b, p => let b := b ++ (List.range' (256 * s.b + 168) 8).map σ
    if s.hi then ∃ k, Rd b true (s.cm ≠ 0) p k ∧ ∀ c, Sees σ s c → Rq t σ s.l (Rn φ l (nx t σ s μ) []) (pos s (t.dp s.l) t.jm (nx t σ s μ) (sqw s c)) (k c) else s.cm = 0 ∧ s.ix = [] ∧ Rn φ l (nx t σ s μ) b p
variable {t σ} {ε : ℝ} {Φ : List (Tab (List K)) → α → Prop}
theorem Rd.fn {m u c p} {k k' : Cell → IOP (List K) Cell (List K) α} (h : Rd m u c p k) (h' : Rd m u c p k') : k = k' := by induction h <;> cases h' <;> simp_all
theorem Rd.safe {m u c p k U} (h : Rd m u c p k) (s : p.Safe ε Φ U) : (if c then IOP.commit 0 (.coin 0 k) else .coin 0 k).Safe ε Φ U := by
  induction h generalizing U with | coin => exact s | com _ ih => exact fun v => ih (s v) | snd _ ih => exact ih (s _)
theorem zip_eq : ∀ (c : List ℕ) (w : List K), w.length = c.length → On σ (c.zip w) → w = c.map σ
  | [], [], _, _ => rfl
  | _ :: c, _ :: w, l, h => by rw [List.map_cons, zip_eq c w (Nat.succ.inj l) fun e m => h e (.tail _ m)]; exact congrArg (· :: _) (h _ (.head _)).symm
/-- each path that the text accepts is a path of p -/
theorem link (e0 : 0 ≤ ε) (mi : t.mi < 8) {φ : (ℕ → K) → α → Prop} {Θ} (fin : ∀ U a, (∀ σ, On σ a → σ t.mc &&& .ofNat 64 (2 ^ 64 - 2 ^ t.jm) = 0#64 ∧ A σ → ∃ x, φ σ x ∧ Φ U x) → Θ U a) : ∀ l μ a b (p : IOP (List K) Cell (List K) α) U,
    (∀ σ, On σ a → σ t.mc &&& .ofNat 64 (2 ^ 64 - 2 ^ t.jm) = 0#64 ∧ A σ → p.Safe ε Φ U ∧ Rn t σ (φ σ) l μ b p) → (go t A l μ a).Safe ε Θ U
  | [], μ, a, b, p, U, h => by
    rw [go]; split; swap; trivial
    exact fin _ _ fun σ o x => by obtain ⟨s, y, rfl, z⟩ := h σ o x; exact ⟨y, z, s⟩
  | s :: l, μ, a, b, p, U, h => fun m => by
    dsimp only; generalize hm : pad 8 m = m
    have lm : m.length = 8 := by simp [← hm, pad]
    have em : ∀ σ, On σ (a ++ (List.range' (256 * s.b + 168) 8).zip m) → On σ a ∧ m = (List.range' (256 * s.b + 168) 8).map σ ∧ (if s.b = t.mb then m.getD t.mi 0 else μ) = nx t σ s μ := fun σ o =>
      have o := List.forall_mem_append.1 o; have e := zip_eq _ _ (by simpa using lm) o.2; ⟨o.1, e, by rw [nx, e]; simp [mi]⟩
    generalize (if s.b = t.mb then m.getD t.mi 0 else μ) = ν, a ++ (List.range' (256 * s.b + 168) 8).zip m = a' at em
    have rd : ∀ (b : List K) (U : List (Tab (List K))) (qs : List (Qr × ℕ × ℕ)) (a : Bd) (p : IOP (List K) Cell (List K) α), (∀ σ, On σ a → σ t.mc &&& .ofNat 64 (2 ^ 64 - 2 ^ t.jm) = 0#64 ∧ A σ → p.Safe ε Φ U ∧ Rq t σ s.l (Rn t σ (φ σ) l ν b) qs p) → (reads s.l (t.dp s.l) (t.nw s.l) qs a (go t A l ν)).Safe ε Θ U := by
      intro b U qs; induction qs with
      | nil => exact fun a p => link e0 mi fin l ν a b p U
      | cons q r ih =>
        refine fun a p h w e => ih _ (match p with | .read _ _ k => k w | p => p) fun σ o x => ?_
        simp only [On, List.forall_mem_append] at o; obtain ⟨s, k, rfl, y⟩ := h σ o.1.1 x; exact ⟨s w e, y o.2 w o.1.2⟩
    have all : ∀ {k : Cell → Tree} {U}, (∀ c, (k c).Safe ε Θ U) → (IOP.coin 0 k).Safe ε Θ U := fun x => by simp only [IOP.Safe, x, not_true, filter_false, card_empty, Nat.cast_zero]; positivity
    have ap : ∀ {σ a b c}, On σ (a ++ b ++ c) → On σ a ∧ On σ b ∧ On σ c := fun o => by simpa only [On, List.forall_mem_append, and_assoc] using o
    by_cases z : ∃ σ, On σ a' ∧ σ t.mc &&& .ofNat 64 (2 ^ 64 - 2 ^ t.jm) = 0#64 ∧ A σ; swap
    · have : ∀ U c (d : Prop) [Decidable d] (e : Bd × Bd), (if d then reads s.l (t.dp s.l) (t.nw s.l) c (a' ++ e.1 ++ e.2) (go t A l ν) else .rej).Safe ε Θ U := fun U c d _ e => by
        split; exacts [rd [] _ _ _ .rej fun σ o x => (z ⟨σ, (ap o).1, x⟩).elim, trivial]
      split; exacts [all fun c => this _ _ _ (_, _), fun u => all fun c => this _ _ _ (_, _)]
    obtain ⟨σ0, o0, x0⟩ := z
    obtain ⟨s0, r0⟩ := h σ0 (em _ o0).1 x0
    rw [Rn] at r0; cases hi : s.hi <;> simp only [hi, if_true, if_false, Bool.false_eq_true] at r0 ⊢
    · rw [if_pos r0.1]; refine all fun c => ?_
      split; swap; trivial
      refine rd (b ++ m) _ _ _ p fun σ o x => ⟨s0, ?_⟩
      have e := em σ (ap o).1; have := (h σ e.1 x).2; rw [Rn] at this; simp only [hi, if_false, Bool.false_eq_true, ← e.2.1, ← e.2.2] at this
      simpa only [pos, r0.2.1, List.zipIdx_nil, List.flatMap_nil, Rq] using this.2.2
    obtain ⟨k, r0, -⟩ := r0
    have key : ∀ U, (IOP.coin 0 k).Safe ε Φ U → IOP.Safe ε Θ (.coin 0 fun c => if (c 0).hi.d &&& .ofNat 64 (2 ^ s.g - 1) = 0#64 then reads s.l (t.dp s.l) (t.nw s.l) (pos s (t.dp s.l) t.jm ν (sqw s c))
        (a' ++ (List.range' (256 * s.b + 180) 4).zip (c 0).hi.l ++ (s.sq.flatMap outs).zip (sqw s c)) (go t A l ν) else .rej) U := fun U y => le_trans (Fmt.card_mono fun c => mt fun v => (by
      dsimp only
      split; swap; trivial
      refine rd [] _ _ _ (k c) fun σ o x => ⟨v, ?_⟩
      have e := em σ (ap o).1; have := (h σ e.1 x).2; rw [Rn] at this; simp only [hi, if_true, ← e.2.1, ← e.2.2] at this
      obtain ⟨k', r, g⟩ := this; rw [← (em _ o0).2.1] at r0; cases r.fn r0
      exact g c ⟨‹_›, zip_eq _ _ rfl (ap o).2.1, zip_eq _ _ (by simp [sqw, List.length_flatMap, outs, Rows.D.l]) (ap o).2.2⟩)) y
    have := r0.safe s0
    split <;> simp only [*, ne_eq, not_true, not_false_iff, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] at this
    exacts [key _ this, fun u => key _ (this u)]
#print axioms stepC
#print axioms link
end CompiledCircuits.MaskedVerifierText
