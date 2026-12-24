import Hiding.Proofs.StalePoints
import Hiding.Proofs.SimulatorHop
/-! The join: the last clause of Hides. -/
open Finset Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core CallFormat MarkedBlocks
variable {α β : Type}
/-- The first part of a tree ends without a look at the rest. -/
theorem part' : ∀ (t : Q β) g ms (l : List Ans), ∃ x : Option β, ∀ f : β → Q α, ∀ o ∈ (l.foldl goZ ⟨t.bind f, g, ms⟩).t.out,
    ∃ b ∈ x, ∃ g ms, ∃ l : List Ans, o ∈ (l.foldl goZ ⟨f b, g, ms⟩).t.out
  | .done b, g, ms, l => ⟨b, fun _ _ e => ⟨b, rfl, g, ms, l, e⟩⟩
  | .ask .., _, _, [] => ⟨none, nofun⟩
  | .ask p n k, g, ms, a :: l => let s := goZ ⟨.ask p n k, g, ms⟩ a; part' (k ((g p).getD (mix (n.bind fun m => if cZ p m a then m.put else none) a))) s.g s.ms l
namespace Play
variable {V : Validator} {T : ℕ} (P : Play V 0) (ω : Tape T)
theorem marks' (n) : P.Marks (P.eff' ω) n ↔ n ∈ (P.fin' (.ofFn ω)).ms.map (·.2) := by
  simp only [marks_iff, ofFn_eff', st_eff', List.mem_map, Prod.exists, exists_eq_right]
theorem says_iff : P.Says (P.eff' ω) ↔ ∃ o ∈ (P.fin' (.ofFn ω)).t.out, o.bs = [] := by
  rw [Says, show P.t.go _ (fun _ => none) = (P.st _).t from go_step _ P.t.init, ofFn_eff', st_eff']
  cases (P.fin' _).t <;> simp [Q.out]
theorem fails_iff : P.Fails (P.eff' ω) ↔ 3 ∈ (P.fin' (.ofFn ω)).ms.map (·.2.u) := by simp only [Fails, marks', List.mem_map, exists_exists_and_eq_and]
theorem shadow_of : Shd (P.fin' (.ofFn ω)) → P.Shadow (P.eff' ω) := fun ⟨m, a, b, p, c, d⟩ => by
  rw [← st_eff', ← ofFn_eff', ← take_all, ← P.G_st _ T le_rfl, G_eq] at c
  obtain ⟨_, c⟩ := Option.ne_none_iff_exists'.1 c
  obtain ⟨j, -, rfl, -⟩ := tab_src c
  exact ⟨m, j, (P.marks' ω m).2 a, j.2, d.imp (.imp_left fun _ => by omega) (.imp_left fun _ => by omega)⟩
end Play
variable {W : Warden} {B : Prover W.Files} (X : Scene W) (n : ℕ)
namespace Scene
noncomputable def play (B : Prover W.Files) (r : Coin) (σ : Fin X.R → Lot × Luck) : Play B.V 0 := ⟨r, nofun, X.Z.top B n ((List.ofFn σ)[·]?) r⟩
theorem mean_eq' (f) : X.mean B n f = (U Coin).E fun r => (U _).E fun σ => (U (Tape X.T × (Fin X.N → Tape X.T))).E fun z =>
    f (X.play n B r σ) ((X.play n B r σ).eff' z.1) z.2 := by
  simp only [mean, avg, Q.bind, play_bind]
  exact (mean_pair _ _).trans (E_pair _)
theorem pr_eq (E) : X.pr B n E = (U Coin).E fun r => (U _).E fun σ => (U (Tape X.T)).P fun ω => E (X.play n B r σ) ((X.play n B r σ).eff' ω) :=
  (X.mean_eq' n _).trans (Law.E_congr _ fun r => Law.E_congr _ fun σ => (E_pair _).trans (Law.E_congr _ fun ω => Law.E_const _ (ind (E (X.play n B r σ) ((X.play n B r σ).eff' ω)))))
theorem fair (r σ) : (X.play n B r σ).Fair' := fun l => by
  suffices let s := (X.play n B r σ).st l; Al ⊤ (fun g _ p m _ => FairZ g p m) s.t s.g s.ms ∧ ∀ z ∈ s.ms, s.g z.1 ≠ none ∧ FairZ s.g z.1 z.2 from fun z m => (this.2 z m).2
  induction l using List.reverseRecOn with
  | nil => exact ⟨⟨nofun, fun _ _ _ _ _ _ _ => play_fair (fun _ => play_fair (fun _ _ _ _ => by trivial) _) _ _ _ _⟩, nofun⟩
  | append_singleton l a ih =>
    rw [Play.st_snoc]
    exact ⟨ih.1.step a, ih.1.keeps (Ψ := fun g _ p m => FairZ g p m) (fun _ _ _ _ _ => id) (fun _ _ _ _ _ _ l _ => .mono l) ih.2 a⟩
theorem unsound (R : PartsL B.V) : X.pr B n (fun P ω => ∃ x r, P.Ends ω x r ∧ ¬ R.Sound x.c x.files) ≤ 1 / 2 ^ 110 := by
  rw [pr_eq, Law.E_comm]
  refine Law.E_le _ fun σ => (Law.E_comm ..).trans_le (Law.E_le _ fun ω => ?_)
  obtain ⟨y, h⟩ := part' (α := Out B.V) (.ask [] none fun _ => X.Z.play B n ((List.ofFn σ)[·]?) (fun y j => .done (y, j)) 0) (fun _ => none) [] (.ofFn ω)
  replace h : ∀ r x R, (X.play n B r σ).Ends ((X.play n B r σ).eff' ω) x R → ∃ b ∈ y, b.1.1 = x.c ∧ b.1.2.1 = x.files := fun r x _ e => by
    obtain ⟨b, m, g, ms, l, u⟩ := h (fun b => (b.1.2.2 r).play B n ((List.ofFn σ)[·]?) (fun o _ => .done ⟨b.1.1, b.1.2.1, o.1, ⟨[], [], [], [], []⟩⟩) b.2) x
      (by simp only [Q.bind, play_bind]; exact ((Play.ends_iff' _ ω).1 e).1)
    have k : ∀ {Ω Φ} (l : List Ans) (s : Ms (Out B.V)), Al Ω Φ s.t s.g s.ms → Al Ω Φ (l.foldl goZ s).t (l.foldl goZ s).g (l.foldl goZ s).ms :=
      fun l => l.rec (fun _ => id) fun _ _ ih s h => ih _ (h.step _)
    exact ⟨b, m, (k (Ω := fun o => b.1.1 = o.c ∧ b.1.2.1 = o.files) _ _ (play_fair (fun _ _ _ _ => by exact ⟨rfl, rfl⟩) _ _ _ _)).out u⟩
  obtain _ | y := y
  · exact Law.E_le _ fun r => (ind_neg fun ⟨x, _, e, _⟩ => nomatch h r x _ e).trans_le (by positivity)
  · refine le_trans (Law.E_mono _ fun r => ind_mono fun ⟨x, _, e, u⟩ => ?_) ((mean_eq _ inferInstance _).symm.trans_le (R.few y.1.1 y.1.2.1))
    obtain ⟨_, ⟨⟩, a, b⟩ := h r x _ e
    exact a ▸ b ▸ ⟨⟨_, _, fun v => nomatch v.symm.trans e.2⟩, u⟩
noncomputable def old (B : Prover W.Files) : ℝ := (U Coin).E fun r => (U (Fin X.R → Lot × Luck)).E fun σ => (U (Tape X.T)).P fun ω => ¬ NewT (B := B) X.Z n σ r (.ofFn ω)
theorem old_le : X.old n B ≤ 2 * X.pr B n Play.Shadow + X.pr B n Play.Stall + 64 * (X.T + 1) ^ 2 / 2 ^ 256 := by
  refine (Law.E_mono _ fun r => stale X.Z n r).trans ?_
  simp only [pr_eq, two_mul, Law.E_add, Law.E_const]
  have a := Law.E_mono (U Coin) fun r => Law.E_mono (U _) fun σ => Law.P_mono (U (Tape X.T)) (X.play n B r σ).shadow_of
  exact add_le_add (add_le_add (add_le_add a a) (Law.E_mono _ fun r => Law.E_mono _ fun σ => Law.P_mono _ fun ω => Pair.mono fun _ => .imp fun m =>
    .imp_left ((X.play n B r σ).marks' ω m).2)) (div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) X.T]) (by positivity))
theorem fails_le (h : FailsLe B n) : X.pr B n Play.Fails ≤ X.old n B + X.R / 2 ^ 200 ∧ (n = 1 → X.pr B 0 Play.Fails ≤ X.old n B + X.R / 2 ^ 200) := by
  have k := add_le_add (le_refl (X.old n B)) (h X.Z X.T X.R)
  simp only [old, Hg.pr, ← Law.E_add, pr_eq, Play.fails_iff] at k ⊢
  exact ⟨le_trans (Law.E_mono _ fun r => Law.E_mono _ fun σ => (Law.P_mono _ fun ω x => or_iff_not_imp_left.2 fun c => ⟨(not_not.1 c).real, List.mem_map.1 x⟩).trans (Law.P_or ..)) k,
    fun e => by
      subst e
      exact le_trans (Law.E_mono _ fun r => (hop_le X.Z r fun _ l => 3 ∈ l).trans (Law.E_mono _ fun σ => add_le_add le_rfl (Law.P_mono _ fun ω =>
        .imp (NewT.real _ _ _ _) List.mem_map.1))) k⟩
end Scene
theorem hides_of (lx : ((∀ c fl r g bs, ∀ R ∈ W.run c fl r g bs, R ∈ B.lax c fl r g bs) ∧ Reals B.V ∧ Listed B.V) ∧ Nonempty (PartsL B.V))
    (ra : RareZ B) (p1 : Pass B 1) (p4 : Pass B 4) (sa : Same23 B) : Hides B := ⟨lx.1.1, lx.1.2.1, lx.1.2.2, fun X N0 => by
  have f1 := failsLe one_pos ra p1
  have f4 := failsLe (by decide) ra p4
  have hs := hopSim ra sa
  obtain ⟨R⟩ := lx.2
  intro T ε p δ
  have o1 : _ + _ ≤ δ 1 := add_le_add (X.old_le 1) le_rfl
  refine ⟨?_, ((X.fails_le 1 f1).2 rfl).trans o1, (X.fails_le 4 f4).1.trans (add_le_add (X.old_le 4) le_rfl), ?_, ?_⟩
  · let q := fun (F : Option (Out B.V) → Prop) n => Hg.pr B X.Z X.T X.R n fun l s => F (l.foldl goZ s).t.out
    have a : ∀ F, q F 0 ≤ X.old 1 B + q F 1 ∧ q F 2 ≤ q F 3 + X.R / 2 ^ 200 := fun F => ⟨by
      simp only [q, Scene.old, Hg.pr, ← Law.E_add]
      exact Law.E_mono _ fun r => (hop_le X.Z r fun o _ => F o).trans (Law.E_mono _ fun σ => add_le_add le_rfl (Law.P_mono _ fun ω => And.right)), hs _ _ _ F⟩
    have b : ∀ n, q (∃ o ∈ ·, o.bs = []) n = p n Play.Says ∧ q (¬ ∃ o ∈ ·, o.bs = []) n + p n Play.Says = 1 := fun n => by
      simp only [p, Scene.pr_eq, Play.says_iff, q, Hg.pr, ← Law.E_add, Law.P_not]
      exact ⟨rfl, (Law.E_congr _ fun _ => (Law.E_congr _ fun _ => sub_add_cancel _ _).trans (Law.E_const _ _)).trans (Law.E_const _ _)⟩
    have := abs_le.1 (le_refl |p 1 Play.Says - p 2 Play.Says|)
    exact abs_le.2 ⟨by linarith [a (¬ ∃ o ∈ ·, o.bs = []), b 0, b 1, b 2, b 3], by linarith [a (∃ o ∈ ·, o.bs = []), b 0, b 1, b 2, b 3]⟩
  · rw [Scene.mean_eq']
    exact Law.E_le _ fun r => Law.E_le _ fun σ => by simp only [Play.reads_eq']; exact (E_pair _).trans_le ((Play.reads_le' _).trans_eq (mul_one_div _ _))
  · have f := X.unsound 4 R
    simp only [p, Scene.pr, Scene.mean_eq'] at f ⊢
    refine (Law.E_mono _ fun r => Law.E_mono _ fun σ => Play.one' R (X.fair 4 r σ) N0).trans ?_
    simp only [Law.E_add, Law.E_const]
    exact add_le_add (add_le_add ((add_le_add f le_rfl).trans_eq (by ring)) le_rfl) le_rfl⟩
end ByteValidator
#print axioms ByteValidator.hides_of
