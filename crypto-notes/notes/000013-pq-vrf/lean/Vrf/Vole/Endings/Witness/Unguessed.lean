import Vrf.Vole.Endings.Witness.Pins
import Vrf.Vole.Endings.Proof.Complete
import Vrf.Vole.Witness.Hide
import Vrf.Nizk.Proof.Rom
/-! # The guesses are needed, and a query that is no guess does not win -/
noncomputable section
namespace Vrf.Vole.Witness
open Classical Common Gadget Fintype Nizk
open scoped ENNReal

section Any
variable {Z St W P K α : Type} {V : Z → Type} {rel : St → W → Prop} (Γ : System rel V P K)
abbrev Alone (V : Z → Type) (St W P : Type) := Asker (G := Empty) (fun _ => Unit) V St W P
def hashing (p : Prog Z V α) : Alone V St W P α := p.via fun z => call (Ask.hash z)
def request (s : St) (w : W) : Alone V St W P (Option P) := call (R := Ask.Reply _ V P) (Ask.prove s w)
theorem real_hashing (p : Prog Z V α) (L) : (hashing p).serve Γ.realHost L = (·, L) <$> own p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg _ (funext ih)
theorem sim_hashing (p : Prog Z V α) (u) : Leaves (fun r => r.2.1 = u.1 ∧ r.2.2.1 = u.2.1) ((hashing p).serve Γ.simHost u) := by
  induction p using Prog.induction_do generalizing u with
  | hp a => exact ⟨rfl, rfl⟩
  | hs β l k ih => exact fun a => ih a u
  | hc z k ih =>
    simp only [hashing, via_bind, via_call, serve_seq, serve_call, System.simHost, bind_map_left]
    exact Hop.leaves_bind (Hop.leaves_true _) fun v _ => ih v (u.1, u.2.1, ⟨z, v⟩ :: u.2.2)
end Any
theorem one_entry {A B : Type} [Fintype A] [Fintype B] [Nonempty B] {i : Fintype (A → B)} (a : A) (b : B) :
    mean (unif (A → B)) (fun o => ind (o a = b)) = (card B : ℝ≥0∞)⁻¹ := by
  cases Subsingleton.elim i Pi.instFintype
  rw [Ideal.mean_unif_update a]
  simp only [Function.update_self, mean_const, mean_ind_eq, unif_apply]
theorem top_sibling {Z H : Type} {V : Z → Type} (g : (z : Z) → V z) (T) (a δ : Bits H) :
    ∀ n j, (val g (revealTree T a δ n j)).1 0 = a + (j 0 + 1) • δ
  | 0, _ => rfl
  | n + 1, j => by
    simp only [revealTree, val_bind, val_pure]
    exact (Fin.snoc_castSucc (α := fun _ => Bits H) _ _ 0).trans (top_sibling g T a δ n _)

variable (F : LeanForm) (μ : Ending F.X) (x : F.R.St × F.R.Say) (w : Bits F.S.Wit)
abbrev Player := Alone (Pt.Ans (S := F.S) (R := F.R) (X := F.X)) (F.R.St × F.R.Say) (Bits F.S.Wit) (Proof (F.opsAt μ)) Prop
def tops := let O := F.opsAt μ; do O.coins x.1 (← O.salt x.1 (← O.nonce)) w
/-- It knows the witness, hashes the salt and the coins, asks for the proof, and compares the top of tree i with the opening. -/
def replay (i : Fin F.G.τ) : Player F μ := do
  let a ← hashing (tops F μ x w)
  let π ← request x w
  pure (∀ p ∈ π, (p.opening : F.G.Pos → Bits F.Head) ⟨i, 0⟩ = a.1 i ∨ (p.opening : F.G.Pos → Bits F.Head) ⟨i, 0⟩ = a.1 i + w ∘ .inl)
/-- **With no guess counted, derived coins tell the worlds apart,** at each ending. -/
theorem unguessed (i r) (co : F.co = .derived r) (t : F.t = 0) (h : (Outer.leak (S := F.S) F.R).hiding.rel x w) :
    1 - (F.fakerAt μ).stuck - 2 / 2 ^ card F.Head ≤
      (F.systemAt μ (Outer.leak (S := F.S) F.R).hiding).slack (rom .closed Pt.law) (replay F μ x w i) := by
  let Γ := F.systemAt μ (Outer.leak (S := F.S) F.R).hiding
  let O := F.opsAt μ; let A := F.fakerAt μ
  have hT : O.T.Correct fun _ => True := leanCorrect _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => by split <;> first | exact noDraw_call _ | trivial
  have hO : O.Plain := hashed_plain μ.plain_chain
  have ad : Γ.Admits [] x w := ⟨h, fun _ _ h => nomatch h⟩
  have n (c) (e : c = .derived r) : let O := leanOps F.G F.z (μ.chain (S := F.S) F.R) F.sa c
      NoDraw O.nonce ∧ ∀ σ, NoDraw (O.coins x.1 σ w) := by subst e; exact ⟨trivial, fun _ => noDraw_map _ (noDraw_call _)⟩
  obtain ⟨n1, n2⟩ : NoDraw O.nonce ∧ ∀ σ, NoDraw (O.coins x.1 σ w) := n _ co
  have real : (rom .closed Pt.law).Pr (Γ.real (replay F μ x w i)) = 1 := by
    let p := tops F μ x w
    have np : NoDraw p := noDraw_bind n1 fun _ => noDraw_bind (hO.salt ..) n2
    have e : Γ.real (replay F μ x w i) = own (do let a ← p; let π ← Γ.prove x w; pure (a, π)) >>= fun y => pure
        (∀ p ∈ y.2, (p.opening : F.G.Pos → Bits F.Head) ⟨i, 0⟩ = y.1.1 i ∨ (p.opening : F.G.Pos → Bits F.Head) ⟨i, 0⟩ = y.1.1 i + w ∘ .inl) := by
      simp only [System.real, replay, request, serve_seq, real_hashing, serve_call, serve_pure, System.realHost, bind_map_left,
        _root_.map_bind, map_pure, own_bind, LawfulMonad.bind_assoc]
      refine bind_congr fun a => ?_
      rw [if_pos ad, bind_map_left]; rfl
    refine le_antisymm (Env.pr_le_one ..) ?_
    rw [Env.pr_eq_mean, ← ENNReal.toReal_one, e]
    refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one ..) (le_mean _ fun u hu => ?_)
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
    refine le_of_le_of_eq (le_mean _ fun y hy => ?_) (System.mean_own_seq Pt.law _ _ _ _ _ _).symm
    refine le_of_eq ((mean_lawWith_pure ..).trans (ind_pos fun π hπ => ?_)).symm
    obtain ⟨g, hg⟩ := exists_extends Pt.law y.2
    have m := (mem_fixed_of_ro Pt.law hy hg).2
    rw [fixed_bind_val g np] at m
    obtain ⟨o, m, e⟩ := (mem_fixed_bind g).1 m
    obtain ⟨z, hz, m⟩ := (mem_fixed_bind g).1 m
    obtain rfl : z = (w, x.2) := by
      have : z ∈ ((PMF.pure (w, x.2)).bind PMF.pure).support := hz
      simpa using this
    have e : y.1 = (val g p, o) := (mem_fixed_val g (p := pure _) trivial).1 e
    rw [e] at hπ ⊢
    obtain rfl : o = some π := hπ
    have m : some π ∈ (fixed g (μ.prove O x w)).support := m
    rw [μ.prove_draft, fixed_bind_val g n1, fixed_bind_val g (hO.salt ..), fixed_bind_val g (n2 _),
      mem_fixed_val g (noDraw_bind (Ops.noDraw_draft hT hO ..) fun _ => noDraw_map _ (μ.noDraw_search (μ.noDraw_last) (hT.reveal _ _ _) _)),
      val_bind, val_map, eq_comm, Option.map_eq_some_iff] at m
    obtain ⟨y, hy, rfl⟩ := m
    have o := ((μ.val_search _).1 y hy).2.2
    have top (σ a c o) (h : val g (O.T.reveal σ a (w ∘ .inl) c) = some o) :
        (o : F.G.Pos → Bits F.Head) ⟨i, 0⟩ = (a : Fin F.G.τ → Bits F.Head) i + (part c i 0 + 1) • (w ∘ .inl) := by
      simp only [O, LeanForm.opsAt, leanOps, hashed, leanTrees, val_map, val_allD] at h
      cases h; exact top_sibling ..
    have : (y.2.2 : F.G.Pos → Bits F.Head) ⟨i, 0⟩ = (val g p).1 i + (part y.2.1 i 0 + 1) • (w ∘ .inl) := by
      simp only [p, tops, val_bind]; exact top _ _ _ _ o
    have e (d) : ((val g (O.draft x w (val g O.nonce) (val g (O.salt x.1 (val g O.nonce))) d)).2 y).opening = y.2.2 := by
      simp only [Ops.draft, val_bind, val_pure]
    rcases F2_cases (part y.2.1 i 0 + 1) with b | b <;> rw [b] at this
    · exact .inl ((congrFun (e _) _).trans (this.trans (by rw [zero_smul, add_zero])))
    · exact .inr ((congrFun (e _) _).trans (this.trans (by rw [one_smul])))
  have ideal : (rom .closed Pt.law).Pr ((fun r => r.1 ∨ Γ.Hit r.2) <$> (replay F μ x w i).serve Γ.simHost ([], Γ.start, [])) ≤
      A.stuck + 2 / 2 ^ card F.Head := by
    have hs : A.stuck = (mean A.plan fun p => ind (A.found p = .none)).toReal := by rw [mean_ind]; rfl
    have fin : (2 : ℝ≥0∞) * (2 ^ card F.Head : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by simp)
    rw [Env.pr_eq_mean, hs, show (2 / 2 ^ card F.Head : ℝ) = (2 * (2 ^ card F.Head : ℝ≥0∞)⁻¹).toReal by simp [div_eq_mul_inv],
      ← ENNReal.toReal_add (mean_ind_ne_top _ _) fin]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨mean_ind_ne_top _ _, fin⟩) (mean_le _ fun u hu => ?_)
    simp only [replay, request, serve_seq, serve_call, serve_pure, _root_.map_bind, map_pure]
    refine (mean_lawWith_seq ..).trans_le (mean_le _ fun ⟨⟨a, L, s, l⟩, e, T⟩ ha => ?_)
    obtain ⟨rfl, rfl⟩ : L = [] ∧ s = Γ.start := lawWith_leaves (sim_hashing Γ _ _) _ _ ha
    have miss (u) : ¬ Γ.Hit u := fun ⟨_, _, z, _, k⟩ => by
      have : Γ.guess u.2.1 z = [] := (congrArg (List.take · _) t).trans List.take_zero
      exact List.not_mem_nil (this ▸ k)
    simp only [System.simHost]
    rw [if_pos ad, bind_map_left]
    refine (System.mean_own_seq Pt.law _ _ _ _ _ _).trans_le ?_
    let B (o : F.G.Pos → Bits F.Head) : Prop := o ⟨i, 0⟩ = a.1 i ∨ o ⟨i, 0⟩ = a.1 i + w ∘ .inl
    refine le_trans (mean_mono _ fun y _ => (mean_lawWith_pure ..).trans_le
      (ind_mono (p' := ∀ p ∈ y.1.1, B p.opening) fun k => k.resolve_right (miss _))) ?_
    have same : (Γ.simulate x Γ.start).Same ((fun m => (m.map (·.π), [(x, m)])) <$> O.fake A x) := Prog.Same.sample_pure _ _
    rw [same, mean_lawWith_map, O.parts.2 A x]
    refine (mean_lawWith_seq ..).trans_le (mean_le _ fun sent _ => (mean_lawWith_seq ..).trans_le (mean_le _ fun σ _ => ?_))
    rw [mean_lawWith_sample_seq, ← mean_add_const]
    refine mean_mono _ fun p _ => ?_
    rcases A.found p with _ | ⟨j, c⟩
    · exact (mean_ind_le_one ..).trans ((ind_pos rfl).ge.trans le_self_add)
    simp only [mean_lawWith_sample_seq]
    have rare (b : Bits F.Head) : mean (unif (F.G.Pos → Bits F.Head)) (fun o => ind (o ⟨i, 0⟩ = b)) = (2 ^ card F.Head : ℝ≥0∞)⁻¹ := by
      rw [one_entry]; simp [ZMod.card]
    refine le_trans (mean_mono _ fun o _ => mean_le _ fun d _ => mean_le _ fun y hy => ind_mono (p' := B o) fun k => ?_)
      (le_trans ?_ le_add_self)
    · refine lawWith_leaves (P := fun m : Option (O.Made A) => (∀ p ∈ m.map (·.π), B p.opening) → B o)
        (Hop.leaves_bind (P := (·.isSome)) (Hop.leaves_map _ fun _ => rfl) fun y hy => ?_) _ y hy k
      rcases y with _ | y
      · cases hy
      · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_map _ fun _ a => a _ rfl
    · rw [two_mul]
      nth_rewrite 1 [← rare (a.1 i)]
      rw [← rare (a.1 i + w ∘ .inl), ← mean_add]
      exact mean_mono _ fun o _ => ind_or_le ..
  rw [System.slack_eq, real]; linarith
/-- It asks for a proof, makes one query, and rejects. -/
def idle (z : Pt (S := F.S) F.R F.X) : Player F μ := do
  let _ ← request x w; let _ ← hashing (call z); pure False
/-- A query that asks for no coins, label, node or leaf is never counted as a right guess. -/
theorem idle_loses (z) (h : (z matches .coins .. | .label .. | .node .. | .leaf ..) = false) :
    (F.systemAt μ (Outer.leak (S := F.S) F.R).hiding).slack (rom .closed Pt.law) (idle F μ x w z) = 0 := by
  let Γ := F.systemAt μ (Outer.leak (S := F.S) F.R).hiding
  rw [System.slack_eq, pr_zero, pr_zero, sub_zero]
  · simp only [idle, hashing, request, via_call, serve_seq, serve_call, serve_pure, _root_.map_bind, map_pure]
    refine Hop.leaves_bind (P := fun r => r.2.2.2 = []) ?_ fun r hr => ?_
    · simp only [System.simHost]; split
      exacts [Hop.leaves_map _ fun _ => rfl, rfl]
    · simp only [System.simHost, bind_map_left]
      refine Hop.leaves_bind (Hop.leaves_true _) fun v _ => ?_
      rintro (⟨⟨⟩⟩ | ⟨y, -, z', hz, k⟩)
      obtain rfl : z' = ⟨z, v⟩ := by simpa [hr] using hz
      obtain ⟨m, δ, -, k, -⟩ := (pin_guess (F.opsAt μ) (F.fakerAt μ) _ F.co.once _).1 _ _ _ _ k
      rcases (pin_leanGuess F μ ..).1 k with ⟨⟨_, e⟩, -⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> subst e <;> cases h
  · simp only [System.real, idle, serve_seq, serve_pure, _root_.map_bind, map_pure]
    exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => id
end Vrf.Vole.Witness
