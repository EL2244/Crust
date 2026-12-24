import Vrf.Vole.Sound.Proof.CallsTrees
import Vrf.Vole.Proof.Ending
/-! # The hashed forms are lawful -/
noncomputable section
namespace Vrf.Vole
open Classical Common Finset Gadget Shape

theorem leaves_then {Z α β : Type} {V : Z → Type} {A : β → Prop} {p : Prog Z V α} {f : α → Prog Z V β}
    (h : ∀ x, Leaves A (f x)) : Leaves A (p >>= f) := by
  induction p with
  | ret x => exact h x
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
section Hashed
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}
theorem brief_at (z : Pt R X) : Brief (at' z) 1 := .call z
theorem brief_lastCall (h : X.D) (i) : Brief (lastCall (R := R) h i) 2 :=
  (brief_at _).bind fun _ => .ite ((brief_at _).map _) (.pure _ _)
/-- A hashed form with digests is small if its trees are. -/
theorem small_at (μ : Ending X) {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e sa co} (grow : ∀ σ a δ, Brief (T.grow σ a δ) S.width)
    (reveal : ∀ σ a δ c, Brief (T.reveal σ a δ c) S.width)
    (decides : ∀ σ a δ c, T.reveal σ a δ c = pure none ∨ Leaves (· ≠ none) (T.reveal σ a δ c)) (regrow : ∀ σ c o, Brief (T.regrow σ c o) S.width) :
    (hashed T e (μ.chain R) sa co).Small where
  grow := grow
  reveal := reveal
  decides := decides
  regrow := regrow
  nonce := by cases co; exacts [trivial, trivial, fun _ => trivial]
  salt s r := by cases sa; exacts [brief_at _, .pure _ _, .pure _ _]
  coins s σ w := by
    refine Prog.Calls.map ?_
    cases co; exacts [(brief_at _).2, (brief_at _).2, fun _ => trivial]
  leaf _ _ _ _ := brief_at _
  hash _ _ _ _ := brief_at _
  first _ _ _ _ := brief_at _
  one _ := brief_at _
  second _ _ _ _ := brief_at _
  ask _ _ := brief_at _
  next _ _ _ := brief_at _
  chi _ := ⟨μ.noDraw_chi _, μ.calls_chi _⟩
  third _ _ _ := ⟨μ.noDraw_third .., μ.calls_third ..⟩
  last _ _ := ⟨μ.noDraw_last .., μ.calls_last ..⟩
theorem small_digests {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e sa co} (grow : ∀ σ a δ, Brief (T.grow σ a δ) S.width)
    (reveal : ∀ σ a δ c, Brief (T.reveal σ a δ c) S.width)
    (decides : ∀ σ a δ c, T.reveal σ a δ c = pure none ∨ Leaves (· ≠ none) (T.reveal σ a δ c)) (regrow : ∀ σ c o, Brief (T.regrow σ c o) S.width) :
    (hashed T e (digests R X) sa co).Small := small_at .plain grow reveal decides regrow
end Hashed

theorem LeanForm.small (F : LeanForm) : F.ops.Small := by
  have hT : ∀ σ i n p s, Brief (if h : n < F.G.n i then at' (R := F.R) (X := leanSpace F.G F.Head F.Tail F.Pad F.Com F.dm F.ln F.z)
      (.node σ ⟨i, ⟨n, h⟩, p⟩ s) else pure 0) 1 := fun _ _ _ _ _ => by split; exacts [brief_at _, .pure _ _]
  exact small_digests (fun σ _ _ => .allD_sum fun i => brief_growTree (hT σ i) ..)
    (fun σ _ _ _ => (Brief.allD_sum fun i => brief_revealTree (hT σ i) ..).map _)
    (fun _ _ _ _ => .inr (leaves_then fun _ => Option.some_ne_none _))
    fun σ _ _ => (Brief.allD_sum fun i => brief_regrowTree (hT σ i) ..).map _
theorem Whole.small (F : Whole) : F.ops.Small := by
  have hX : ∀ σ p s, Brief (at' (R := F.R) (X := wholeSpace F.G F.Tail F.Pad F.Seed F.Com F.dm F.ln F.z F.P) (.node σ p s)) 1 :=
    fun _ _ _ => brief_at _
  have hw : F.tree.1.nodes.length + (F.tree.2.nodes.length + 0) ≤ F.S.width := by
    have := F.formed.nodes_le; rwa [card_leaves] at this
  refine small_digests
    (fun σ _ _ => (Tr.brief_grow (hX σ) ..).bind_le (fun _ => (Tr.brief_grow (hX σ) ..).bind fun _ => .pure _ 0) hw)
    (fun σ _ _ _ => .ite (.pure _ _)
      ((Tr.brief_reveal (hX σ) ..).bind_le (fun _ => (Tr.brief_reveal (hX σ) ..).bind fun _ => .pure _ 0) hw))
    (fun σ _ _ _ => by
      dsimp only [wholeTree]; split
      exacts [.inl rfl, .inr (leaves_then fun _ => leaves_then fun _ => Option.some_ne_none _)])
    fun σ _ _ => .ite (.pure _ _) ((Tr.brief_regrow (hX σ) ..).bind_le (fun y => ?_) hw)
  rcases y with _ | ⟨x, o⟩
  · exact .pure _ _
  · refine (Tr.brief_regrow (hX σ) ..).bind fun y => ?_
    rcases y with _ | ⟨x, o⟩ <;> exact .pure _ _

theorem le_nv (S : Shape) (R : Rel S.K S.Wit S.Pad) : 4 * S.width + Fintype.card S.E + 2 * R.more + 8 ≤ nv S R := by
  unfold nv Shape.width; omega
theorem le_np (S : Shape) (R : Rel S.K S.Wit S.Pad) (z : Sizes) :
    3 * S.width + 2 * Fintype.card S.E + 2 * R.more + 7 + 2 * z.counters ≤ np S R z := by
  unfold np nv Shape.width; omega
theorem LeanForm.smallAt (F : LeanForm) (μ : Ending F.X) : (F.opsAt μ).Small :=
  small_at μ F.small.grow F.small.reveal F.small.decides F.small.regrow
theorem Whole.smallAt (F : Whole) (μ : Ending F.X) : (F.opsAt μ).Small :=
  small_at μ F.small.grow F.small.reveal F.small.decides F.small.regrow
namespace Ops.Small
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} (μ : Ending X) {Z : Type} {V : Z → Type} {O : Ops R Z V} (H : O.Small)
include H
theorem searchAt (h) {rv} (hr : ∀ c, Brief (rv c) S.width) (hd : ∀ c, rv c = pure none ∨ Leaves (· ≠ none) (rv c)) (l) :
    Brief (μ.search O h rv l) (2 * l.length + S.width) := by
  induction l with
  | nil => rw [μ.search_nil]; exact .pure _ _
  | cons i l ih =>
    rw [μ.search_cons]
    refine (H.last h i).bind_le (b := 2 * l.length + S.width) (fun c => ?_) (by simp; omega)
    rcases c with _ | c
    · exact ih
    · refine .ite ?_ ih
      rcases hd c with e | e
      · rw [e]; exact ih
      · refine ((hr c).bind_leaves (b := 0) e fun o ho => ?_).mono (by omega)
        rcases o with _ | o
        exacts [(ho rfl).elim, .pure _ _]
theorem upto (x w σ s k) : Brief (O.upto x w σ s k) (S.width + 2 * Fintype.card S.E + 2 * R.more + 5) := by
  obtain ⟨s, m0, tell⟩ := x
  refine ((Brief.allD fun _ => H.leaf ..).bind fun _ => (Brief.all fun _ => H.hash ..).bind fun _ =>
    (Brief.all fun _ => H.hash ..).bind fun _ => (H.first ..).bind fun _ => (H.one _).bind fun _ => (H.second ..).bind fun _ =>
    (H.rounds ..).bind fun _ => (H.chi _).bind fun _ => (H.third ..).bind (b := 0) fun _ => .pure _ _).mono ?_
  rw [card_leaves]; unfold Shape.width; omega
theorem lawfulAt (F : Faker O) (hn : ∀ σ π, (F.note σ π).Calls (fun _ => true) (2 * S.width)) {St W K : Type}
    (U : Outer R St W K) (once : Prop) (t np nv : ℕ) (hv : 4 * S.width + Fintype.card S.E + 2 * R.more + 8 ≤ nv)
    (hp : 3 * S.width + 2 * Fintype.card S.E + 2 * R.more + 7 + 2 * O.C.counters ≤ np) : (μ.system O F U once t).Lawful t np nv nv :=
  have v (s π) : Brief (μ.verify O s π) (2 * S.width + Fintype.card S.E + 2 * R.more + 8) := by
    rw [μ.verify_eq]
    refine (H.salt ..).bind_le (b := 2 * S.width + Fintype.card S.E + (2 * R.more + 5 + 2))
      (fun σ => (H.recover σ π).bind fun y => ?_) (by omega)
    rcases y with _ | ⟨F, q⟩
    exacts [.pure _ _, (H.replay ..).bind fun _ => (H.last ..).map _]
  { H.lawful F hn U once t np nv hv hp with
    plain s π := (Brief.ite (v _ π) (.pure _ _)).1
    prove s w := Prog.Calls.law (.sample_bind fun _ => by
      rw [μ.prove_eq]
      exact H.nonce.bind_le (fun _ => (H.salt ..).2.bind fun σ => (H.coins ..).bind fun y => And.right ((H.grow ..).bind fun _ =>
        (H.upto ..).bind fun _ => (H.searchAt μ _ (H.reveal _ _ _) (H.decides _ _ _) _).map _)) (by rw [List.length_finRange]; omega))
    verify s π := ((Brief.ite (v _ π) (.pure _ _)).2.mono (by omega)).law }
end Ops.Small
theorem endLawful : EndLawful :=
  ⟨fun F μ _ _ _ U => (F.smallAt μ).lawfulAt μ _ (fun σ π => ((F.smallAt μ).labels σ π).2) U _ _ _ _ (le_nv F.S F.R) (le_np F.S F.R F.z),
    fun F μ _ _ _ U => (F.smallAt μ).lawfulAt μ _ (fun σ π => ((F.smallAt μ).labels σ π).2) U _ _ _ _ (le_nv F.S F.R) (le_np F.S F.R F.z)⟩
theorem leanLawful : LeanLawful := fun F _ _ _ U =>
  F.small.lawful _ (fun σ π => (F.small.labels σ π).2) U _ _ _ _ (le_nv F.S F.R) (le_np F.S F.R F.z)
theorem wholeLawful : WholeLawful := fun F _ _ _ U =>
  F.small.lawful _ (fun σ π => (F.small.labels σ π).2) U _ _ _ _ (le_nv F.S F.R) (le_np F.S F.R F.z)
end Vrf.Vole
