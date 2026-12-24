import Vrf.Vole.Quantum.Proof.EndWins
import Vrf.Vole.Quantum.Proof.Forms
/-! # The verifier's run, for each ending -/
noncomputable section
namespace Vrf.Vole.Ending
open Classical Common Qrom Select Vole.Count Function View
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} (μ : Ending X)

section Any
variable {Z : Type} {V : Z → Type} (O : Ops R Z V) (g : Table V) (x : R.St × Proof O)
theorem accepted (h : val g (μ.verify O x.1 x.2) = true) : let σ := O.saltOf g x; let y := O.firstOf g x
    val g (O.recover σ x.2) = some y ∧ μ.takes x.2.later.c ∧
    val g (O.C.last (O.C.h₃ g x.1 σ y.1 y.2 x.2.later) x.2.later.ctr) = some x.2.later.c ∧ ∀ u, Vole.Seen g u (μ.verify O x.1 x.2) →
      O.saltOf u x = σ ∧ Vole.Seen g u (O.recover σ x.2) ∧ O.firstOf u x = y ∧ Vole.Seen g u (O.C.replay x.1 σ y.1 y.2 x.2.later) ∧
      Vole.Seen g u (O.C.last (O.C.h₃ g x.1 σ y.1 y.2 x.2.later) x.2.later.ctr) := by
  simp only [verify_eq, val_bind, seen_bind] at h ⊢
  unfold Ops.firstOf Ops.saltOf
  cases e : val g (O.recover (val g (O.salt x.1 x.2.sent)) x.2) with
  | none => rw [e] at h; cases h
  | some y =>
    rw [e] at h
    simp only [val_bind, val_map, Chain.val_replay, decide_eq_true_eq] at h
    refine ⟨rfl, h.1, h.2, fun u ⟨a, b, c⟩ => ⟨a.val, b, by rw [a.val, b.val, e], ?_⟩⟩
    simpa only [seen_bind, seen_map, Chain.val_replay, Option.getD_some] using c
def coin [∀ z, Nonempty (V z)] {ε} (D : R.Doom ε) : PublicCoin V (R.St × Proof O) ((R.St × Proof O) × Table V) :=
  ⟨fun x => μ.verify O x.1 x.2, fun x => D.False x.1 x.2.later.m0 x.2.later.m1, fun g x => (x, cutTo g (μ.verify O x.1 x.2))⟩
theorem brief_verify {O : Ops R Z V} (H : O.Small) (s π) : Brief (μ.verify O s π) (nv S R) := by
  rw [μ.verify_eq]
  refine (H.salt ..).bind_le (b := 2 * S.width + Fintype.card S.E + (2 * R.more + 5 + 2))
    (fun σ => (H.recover σ π).bind fun y => ?_) (by have := le_nv S R; omega)
  rcases y with _ | ⟨F, q⟩
  exacts [.pure _ _, (H.replay ..).bind fun _ => (H.last ..).map _]
theorem coin_ok [∀ z, Nonempty (V z)] {ε} (D : R.Doom ε) (h : O.Small) (o) : (μ.coin O D).Ok o (nv S R) :=
  ⟨fun _ => (μ.brief_verify h ..).1, fun _ => lawCalls_of_all (μ.brief_verify h ..).2, fun _ _ _ _ s => congrArg _ s.cutTo⟩
end Any

/-- The challenges are those of the ending, at the names that d gives. -/
structure Named {C : X.Chain R} (d : C.D → X.D) : Prop extends Asked d where
  chi : ∀ h, C.chi h = (μ.chain R).chi (d h)
  third : μ.brief → ∀ h a b, C.third h a b = pure h
  last : ∀ h i, C.last h i = (μ.chain R).last (d h) (i.cast counters)
theorem named_chain : μ.Named (C := μ.chain R) id :=
  ⟨⟨fun _ => rfl, fun _ _ => rfl, rfl⟩, fun _ => rfl, fun b _ _ _ => by cases μ <;> first | rfl | exact b.elim, fun _ _ => rfl⟩
theorem named_running (e) : μ.Named (C := μ.running R e) e :=
  ⟨⟨fun _ => rfl, fun _ _ => rfl, rfl⟩, fun _ => rfl, fun b _ _ _ => by cases μ <;> first | rfl | exact b.elim, fun _ _ => rfl⟩
variable {μ} {C : X.Chain R} {d : C.D → X.D} (N : μ.Named d) {g : Tab R X} {s : R.St} (sent : X.Sent) {σ : X.Salt} {f : S.First}
  {q : S.Tags} {π : C.Later}
theorem Named.names_at {k} (h : k ∈ (N.view g s sent σ f q π).names) :
    (μ.proxy k).inp = (N.view g s sent σ f q π).nm (μ.proxy k).top := by
  have := View.names_at _ h
  cases k with
  | grind y i =>
    rw [proxy_inp, this, top_grind, lastAt]
    split_ifs with b
    · rw [Pt.top, N.nm_last, N.nm_le (h := le_rfl), Chain.h₃, N.third b]; rfl
    · rfl
  | _ => exact this
theorem Named.valid (acc : val g (C.last (C.h₃ g s σ f q π) π.ctr) = some π.c) : let v := N.view g s sent σ f q π
    (g (.grind (v.nm (R.more + 2)) v.ctr)).val < X.num ∧
      μ.chal (g (.grind (v.nm (R.more + 2)) v.ctr), g (.delta (v.nm (R.more + 2)) v.ctr)) = π.c := by
  rw [N.last] at acc
  replace acc := (μ.val_last ..).symm.trans acc
  rw [Option.ite_none_right_eq_some, Option.some.injEq] at acc
  intro v
  rw [N.nm_last]
  exact acc
/-- An accepted false statement has a lucky last call. -/
theorem Named.found {ε} {D : R.Doom ε} {P} (ok : μ.Ok R) (inj : Injective S.lift) (gr : R.Graded (S.dm + 1)) (hP : (π.c, q) ∈ P)
    (h0 : μ.takes π.c) (acc : val g (C.last (C.h₃ g s σ f q π) π.ctr) = some π.c) (no : D.False s π.m0 π.m1) :
    ∃ k ∈ (N.view g s sent σ f q π).names, μ.Wins g (N.view g s sent σ f q π) P D k := by
  have l : C.LuckyOn s μ.takes g σ f q π D P := by_contra fun n => (Chain.not_luckyOn inj gr (μ.wide ok inj) hP h0 n).2.2.2.2 (no ..)
  have e1 : g (.one ((N.view g s sent σ f q π).nm 0)) = C.c₁ g s σ f π := by rw [Chain.c₁, N.one]; rfl
  have eA : μ.passed g (N.view g s sent σ f q π) P = C.passedOn s μ.takes g σ f q π P := by rw [passed, e1]; rfl
  have eχ : μ.chiAt g ((N.view g s sent σ f q π).nm (R.more + 1)) = C.χ g s σ f q π := by
    rw [Chain.χ, N.chi, N.nm_le (h := le_rfl)]; rfl
  rcases l with l | ⟨r, hr, l⟩ | l | l
  · exact ⟨_, Finset.mem_insert_self .., by rw [Wins, e1]; exact l⟩
  · refine ⟨askAt r ((N.view g s sent σ f q π).nm (r + 1)), by
      simp only [View.names, Finset.mem_insert, Finset.mem_image, Finset.mem_range]; exact .inr (.inr (.inr ⟨r, hr, rfl⟩)), ?_⟩
    rw [askAt, Wins, View.ofNat_val, eA, N.list, show R.more - 1 - (R.more - 1 - r) = r by omega]
    dsimp only at l
    rw [N.ask] at l
    rw [N.nm_le (h := hr.le)]
    exact ⟨by omega, l⟩
  · have b : ¬ μ.brief := fun b => l.1.elim fun k _ => (μ.brief_ok ok b).1.false k
    exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), b, by rw [eA, ← μ.chiAt_eq g b, eχ, N.list]; exact l⟩
  · refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)), (N.valid sent acc).1, ?_⟩
    have e : μ.kept π.a = π.a ∧ μ.kept (C.a₀ g s σ f q π) = C.a₀ g s σ f q π := by
      unfold kept; split_ifs with b
      · have : IsEmpty (Fin S.dm) := by rw [(μ.brief_ok ok b).2]; infer_instance
        have := (μ.brief_ok ok b).1
        exact ⟨Subsingleton.elim .., by simp [Chain.a₀, Chain.φ, Rel.const, show R.batch s π.m0 _ _ = 0 from funext fun _ => Fintype.sum_empty _]⟩
      · exact ⟨rfl, rfl⟩
    rw [eA, eχ, N.list, (N.valid sent acc).2]
    exact e.1.symm ▸ e.2.symm ▸ l
theorem seen_chi {u : Tab R X} {h} (w : Seen g u ((μ.chain R).chi h)) (b : ¬ μ.brief) : u (.chi h) = g (.chi h) := by
  cases μ <;> first | exact (seen_at _).1 w | exact (b trivial).elim
theorem seen_last {u : Tab R X} {h i} (w : Seen g u ((μ.chain R).last h i)) (v : (g (.grind h i)).val < X.num) :
    u (.grind h i) = g (.grind h i) ∧ (¬ μ.single → u (.delta h i) = g (.delta h i)) := by
  cases μ
  iterate 2
    obtain ⟨a, b⟩ := seen_bind.1 w
    exact ⟨(seen_at _).1 a, fun _ => (seen_at _).1 (seen_map.1 ((if_pos v).subst (motive := Seen g u) b))⟩
  all_goals exact ⟨(seen_at _).1 (seen_map.1 w), fun b => (b trivial).elim⟩
/-- The run reads the cells of its last calls. -/
theorem Named.reads {u} (w : C.Saw g u s σ f q π) (acc : val g (C.last (C.h₃ g s σ f q π) π.ctr) = some π.c) (z : Pt R X)
    (hz : z.cell ∈ (N.view g s sent σ f q π).names) (rd : μ.reads z) : u z = g z := by
  have v := (N.valid sent acc).1
  rw [N.nm_last] at v
  have l := seen_last (N.last .. ▸ w.last) v
  simp only [View.names, Finset.mem_insert, Finset.mem_image, Finset.mem_range, N.nm_last, N.nm_le (h := le_rfl)] at hz
  rcases hz with e | e | e | ⟨r, hr, e⟩
  · obtain rfl : z = _ := by cases z <;> first | exact e | cases e
    exact (seen_at _).1 (N.one _ ▸ w.one)
  · obtain rfl : z = _ := by cases z <;> first | exact e | cases e
    exact seen_chi (N.chi _ ▸ w.chi) rd
  · cases z <;> cases e <;> [exact l.1; exact l.2 rd]
  · obtain rfl : _ = z := by cases z <;> first | exact e | cases e
    rw [N.nm_le (h := hr.le)]
    exact (seen_at _).1 (N.ask .. ▸ (w.round r hr).1)

variable (μ)
theorem third_eq (b : ¬ μ.brief) : (μ.chain R).third = (digests R X).third ∧ ∀ e, (μ.running R e).third = (Vole.running R X e).third := by
  cases μ <;> first | exact ⟨rfl, fun _ => rfl⟩ | exact (b trivial).elim
theorem running_script (e : Script R X.Salt ↪ X.D) (g s sent σ f q π) (i) (hi : i ≤ μ.lastAt R) :
    ((μ.named_running e).view g s sent σ f q π).nm i = e (((μ.named_running e).view g s sent σ f q π).script i) := by
  have st (r) : ((μ.running R e).stage g s σ f q π r).1 = ((s, σ, f, π.m0), some (π.α, (μ.running R e).β g s σ f q π, π.m1),
      ((μ.named_running e).view g s sent σ f q π).upTo r, none) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      by_cases h : r < R.more
      · rw [Chain.stage_succ (h := h), ih, View.upTo, dif_pos h]; rfl
      · rw [View.upTo, dif_neg h, ← ih]; simp only [Chain.stage, dif_neg h]
  cases i with
  | zero => rfl
  | succ i =>
    refine congrArg e ?_
    rw [state, View.script]
    split_ifs with h
    · exact st i
    · have b : ¬ μ.brief := fun b => by rw [lastAt, if_pos b] at hi; omega
      obtain rfl : i = R.more + 1 := by have := μ.lastAt_le (R := R); omega
      rw [Chain.h₃, st, (μ.third_eq b).2, View.upTo, dif_neg (lt_irrefl _)]; rfl
/-- In a run, the digests chain up. -/
theorem chain_out (g s sent σ f q π) {i} (h : i ≤ μ.lastAt R) : let v := (μ.named_chain (R := R)).view g s sent σ f q π
    (v.link (i + 1)).out (g (v.link (i + 1))) = v.nm i := by
  intro v
  match i with
  | 0 | 1 => rfl
  | i + 2 =>
    rw [View.link]
    by_cases l : i < R.more
    · rw [dif_pos l, μ.named_chain.nm_le (h := l.le), μ.named_chain.nm_le (h := l), Chain.stage_succ (h := l)]; rfl
    · have b : ¬ μ.brief := fun b => by rw [lastAt, if_pos b] at h; omega
      obtain rfl : i = R.more := by have := μ.lastAt_le (R := R); omega
      rw [dif_neg l, μ.named_chain.nm_le (h := le_rfl), μ.named_chain.nm_last, Chain.h₃, (μ.third_eq b).1]; rfl
end Vrf.Vole.Ending
