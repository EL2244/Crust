import Vrf.Symmetric.Statement.CrateQuantum
import Vrf.Vole.AesHide.Proof.Quantum.Unveil
/-! # The watched run finds what the punctured run finds, and its counts -/
noncomputable section
namespace Vrf.Symmetric
open Quantum hiding mean mean_bind
open Classical Common Vole Vole.Cipher Function Quantum.Puncture Quantum.Textbook Qrom
open scoped ENNReal
variable {Q G σ τ β α : Type} {R : Q → Type} {RG : G → Type} {S : Regs} {o : Q → Bool}
  {h : (x : Q) → σ → Prog G RG (R x × σ)} {guess : σ → Q → Option β} {check : β → Prog G RG Bool}

/-- A host that reads its state alone. -/
def pureHost (ans : σ → (x : Q) → R x) (next : σ → Q → σ) (x : Q) (s : σ) : Prog (Empty ⊕ Empty) Nil (R x × σ) := pure (ans s x, next s x)
def Right (guess : σ → Q → Option β) (ok : β → Prop) (s : σ) (x : Q) : Prop := ∃ g ∈ guess s x, ok g
/-- Under the host m below, h acts as a pure host, and checks tell the truth. -/
structure Acts (o : Q → Bool) (h : (x : Q) → σ → Prog G RG (R x × σ)) (check : β → Prog G RG Bool) (m : (y : G) → τ → PMF (RG y × τ))
    (f : σ → τ) (Inv : σ → Prop) (ans : σ → (x : Q) → R x) (next : σ → Q → σ) (ok : β → Prop) : Prop where
  host : ∀ x s, Inv s → lawWith m (h x s) (f s) = .pure ((ans s x, next s x), f (next s x))
  keeps : ∀ x s, Inv s → Inv (next s x)
  still : ∀ x s, o x → next s x = s
  check : ∀ g s, lawWith m (check g) (f s) = .pure (decide (ok g), f s)
variable {m : (y : G) → τ → PMF (RG y × τ)} {f : σ → τ} {Inv : σ → Prop} {ans : σ → (x : Q) → R x} {next : σ → Q → σ} {ok : β → Prop}
  (H : Acts o h check m f Inv ans next ok)
include H
theorem Acts.probe (g : Option β) (s) : lawWith m (g.elim (pure false) check) (f s) = .pure (decide (∃ y ∈ g, ok y), f s) := by
  cases g with
  | none => simp [lawWith]
  | some g => simpa using H.check g s
theorem Acts.routine {γ : Type} {p : Prog Q R γ} {j} (hp : Law.Plain o p j) {s} (i : Inv s) :
    lawWith m (p.serve h s) (f s) = .pure ((Vole.val (ans s) p, s), f s) ∧
      Prod.fst <$> p.serve (pureHost ans next) s = .ret (Vole.val (ans s) p) := by
  induction p generalizing j with
  | ret => exact ⟨rfl, rfl⟩
  | draw => exact hp.elim
  | ask c k ih =>
    refine ⟨?_, ?_⟩
    · rw [Prog.serve, lawWith_bind, H.host _ _ i, PMF.pure_bind, H.still _ _ hp.1]; exact (ih _ (hp.2.2 _)).1
    · show Prod.fst <$> (k (ans s c)).serve (pureHost ans next) (next s c) = _
      rw [H.still _ _ hp.1]; exact (ih (ans s c) (hp.2.2 _)).2
theorem Acts.finds {c : Q → Bool} {n : ℕ} {win : List β → τ → Prop} (hn : 0 < n)
    (hw : ∀ s x g l, Inv s → g ∈ guess s x → ok g → l.length ≤ n → g ∈ l → win l (f s))
    (t : Tree S Q R α) {q d k} (ht : t.Caps c (Law.Plain o · 1) q d k) (hq : q ≤ n) (s ψ) (i : Inv s) :
    mean (fixed nil ((Puncture.report (pureHost ans next) (Right guess ok) none' t s).shadow ψ))
        (fun r => ind (∃ y ∈ r, ∃ x ∈ y.1, Right guess ok y.2 x)) ≤
      mean (lawWith m ((watching h guess check t s).shadow (Unrolled.beside unflag 0 ψ)) (f s)) fun r => ind (win r.1 r.2) := by
  induction t generalizing q d k s ψ with
  | ret => exact (mean_pure ..).trans_le (by simp)
  | draw ω e ih => simp only [watching, Puncture.report, Tree.shadow, lawWith, fixed, mean_bind]; exact mean_mono _ fun b hb => ih b (ht b hb) hq _ _ i
  | ask x e ih =>
    rw [watching, Puncture.report, shadow_after, lawWith_bind, H.probe, PMF.pure_bind]
    by_cases a : Right guess ok s x
    · obtain ⟨g, hg, hk⟩ := id a
      simp only [a, show ∃ y ∈ guess s x, ok y from a, decide_true, if_true]
      refine (mean_le _ fun _ _ => ind_le_one _).trans (Eq.ge ((mean_pure (_, f s) fun r => ind (win r.1 r.2)).trans (ind_pos (hw s x g _ i hg hk ?_ ?_))))
      · rw [Option.mem_def.1 hg]; exact hn
      · rw [Option.mem_def.1 hg]; simp
    · simp only [a, show ¬ ∃ y ∈ guess s x, ok y from a, decide_false, Bool.false_eq_true, if_false, none', shadow_after, lawWith_bind,
        H.host _ _ i, PMF.pure_bind]
      exact ih _ (ht.2 _) hq _ _ (H.keeps _ _ i)
  | act j op e ih =>
    simp only [watching, Puncture.report, Tree.shadow, lawWith, fixed, mean_bind, Unrolled.born_widen, Unrolled.widen_mulVec]
    exact mean_mono _ fun y _ => ih y (ht.2 y) hq _ _ i
  | layer l r e ih =>
    let b (x : S.X) : ZMod 2 := if Asks (Right guess ok s) (r x) then 1 else 0
    have as (p : Prog Q R S.V) : Asks (Right guess ok s) p ↔ ∃ y ∈ guessed guess s p, ok y := by
      cases p with
      | ask x k => exact ⟨fun ⟨_, _, e, h⟩ => by cases e; exact h, fun h => ⟨_, _, rfl, h⟩⟩
      | _ => exact ⟨fun ⟨_, _, e, _⟩ => (nomatch e), by simp [guessed]⟩
    have fl (x) : lawWith m ((fun b : Bool => ((0, if b then 1 else 0) : (flagged S).V)) <$> (guessed guess s (r x)).elim (pure false) check) (f s) =
        .pure ((0, b x), f s) := by rw [lawWith_map, H.probe, PMF.pure_map]; simp [b, as]
    have M (y : S.Basis) : Puncture.Meets (Right guess ok s) l r y ↔ bits l b y ≠ 0 := by
      simp only [Puncture.Meets, Ne, funext_iff, bits, b, Pi.zero_apply, not_forall]
      exact exists_congr fun u => by by_cases a : u ∈ l <;> simp [a]
    have e₀ : Puncture.Meets (none' s) l r = fun _ => False := funext fun z => by simp [Puncture.Meets, Asks]
    rw [watching, Puncture.report, lawWith_layer (S := flagged S) (v := fun x => (0, b x)) fl, shift_mark, e₀]
    simp only [Tree.shadow.eq_4, lawWith, fixed, mean_bind]
    have born' : born (test (fun z => (unflag z).2 ≠ 0) fun _ => False) (marked l b ψ) =
        born (test (Puncture.Meets (Right guess ok s) l r) fun _ => False) ψ := by simp only [born, test_marked _ _ _ M, mass_marked]
    rw [born']
    refine mean_mono _ fun y _ => ?_
    rw [lawWith_layer (S := flagged S) (v := fun x => (0, b x)) fl, test_marked _ _ _ M, shift_clear]
    match y with
    | 0 =>
      dsimp only
      rw [lawWith_layer (S := flagged S) (v := fun x => (Vole.val (ans s) (r x), 0)) fun x => by
        rw [lawWith_map, (H.routine (ht.1 x) i).1, PMF.pure_map], shift_plain, funext fun x => (H.routine (ht.1 x) i).2, fixed_layer]
      exact ih ht.2.2.2 (by omega) _ _ i
    | 1 =>
      simp only [Tree.shadow, lawWith, fixed, mean_bind, Unrolled.born_widen, mean_pure]
      refine mean_mono _ fun j _ => ind_mono ?_
      rintro ⟨_, ⟨⟩, x, ⟨z, hz, u, hu, x', k', e, ex⟩, g, hg, hk⟩
      subst ex
      have : (Finset.univ.filter fun z => (Fintype.equivFin S.Basis z).castSucc = j) = {z} := Finset.ext fun z' => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ← hz, Fin.castSucc_inj, EmbeddingLike.apply_eq_iff_eq]
      rw [this, Finset.toList_singleton]
      refine hw s x' g _ i hg hk ((List.length_filterMap_le ..).trans (by rw [Finset.length_toList]; exact ht.2.1.trans hq)) ?_
      exact List.mem_filterMap.2 ⟨u, Finset.mem_toList.2 hu, by rw [e]; exact hg⟩
    | 2 => exact (mean_pure ..).trans_le (by simp)
omit H

/-- The counts, for a mark p that charges x for a check, y for the answer to an oracle call and z for the answer to a message. -/
theorem budget_watching {a p : G → Bool} {x y z : ℕ} (x1 : x ≤ 1) (y1 : y ≤ 1) (hc : ∀ g, Reads a p (check g) x)
    (ho : ∀ c s, o c → ∃ r, Reads a p r y ∧ h c s = (·, s) <$> r) (hm : ∀ c s, ¬ o c → Law.Calls p (h c s) z ∧ guess s c = none)
    {t : Tree S Q R α} {q d k n : ℕ} (ht : t.Caps o (Law.Plain o · 1) q d k) (hn : Law.Calls (!o ·) t.skel n) (s) :
    Budget a p 1 (watching h guess check t s) ((2 * x + y) * q) ((2 * x + y) * d) ((x + y) * k + z * n) := by
  have pr (g : Option β) : Reads a p (g.elim (pure false) check) x := by cases g; exacts [trivial, hc _]
  induction t generalizing q d k n s with
  | ret => trivial
  | draw ω e ih => exact fun b hb => ih b (ht b hb) (hn b hb) s
  | ask c e ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht.1; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn.1
    have p1 : Law.Calls p ((guess s c).elim (pure false) check) (x * (o c).toNat) := by
      cases e : o c
      · rw [(hm c s (by simp [e])).2]; trivial
      · simpa using reads_calls (pr _)
    have p2 : Law.Calls p (h c s) (y * (o c).toNat + z * (!o c).toNat) := by
      cases e : o c
      · simpa using (hm c s (by simp [e])).1
      · obtain ⟨r, hr, e'⟩ := ho c s e; rw [e']; simpa using lawCalls_map _ (reads_calls hr)
    refine budget_mono (budget_after p1 (h := y * (o c).toNat + z * (!o c).toNat + ((x + y) * k + z * n)) fun b => ?_)
      le_rfl le_rfl (le_of_eq (by ring))
    split
    · trivial
    · exact budget_after p2 fun r => ih r.1 (by simpa using ht.2 r.1) (by simpa using hn.2 r.1) _
  | act j op e ih => exact ⟨Unrolled.widen_keeps _ ht.1, fun i => ih i (ht.2 i) (hn i (PMF.mem_support_uniformOfFintype i)) s⟩
  | layer l r e ih =>
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le ht.2.1; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht.2.2.1
    have fl (v) : Reads a p ((fun b : Bool => ((0, if b then 1 else 0) : (flagged S).V)) <$> (guessed guess s (r v)).elim (pure false) check) x :=
      reads_bind (k := 0) (pr _) fun _ => trivial
    have ro (v) : Reads a p ((fun w => ((w.1, 0) : (flagged S).V)) <$> (r v).serve h s) y := by
      have := ht.1 v
      generalize r v = w at this
      cases w with
      | ret => trivial
      | draw => exact this.elim
      | ask c k =>
        obtain ⟨w, hw, e'⟩ := ho c s this.1
        rw [Prog.serve, e']
        refine reads_bind (k := 0) (reads_bind (k := 0) (reads_bind (k := 0) hw fun _ => trivial) fun b => ?_) fun _ => trivial
        have := this.2.2 b.1
        cases e : k b.1 with
        | ret => trivial
        | draw => rw [e] at this; exact this.elim
        | ask => rw [e] at this; exact absurd this.2.1 (by simp)
    refine budget_mono (budget_layer x1 fl (q := x * l.card + (y * l.card + (2 * x + y) * q))
      (d := x + (y + (2 * x + y) * d)) ⟨test_keeps .., fun i => budget_layer x1 fl ?_⟩)
      (le_of_eq (by ring)) (le_of_eq (by ring)) le_rfl
    match i with
    | 0 => exact budget_layer y1 ro (ih (by simpa using ht.2.2.2) hn s)
    | 1 => exact ⟨Unrolled.widen_keeps _ measure_keeps, fun _ => trivial⟩
    | 2 => trivial

/-- Three pure hosts that agree off the right guesses. -/
theorem three_hosts {I : Type} (A : Attacker I Q R Prop) (i : I) {c q d k} (hA : A.Meets c (Law.Plain o · 1) q d k) (s₀ : σ)
    (a₀ a₁ a₂ : σ → (x : Q) → R x) (still : ∀ x s, o x → next s x = s) (hit : σ → Q → Prop)
    (e₁ : ∀ s x, ¬ hit s x → a₁ s x = a₀ s x) (e₂ : ∀ s x, ¬ hit s x → a₂ s x = a₀ s x) :
    let p (a : σ → (x : Q) → R x) := (mean (lawWith (fun x s => PMF.pure (a s x, next s x)) (A.shadow i) s₀) fun r => ind r.1).toReal
    |p a₁ - p a₂| ≤ √((4 * d + 1) * (mean (fixed nil ((Puncture.report (pureHost a₀ next) hit none' (A.tree i) s₀).shadow A.start))
      fun r => ind (∃ y ∈ r, ∃ x ∈ y.1, hit y.2 x)).toReal) := by
  intro p
  let L (a : σ → (x : Q) → R x) : Layer I R Prop Unit (fun _ : Empty => Unit) Prop :=
    ⟨σ, Empty, fun _ => Unit, fun _ => .pure (), fun _ => pure (i, s₀), pureHost a next, fun a _ => pure a⟩
  have pw (a : σ → (x : Q) → R x) : Law.Pointwise o (Sum.elim (fun _ : Empty => true) fun _ : Empty => true) 0 (pureHost a next) :=
    fun x s hx => ⟨pure (a s x), trivial, by simp only [pureHost, still x s hx]; rfl⟩
  have fits (a) : Puncture.Fits (L a) (.fixed fun _ => ()) A o c (fun _ => true) 0 q d k := ⟨hA, pw a, Lifting.tabled_fixed _ _⟩
  have run (a) : pr ((Env.fixed fun _ => ()).law ((L a).run A.shadow ())) id = p a := by
    rw [Lifting.law_fixed, pr_eq, Layer.run]
    refine congrArg _ ((congrArg (mean · _) (law_aside ..)).trans ?_)
    show mean (fixed _ ((A.shadow i).serve (pureHost a next) s₀ >>= fun r => pure r.1)) _ = _
    rw [fixed_bind, Late.fixed_serve, mean_bind]; simp only [Math.fixed_pure, mean_pure]; rfl
  have s := (Puncture.main.2.2.1 _ _ _ _ _ _ _ _ _ _ () A _ _ _ _ _ _ _ (fits a₁) (pureHost a₂ next) hit id (pw a₂)
    fun s x e => by simp only [pureHost, L, e₁ s x e, e₂ s x e]).2.2.1
  have b := (Puncture.main.2.2.1 _ _ _ _ _ _ _ _ _ _ () A _ _ _ _ _ _ _ (fits a₀) (pureHost a₁ next) hit id (pw a₁)
    fun s x e => by simp only [pureHost, L, e₁ s x e]).1
  rw [show finds (L a₁) _ () A hit none' true = _ from b true, show finds (L a₁) _ () A hit none' false = _ from b false,
    ← Puncture.main.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ () A _ _ _ _ _ _ _ (fits a₀) hit none', chance, pr_eq] at s
  rw [← run, ← run]
  exact s.trans_eq (congrArg (fun μ : PMF (Option (Set Q × σ)) => √((4 * d + 1) * (mean μ fun r => ind (∃ y ∈ r, ∃ x ∈ y.1, hit y.2 x)).toReal)) ((Lifting.law_fixed ..).trans (law_aside ..)))
end Vrf.Symmetric
