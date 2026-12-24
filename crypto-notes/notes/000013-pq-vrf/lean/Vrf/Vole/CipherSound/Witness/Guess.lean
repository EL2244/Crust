import Vrf.Vole.CipherSound.Main
/-! # With no proof of work, a guess at the last challenge wins

So the event of Theorem B occurs, and the share of the last round is needed up to the factor max 2 d. -/
noncomputable section
namespace Vrf.Vole.Cipher.Witness
open Classical Common Qrom Select Fintype
open scoped ENNReal
variable {Z' G X α : Type} {V' : Z' → Type} {RG : G → Type} {RX : X → Type} {P : Params}

theorem fresh (ν : (z : Z') → PMF (V' z)) (E : Env G RG) {o : Z' → Bool} {z : α → Z'} (hz : ∀ a, o (z a))
    (test : (a : α) → V' (z a) → Prop) {κ} (h : ∀ a, mean (ν (z a)) (fun v => ind (test a v)) = κ) {p : Prog Z' V' α}
    (c : Law.Calls o p 0) (T) (hT : ∀ x, o x → T x = none) (s) :
    runFrom ν E T s ind (Core.left (p >>= fun a => .ask (z a) fun v => .ret (test a v))) = κ := by
  induction p generalizing T with
  | ret a => exact (run_none ν E T s _ (hT _ (hz a)) _).trans ((congrArg _ (funext fun v => mean_pure ..)).trans (h a))
  | draw p k ih => exact (run_draw ..).trans ((mean_congr _ fun b hb => ih b (c b hb) T hT).trans (Common.mean_const ..))
  | ask x k ih =>
    cases e : T x with
    | some v => exact (run_some ν E T s _ e _).trans (ih v (Nat.zero_sub _ ▸ c.2 v) T hT)
    | none =>
      refine (run_none ν E T s _ e _).trans ((congrArg _ (funext fun v => ih v (Nat.zero_sub _ ▸ c.2 v) _ fun y hy => ?_)).trans (Common.mean_const ..))
      rw [Function.update_of_ne (by rintro rfl; simpa [hy] using c.1), hT y hy]
def isDelta : Z P → Bool | .inl (.delta ..) => true | _ => false
/-- The verifier's run up to the last digest. -/
def upTo (A : Names P RX) (y : P.St × Proof A.ops) : Prog (Z P) (V P) Dg := do
  let σ ← hash (.salt (A.name y.1))
  (← (ops P).recover σ (plainProof (b := false) A.split y.2)).elim (pure 0) fun r => A.ops.C.replay y.1 σ r.1 r.2 y.2.later
attribute [local irreducible] Vole.all num low in
theorem upTo_reads (A : Names P RX) (y) : Reads Qrom.all isDelta (upTo A y) 0 := by
  have a (k x) : Reads Qrom.all isDelta (aes256 (P := P) k x) 0 := ⟨rfl, le_rfl, fun _ => trivial⟩
  have r (σ) : Reads Qrom.all isDelta ((ops P).recover σ (plainProof (b := false) A.split y.2)) 0 :=
    recover_reads_of (o := isDelta) (k := 0) (fun _ _ _ => ⟨rfl, le_rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩) σ _
  unfold upTo
  refine Reads.bind (j := 0) (n := 0) ⟨rfl, le_rfl, fun _ => trivial⟩ fun σ => Reads.bind (j := 0) (n := 0) (r σ) fun o => ?_
  rcases o with _ | ⟨f, q⟩
  · trivial
  refine Reads.bind (j := 0) (n := 0) (Reads.bind (j := 0) (n := 0) ?_ fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩) fun h =>
    Reads.bind (j := 0) (n := 0) ?_ fun ⟨_, _⟩ => Reads.bind (j := 0) (n := 0) ⟨rfl, le_rfl, fun _ => trivial⟩ fun h =>
    Reads.bind (j := 0) (n := 0) (f := pure _) trivial fun ⟨_, _⟩ => Reads.bind (j := 0) (n := 0) ?_ fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩
  · exact reads_all' (a := 0) fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩
  · exact (reads_all' (a := 0) fun _ => a _ _).map _
  · exact reads_all' (ι := Fin P.nh) (a := 0) fun _ => (a _ _).map _
theorem low_lt (x : Blk) : low x < 2 ^ 64 :=
  (finFunctionFinEquiv_apply (m := 2) fun b : Fin 64 => x (b.castLE (by omega))).symm.trans_lt (Fin.is_lt _)
theorem unif_point {A : Type} {i j : Fintype A} [Nonempty A] (c : A) : mean (@unif A i _) (fun v => ind (v = c)) = (@card A j : ℝ≥0∞)⁻¹ := by
  obtain rfl := Subsingleton.elim i j; rw [mean_ind_eq]; exact PMF.uniformOfFintype_apply _
theorem last_some (thr : 2 ^ 64 ≤ P.thr) {t : Table (V P)} {h i c} (e : t (.inl (.delta h i)) = c) :
    val t ((chain P).last h i) = some c := by
  simp only [chain, val_bind, val_ite, val_map]
  rw [if_pos ((low_lt _).trans_le thr)]
  exact congrArg some e
/-- Each proof with a nonzero challenge passes for its false statement with chance 1/|challenges|, and no call is made. -/
theorem guess_wins (A : Names P RX) [∀ x, Fintype (RX x)] (ok : A.Ok) (ρ) (E : Env G RG) {ε : ℝ} (D : P.R.Doom ε) (thr : 2 ^ 64 ≤ P.thr)
    (y : P.St × Proof A.ops) (c : y.2.later.c ≠ 0) (u : D.False y.1 () ()) (s : ∀ t, val t (A.resolve (A.name y.1)) = y.1) :
    1 / card P.G.Chal ≤ A.cheats D ρ E (pure y) := by
  have e₀ : ((pure y : Prog _ (Two (V₀ RX P) RG) _) >>= fun y => Core.left (A.verify y) >>= fun ok => pure (ok = true ∧ D.False y.1 () ())) =
      pure y >>= fun y => Core.left (R' := RG) ((fun ok => ok = true ∧ D.False y.1 () ()) <$> A.verify y) := by
    simp only [left_map]; rfl
  rw [one_div, ← ENNReal.toReal_natCast, ← ENNReal.toReal_inv]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← mean_ind_true, e₀, world_mean]
  refine le_mean _ fun a _ => le_mean _ fun b _ => ?_
  let pre := (Core.left (upTo A y)).via (fix (RX := RX) (a, b))
  have none : Law.Calls (Sum.elim (fun z => isDelta (.inl z)) fun _ => false) pre 0 := calls_via (o := Sum.elim isDelta fun _ => false)
    (fun c => by
      rcases c with (z | z | z) | z
      exacts [⟨rfl, by cases z <;> exact le_rfl, fun _ => trivial⟩, trivial, trivial, ⟨rfl, le_rfl, fun _ => trivial⟩]) (calls_left (upTo_reads A y).calls)
  have := split_le (law₁ P ρ) E (pure ()) (f := fun _ => pre >>= fun h => .ask (.inl (.delta h y.2.later.ctr)) fun v => .ret (v = y.2.later.c))
    (f₁ := fun _ => ((fun ok => ok = true ∧ D.False y.1 () ()) <$> A.verify y).via (fix (a, b))) (f₂ := fun _ => pure False)
    (fun _ => noDraw_bind (noDraw_via (fix_plain _) (noDraw_via (fun _ _ => trivial) (upTo_reads A y).noDraw)) fun _ _ => trivial)
    (fun _ => noDraw_via (fix_plain _) (noDraw_map _ (verify_plain (b := false) (A := A.split) ⟨ok, fun _ => rfl⟩ y))) (fun _ => trivial) fun g _ h => .inl (by
      rw [val_bind, show val g pre = val (fun z => val g (fix (a, b) (.inl z))) (upTo A y) from (val_via ..).trans (val_left ..),
        upTo, val_bind, val_bind] at h
      simp only [val_bind, val_via, val_left, val_map, Names.verify, val_pure, Ops.verify, s]
      refine ⟨?_, u⟩
      rw [decide_true, Bool.and_true, show A.ops.recover (val _ ((ops P).salt (A.name y.1) y.2.sent)) y.2 =
        (ops P).recover (val _ (hash (.salt (A.name y.1)))) (plainProof (b := false) A.split y.2) from rfl]
      have : ∃ r, val (fun z => val g (fix (a, b) (.inl z))) ((ops P).recover (val (fun z => val g (fix (a, b) (.inl z)))
          (hash (.salt (A.name y.1)))) (plainProof (b := false) A.split y.2)) = some r := by
        simp only [Ops.recover, ops, leanTrees, val_bind, val_map, val_pure]; exact ⟨_, rfl⟩
      obtain ⟨⟨f, q⟩, e⟩ := this
      erw [e] at h
      rw [e]
      refine ((replays _ _ _ _ _ _ _ _ _ _ _ _ _).2).2 ⟨c, ?_⟩
      refine last_some thr ?_
      exact (congrArg (fun h => g (.inl (.delta h y.2.later.ctr))) (replays _ _ _ _ _ _ A.ops.C _ y.1 _ f q y.2.later).1).symm.trans h)
  rw [then_lift]
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · clear this
    clear_value pre
    have fr := fresh (law₁ P ρ) E (z := fun h : Dg => .inl (.delta h y.2.later.ctr)) (fun _ => rfl) (fun _ v => v = y.2.later.c)
      (fun _ => unif_point (A := P.G.Chal) (j := inferInstance) _) none (fun _ => Option.none) fun _ _ => rfl
    rw [LawfulMonad.pure_bind, run_law]
    exact ((congrArg _ (funext fr)).trans (Common.mean_const ..)).symm
  · refine (congrArg _ ((congrArg (mean · ind) (Env.law_pure _ False)).trans ((mean_pure ..).trans (ind_neg id)))).trans (add_zero _)
end Vrf.Vole.Cipher.Witness
