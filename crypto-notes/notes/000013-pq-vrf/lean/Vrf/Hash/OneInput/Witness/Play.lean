import Vrf.Hash.OneInput.Witness.Claims
import Vrf.Hash.OneInput.Main
/-! # Honest runs and classical attackers -/
noncomputable section
namespace Vrf.Hash.OneInput.Witness
open Classical Common Common.Ahead Vrf.Core Vrf.View Function Matrix
open Quantum hiding mean mean_bind mean_map mean_mul mean_mono mean_const
open scoped ENNReal
variable {Msg X α β : Type} {s : Shape Msg} (e : s.Pt ↪ X) {n : ℕ} (χ : PMF (Fin n → Half)) (b : Bool)

theorem finite_point {v n : ℕ} [Finite Msg] : Finite (Point v n Msg) :=
  .of_injective (β := Fin 8 × Node × Node × Key × Half × Ix × Ix × Fin 65536 × Str n × (Fin v → Node) × Option Msg) (fun
    | .slot s c => (0, s, 0, 0, 0, c, 0, 0, 0, 0, none) | .rand k => (1, k, 0, 0, 0, 0, 0, 0, 0, 0, none)
    | .start k i => (2, k, 0, 0, 0, i, 0, 0, 0, 0, none) | .step t a j x => (3, x, 0, 0, t, a, 0, j, 0, 0, none)
    | .leaf t c r y => (4, 0, 0, 0, t, c, 0, 0, r, y, none) | .parent l r => (5, l, r, 0, 0, 0, 0, 0, 0, 0, none)
    | .digest pk c r m t => (6, 0, 0, pk, 0, c, t, 0, r, 0, some m) | .output pk c t r y m => (7, 0, 0, pk, 0, c, t, 0, r, y, some m))
    fun p p' h => by cases p <;> cases p' <;> simp_all
theorem strings : Strings := fun v n L hL => by
  have : Finite (Short L) := List.finite_length_lt (Fin 256) L
  have := finite_point (v := v) (n := n) (Msg := Short L)
  obtain ⟨B, hB⟩ := (Set.finite_range fun p : Point v n (Short L) => (plain p).bytes.length).bddAbove
  refine ⟨‹_›, B + 1, ⟨fun p => ⟨(plain p).bytes, Nat.lt_succ_of_le (hB ⟨p, rfl⟩)⟩, fun p p' h => ?_⟩, fun _ => rfl⟩
  have := encoded v n (plain p) (plain p')
      (by cases p <;> first | trivial | exact lt_of_lt_of_le (Subtype.prop (p := fun m : Bytes => m.length < L) _) hL)
    (by cases p' <;> first | trivial | exact lt_of_lt_of_le (Subtype.prop (p := fun m : Bytes => m.length < L) _) hL)
        (by rw [show (plain p).bytes = _ from Subtype.ext_iff.1 h])
  cases p <;> cases p' <;> simp_all [plain, Subtype.ext_iff]
theorem pins : Pins := fun _ _ _ _ _ _ _ _ m m' _ h h' => by
  simp only [Proved, Void, Corrupt]
  refine ⟨by simp, by simp [h.symm], by simp [h.symm],
      .inr (.inr ⟨m, m', h, by simp⟩), by simp [h'.symm], by simp, by simp, by simp, by simp,
    fun _ _ => ⟨by simp, by simp [h.symm]⟩⟩
theorem spelled : Spelled :=
  ⟨by decide, by decide, by decide, by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel,
      fun _ _ _ _ => ⟨rfl, rfl⟩⟩
/-- A program that calls the oracle alone has the value of the plain function. -/
def hosted (H : X → Node) (ans : (c : (system s e χ b).Ask) → (system s e χ b).Reply c) : Sim (Play s e χ b) Id where
  rel p a := ∀ (β : Type) k (y : β → _ → ℝ≥0∞) L, val (host e χ b (fun _ => H) ans) y (p.bind k) L =
      val (host e χ b (fun _ => H) ans) y (k a) L
  pure _ _ _ _ _ := rfl
  bind h k _ _ _ _ := by rw [bind_eq, Law.bind_assoc, h, k]; rfl
theorem hosted_hash (H : X → Node) (ans p) : (hosted e χ b H ans).rel (hash s e χ b p) ((H ∘ e) p) := fun _ _ _ _ => val_ask ..
theorem mean_lost [Fintype X] (ok : s.Ok) (salt) (a : Entry s n) :
    mean (unif (Real X n)) (fun ω => ind (Lost e salt ω a)) = .ofReal (miss s) :=
  (mean_rows e ok (Z := Fin n → Node) (· a.1) (fun _ => salt a.1) a.2.1 (fun t => (a.2.2, t)) (fun _ _ h => (Prod.ext_iff.1 h).2)
    fun r => ind (chooseI s r a.2.2 = none)).trans (mean_none ok _)
theorem honest : Honest := fun _ X _ _ s e ok n χ b a => by
  constructor
  · have this (salt : Fin n → Half) : realChance e χ b salt (checks s e χ b a) (fun a _ _ => a) = 1 - .ofReal (miss s) := by
      rw [← mean_lost e ok salt a, ← mean_ind_add_not (unif (Real X n)) fun ω => Lost e salt ω a,
        ENNReal.add_sub_cancel_left (mean_ind_ne_top _ _)]
      refine mean_congr _ fun ω _ => ?_
      rw [checks, val_ask, val_ask]
      show val _ _ (Option.elim (proveI s (ω.1 ∘ e) (ω.2 a.1) (realPub e salt ω a.1) a.2.1 a.2.2) _ _) _ = _
      cases h : proveI s (ω.1 ∘ e) (ω.2 a.1) (realPub e salt ω a.1) a.2.1 a.2.2 with
      | none => rw [prove_eq, Option.map_eq_none_iff] at h; exact ind_congr (iff_of_false id (not_not.2 h))
      | some p =>
        refine (sim_verify s (hosted e χ b ω.1 _) (hosted_hash e χ b ω.1 _) _ _ _ _ _ _ _ _).trans (ind_congr ?_)
        have := (verify_prove s _ _ _ _ _ p h).2
        refine (and_iff_left this).trans ?_
        refine (not_congr (this ▸ Iff.rfl : _ ↔ evalI s (ω.1 ∘ e) (ω.2 a.1) (realPub e salt ω a.1) a.2.1 a.2.2 = none)).trans ?_
        simp [eval_eq, Lost]
    have m1 : miss s ≤ 1 := ENNReal.ofReal_le_one.1 (mean_none ok a.2.2 ▸ mean_ind_le_one ..)
    rw [real_eq]; simp only [this, mean_const]
    rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 m1) ENNReal.one_ne_top, ENNReal.toReal_ofReal (miss_nonneg s), ENNReal.toReal_one]
  · rw [chance_eq e χ b _ _ (fun salt a _ ω => Lost e salt ω a) fun salt ω a l =>
      (fixed_map_pure _ (fixed_output ..)).trans (congrArg PMF.pure (propext (by simp [ansI, eval_eq, Lost])))]
    rw [mean_congr χ (g' := fun _ => .ofReal (miss s)) fun salt _ => by exact mean_lost e ok salt a,
        mean_const, ENNReal.toReal_ofReal (miss_nonneg s)]; simp [work]
theorem sure [Fintype X] (A : (system s e χ b).Player α) (out : (Fin n → Half) → α → (system s e χ b).Log → Real X n → Prop)
    (c : ℝ≥0∞) (h : ∀ salt (ω : Real X n),
    val (realHost e χ b salt ω) (fun a t => ind (out salt a t ω)) (A (realPub e salt ω)) [] = c) :
    (mean χ fun salt => realChance e χ b salt A (out salt)).toReal = c.toReal :=
  congrArg _ ((mean_congr _ fun salt _ => (mean_congr _ fun ω _ => h salt ω).trans (mean_const ..)).trans (mean_const ..))
theorem predicts_other [Fintype X] (O) (k : ℕ) (A) : let S : System X _ := { system s e χ b with opens := O }
    S.chance (rom X) (S.predicts k) A = (mean χ fun salt => realChance e χ b salt A fun a L ω =>
      ∃ g ∈ a.take k, @System.Fresh _ _ S L g.1 ∧ ansI e χ b salt (ω.1 ∘ e) ω.2 (.output g.1) = some g.2).toReal :=
  code_eq (System.game { system s e χ b with opens := O } _) A χ (realHost e χ b) (realPub e)
    (fun salt ω l => (realPub e salt ω, keys e χ b ω, l)) [] _ (fun H => fixed_start e χ b H _)
    (fun salt ω x l => by have := fixed_host e χ b salt ω x l; rcases x with x | a | a | p <;> exact this)
    fun salt ω _ _ => fixed_anyOf _ _ _ _ fun g => fixed_map_pure _ (fixed_output e χ b salt ω g.1)
theorem val_between {h} (e : (ten h).Pt ↪ X) (χ c) (m : Fin 1024) (salt) (ω : Real X 1) (y) :
    val (realHost e χ false salt ω) y (between e χ c m (realPub e salt ω)) [] = y
      [((0, c, m), (evalI _ (ω.1 ∘ e) (ω.2 0) (realPub e salt ω 0) c m).getD 0)]
      [⟨.act (.prove 0 (c, 1023) ()), ansI e χ false salt (ω.1 ∘ e) ω.2 _⟩,
          ⟨.act (.prove 0 (c, 0) ()), ansI e χ false salt (ω.1 ∘ e) ω.2 _⟩] := by
  have pick (pk r) (i : Fin 1024) : pickI (ten h) (ω.1 ∘ e) pk c r i = some (0, ![i, i.rev]) := rfl
  rw [between, val_ask, val_ask]
  simp only [realHost, host, ansI, prove_eq, eval_eq, pick, Option.map_some, Option.bind_some, Option.elim_some, Option.getD_some]
  refine (sim_run _ (hosted e χ false ω.1 _) (hosted_hash e χ false ω.1 _) _ _ _ _ _ _ _ _ _ _).trans
    ((sim_run _ (hosted e χ false ω.1 _) (hosted_hash e χ false ω.1 _) _ _ _ _ _ _ _ _ _ _).trans ((val_ask ..).trans ?_))
  refine congrArg (y · _)
      (congrArg (fun v => [((0, c, m), outI (ten h) (ω.1 ∘ e) (realPub e salt ω 0) c 0 (randI _ (ω.1 ∘ e) (ω.2 0) c) v m)])
    (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))) <;> exact run_run _ _ _ _ _ _ le_rfl (Nat.zero_le _)
theorem secondProof : SecondProof := fun X _ h e χ c m h₀ h₁ => by
  have ev (salt) (ω : Real X 1) : ansI e χ false salt (ω.1 ∘ e) ω.2 (.output (0, c, m)) =
      some ((evalI _ (ω.1 ∘ e) (ω.2 0) (realPub e salt ω 0) c m).getD 0) := by simp only [ansI, eval_eq]; rfl
  have pr (salt) (ω : Real X 1) (i) : (ansI e χ false salt (ω.1 ∘ e) ω.2 (.act (.prove 0 (c, i) ()))).1.isSome = true := by
    simp only [ansI, prove_eq]; rfl
  constructor
  · refine (predicts_other e χ false _ 1 _).trans ((sure e χ false _ _ 1 fun salt ω => ?_).trans ENNReal.toReal_one)
    rw [val_between]
    refine ind_pos ⟨_, List.mem_cons_self, ⟨fun ⟨l, u, v⟩ => ?_, by simp⟩, ev ..⟩
    simpa [System.acts, h₀, h₁] using u.subset v
  · refine (predicts_eq χ false 1 _).trans ((sure e χ false _ _ 0 fun salt ω => ?_).trans ENNReal.toReal_zero)
    rw [val_between]
    refine ind_neg ?_
    rintro ⟨g, u, v, -⟩
    cases List.mem_singleton.1 u
    exact v.1 (opened_iff.2 (.inr (.inr ⟨0, 1023, by decide, by simp [Proved, System.acts, pr], by simp [Proved, System.acts, pr]⟩)))
theorem noSimulator : NoSimulator := fun Msg X _ _ e χ c m₀ m₁ ne => by
  obtain ⟨a, b, -⟩ := (needsCounter Msg X χ).1 e c m₀ m₁ ne
  obtain ⟨u, v, -⟩ := Core.hiddenIsUnpredictable _ _ (system (page Msg 20 false) e χ false) 1
  have := u (fun _ => unif Node) (1 / 2 ^ 256) (rom X) (reuse _ e χ c m₀ m₁) (by positivity) fun _ y => by
    rw [PMF.uniformOfFintype_apply, inv_node, ENNReal.toReal_ofReal (by positivity)]
  have w : 747 / 2 ^ 128 < (system (page Msg 20 false) e χ false).pseudorandom (rom X) (fun _ => unif Node)
      (((system (page Msg 20 false) e χ false).checks 1).run (reuse _ e χ c m₀ m₁)) := by norm_num at *; linarith
  refine ⟨w, fun pk => ?_, fun M => w.trans_le ((le_abs_self _).trans ((Core.deltaHides _ _ _ _).1 M _ _))⟩
  exact v _ _ 1 (fun _ _ => rfl) (fun i => by convert b i using 1; funext x; cases x <;> rfl) pk

end Vrf.Hash.OneInput.Witness
