import Vrf.Vole.CipherSound.Main
import Vrf.Vole.AesHide.Proof.Lawful
import Vrf.Vole.AesHide.Witness.Premises
import Vrf.Vole.Aes.Main
import Vrf.Vole.Complete.Main
import Vrf.Symmetric.Statement.AsconClaims
/-! # With hashes that do not cover the statement, Theorem B fails

The attacker proves a true statement, reads the weights χ of the degree check, and then picks a false statement that χ does not see. -/
noncomputable section
namespace Vrf.Vole.Cipher.Witness
open Classical Common Fintype Polynomial
attribute [local irreducible] List.finRange
variable {P : Params}

/-- The salt and the first digest read s₀ in place of the statement. -/
abbrev unnamed (s₀ : P.St) := Symmetric.naming (R := P.R) (ops P) fun _ => s₀
def recast (s₀ : P.St) (π : Proof (ops P)) : Proof (unnamed s₀) := ⟨π.1, π.2, π.3, π.4, π.5, π.6.1, π.6.2, π.6.3, π.6.4, π.6.5, π.6.6, π.6.7⟩
/-- The weights that the verifier finds for s₀. -/
def weights (s₀ : P.St) (π : Proof (ops P)) : Prog (Z P) (V P) (Fin P.nh → P.G.K) := do
  let σ ← hash (.salt s₀)
  (← (ops P).recover σ π).elim (pure 0) fun r => do
    let h ← (chain P).first s₀ σ r.1 (); let M ← (chain P).one h
    (chain P).chi (← (chain P).second h π.later.α (P.R.beta s₀ () M.1 π.later.α r.2 (P.S.lift π.later.c)) ())
def forge (s₀ : P.St) (w : Bits P.S.Wit) (pick : (Fin P.nh → P.G.K) → P.St) (π₀ : Proof (ops P)) :
    Prog (Z P) (V P) (P.St × Proof (unnamed s₀)) := do
  let π := (← (ops P).prove (say s₀) w).getD π₀
  pure (pick (← weights s₀ π), recast s₀ π)
theorem cost_forge (ok : P.Ok) (s₀ : P.St) (w pick π₀) : Cost Qrom.all (forge s₀ w pick π₀) (2 ^ 33 + 148 + 3 * nvHide P) := by
  refine .mono (.bind (cost_prove ok s₀ w) fun _ => .last (.bind (cost_hash _) fun σ => .bind (cost_recover each_one σ _)
    (b := 8 * 1 + 1 + (4 * (128 + P.tl + P.dm + P.nq) * 1 + (1 + P.nh * 1))) fun r => ?_)) (by rw [nvHide, ← tree_calls]; omega)
  cases r with
  | none => exact .pure _ _
  | some r => exact .bind (cost_first each_one ..) fun _ => .bind (cost_one each_one _) fun _ => .bind (cost_hash _) fun _ => cost_chi each_one _
theorem last_same {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z Salt F : Type} {V : Z → Type} (C : Chain R V Salt F) {g s s₀ σ f q π}
    (first : C.first s = C.first s₀) (quad : R.quad s = R.quad s₀)
    (high : ∀ l, R.batch s π.m0 l (C.χ g s₀ σ f q π) = R.batch s₀ π.m0 l (C.χ g s₀ σ f q π)) : C.h₃ g s σ f q π = C.h₃ g s₀ σ f q π := by
  have β : C.β g s σ f q π = C.β g s₀ σ f q π := by
    simp only [Chain.β, Chain.c₁, Chain.h₁, first]; unfold Rel.beta; rw [quad]
  have st (r) : C.stage g s σ f q π r = C.stage g s₀ σ f q π r := by
    induction r with
    | zero => simp only [Chain.stage, β, Chain.c₁, Chain.h₁, first]
    | succ r ih => simp only [Chain.stage, ih]
  have χ : C.χ g s σ f q π = C.χ g s₀ σ f q π := by simp only [Chain.χ, st]
  simp only [Chain.h₃, Chain.a₀, Chain.φ, st, χ, high]
theorem verify_same {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) {g s s₀ π} (salt : O.salt s = O.salt s₀)
    (first : O.C.first s = O.C.first s₀) (quad : R.quad s = R.quad s₀) (high : ∀ f q, let σ := val g (O.salt s₀ π.sent)
      val g (O.recover σ π) = some (f, q) → ∀ l, let χ := O.C.χ g s₀ σ f q π.later; R.batch s π.later.m0 l χ = R.batch s₀ π.later.m0 l χ) :
    val g (O.verify s π) = val g (O.verify s₀ π) := by
  simp only [Ops.verify, val_bind, salt]
  rcases e : val g (O.recover (val g (O.salt s₀ π.sent)) π) with _ | ⟨f, q⟩
  · rfl
  refine Bool.eq_iff_iff.2 ((replays _ _ _ _ _ _ _ g s _ f q _).2.trans (.trans ?_ (replays _ _ _ _ _ _ _ g s₀ _ f q _).2.symm))
  rw [last_same O.C first quad (high f q e)]
theorem val_weights {s₀ : P.St} {g π f q} (e : val g ((ops P).recover (val g (hash (.salt s₀))) π) = some (f, q)) :
    val g (weights s₀ π) = (chain P).χ g s₀ (val g (hash (.salt s₀))) f q π.later := by
  rw [weights, val_bind, val_bind]; erw [e]
  exact (val_bind ..).trans ((val_bind ..).trans (val_bind ..))
theorem passes {s₀ s : P.St} (g π) (quad : P.quad s = P.quad s₀)
    (high : ∀ x, ∑ k, val g (weights s₀ π) k * P.high s k x = ∑ k, val g (weights s₀ π) k * P.high s₀ k x) :
    val g ((unnamed s₀).verify s (recast s₀ π)) = val g ((ops P).verify s₀ π) := by
  refine .trans ?_ (show val g ((unnamed s₀).verify s₀ (recast s₀ π)) = _ from rfl)
  refine verify_same (unnamed s₀) rfl rfl (funext₃ fun _ k x => congrFun₂ quad k _) fun f q e l => funext fun x => ?_
  erw [← val_weights (π := π) e]
  exact high _
theorem pr_le {p p' : Prog (Z P) (V P) Prop} (h : NoDraw p) (h' : NoDraw p') (e : ∀ g, val g p → val g p') : (ideal P).Pr p ≤ (ideal P).Pr p' := by
  have := (Core.means _ _).1 Bool Finset.univ (fun b => if b then 1 else -1) (fun b => if b then p else p') 0 _
    (((Core.tables.1 _ _).2.2.2.1 _ (whole_ideal (P := P))) _) fun g => by
      have : (Env.fixed g).Pr p ≤ (Env.fixed g).Pr p' := by
        simp only [Env.Pr, Env.law_fixed, fixed_eq_val g h, fixed_eq_val g h', PMF.pure_apply]
        split_ifs with a b
        exacts [le_rfl, (b (eq_true (e g (a ▸ trivial))).symm).elim, by simp, le_rfl]
      simpa using this
  simpa using this
theorem plain_unnamed (s₀ s : P.St) (π) : NoDraw ((unnamed s₀).verify s π) :=
  noDraw_bind (noDraw_call _) fun σ => noDraw_bind (cost_recover each_one σ
    ⟨π.1, π.2, π.3, π.4, π.5, π.6.1, π.6.2, π.6.3, π.6.4, π.6.5, π.6.6, π.6.7⟩).1 fun y => by
    rcases y with _ | ⟨f, q⟩
    · trivial
    exact noDraw_bind (noDraw_bind (cost_first each_one _ _ _ ()).1 fun _ => noDraw_bind (cost_one each_one _).1 fun _ =>
      noDraw_bind (noDraw_call _) fun _ => noDraw_bind trivial fun _ => noDraw_bind (cost_chi each_one _).1 fun _ => noDraw_call _)
      fun _ => noDraw_bind (cost_last each_one ..).1 fun _ => trivial
theorem honest_eq {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) (F) (E : Env Z V) {s a w} (tr : R.Holds (s, a) w) :
    E.Pr ((· = false) <$> (O.prove (s, a) w >>= fun π => π.elim (pure false) (O.verify s))) =
      (O.system F (Outer.fixed R a) True 0).incomplete (Core.beside .closed E) (pure (s, w)) := by
  simp only [Nizk.System.incomplete, Env.Pr, pure_bind, bind_pure_comp, Env.law_map]
  rw [show Nizk.own _ = Core.right _ from rfl, Core.Proof.law_right, ← Env.law_map]
  simp only [Ops.system, Outer.fixed, _root_.map_bind, eq_true tr, true_and, LawfulMonad.bind_assoc, Env.law_sample_seq, id]
  erw [PMF.pure_bind, ← Env.law_map, _root_.map_bind]
  simp only [↓reduceIte]
/-- The attack wins unless the honest prover fails. -/
theorem unnamed_loses {ε : ℝ} (D : P.R.Doom ε) (ex : P.G.Exact) (gr : P.R.Graded (P.dm + 1)) (ok : P.Ok) (thr : P.thr ≤ 2 ^ 64) {s₀ : P.St} {w pick}
    (π₀) (tr : True' s₀ w) (quad : ∀ χ, P.quad (pick χ) = P.quad s₀) (high : ∀ χ x, ∑ k, χ k * P.high (pick χ) k x = ∑ k, χ k * P.high s₀ k x)
    (untrue : ∀ χ, D.False (pick χ) () ()) : 1 - 2 ^ 256 * (1 - (P.thr * 2 ^ 64 - 2 ^ 32 : ℕ) / 2 ^ 128 * (1 - 1 / Nat.card P.G.Chal)) ^ 2 ^ 32 ≤
      (unnamed s₀).cheats (ideal P) D .closed (Core.left (forge s₀ w pick π₀)) := by
  let honest : Prog (Z P) (V P) Prop := (· = false) <$> ((ops P).prove (say s₀) w >>= fun π => π.elim (pure false) ((ops P).verify s₀))
  let win : Prog (Z P) (V P) Prop := do let x ← forge s₀ w pick π₀; let a ← (unnamed s₀).verify x.1 x.2; pure (a = true ∧ D.False x.1 () ())
  have a : (ideal P).Pr honest ≤ _ := le_trans (le_of_eq ?_) (cipherComplete P _ _ _ (Outer.fixed P.R ((), fun _ _ => ())) (faker P) True 0 ex gr
    (fun _ _ h y hy => by cases (PMF.mem_support_pure_iff _ _).1 hy; exact h) ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩ thr
    _ _ .closed (pure (s₀, w)))
  · have nh : NoDraw honest := noDraw_map _ (noDraw_bind (noDraw_prove (say s₀) w) fun π => by cases π; exacts [trivial, noDraw_verify s₀ _])
    have b := pr_le (p' := win) (noDraw_map Not nh) (noDraw_bind (cost_forge ok ..).1 fun x => noDraw_bind
      (plain_unnamed s₀ x.1 x.2) fun _ => trivial) fun g h => by
      simp only [honest, win, forge, val_bind, val_map, val_pure] at h ⊢
      rw [passes g _ (quad _) (high _)]
      generalize val g ((ops P).prove (say s₀) w) = π at h ⊢
      cases π with
      | none => exact (h rfl).elim
      | some π => exact ⟨by simpa using h, untrue _⟩
    rw [Env.pr_not] at b
    refine (sub_le_sub_left a 1).trans (b.trans_eq ?_)
    simp only [Ops.cheats, cheats, Env.Pr, win]
    rw [← Core.Proof.law_left (ideal P) .closed]
    simp only [Core.left, via_bind, via_pure]; rfl
  · exact honest_eq (ops P) (faker P) _ tr

/-- The crate's recommended set. The statement s asks for a product of two bits and for s = 0. -/
@[reducible] def pair : Params := { sample' 9 112 136 with
  nh := 2, St := Fin 2 → Math.Gf 128, quad := fun _ => (sample' 9 112 136).quad (), high := fun s k _ => s k, shown := fun _ => () }
/-- A false statement that χ does not see. -/
def unseen (χ : Fin 2 → Math.Gf 128) : Fin 2 → Math.Gf 128 := if χ = 0 then 1 else ![χ 1, -χ 0]
/-- The set is sound. If the hashes do not cover the statement, fewer than 2^34 calls win but for a chance of 2^-1044. -/
theorem no_salt (π₀) : let D := Symmetric.failing pair.R rfl; let p := Core.left (R' := fun _ : Empty => Unit) (forge (P := pair) 0 0 unseen π₀)
    (∀ p (h : ℕ), Law.Calls Sum.isLeft p h → let N : ℝ := h + nv pair + 13
      (ops pair).cheats (ideal pair) D .closed p ≤ 1.03 * N / 2 ^ 128 + 19 * N ^ 2 / 2 ^ 256) ∧ nv pair ≤ 2 ^ 24 ∧
    Law.Calls Sum.isLeft p (2 ^ 34) ∧ 1 - 1 / 2 ^ 1044 ≤ (unnamed (P := pair) 0).cheats (ideal pair) D .closed p := by
  intro D p
  obtain ⟨-, -, -, k, ex, gr, -⟩ := premises_at 9 112 136 (by decide) (by decide) (by decide) (by decide) (by decide)
  have ch := (Crt.exact_sets (9, 112) (by decide)).2.2.1
  have ok : pair.Ok := ⟨k.trees, k.depth, k.lead, k.masks, k.short, k.eno, k.few, k.sno, k.lane, by decide⟩
  have gr : pair.R.Graded (pair.dm + 1) := ⟨fun _ => gr.quad (), fun s _ _ k _ _ => ⟨C (s k), by simp, fun _ => eval_C.symm⟩⟩
  have one : Set.range pair.quad = {(sample' 9 112 136).quad ()} := Set.range_const
  have blocks (i) : blocks pair i = (136 + 712 + 12 * (Crt.depth 9 112 i - 1 + 1) + 127) / 128 := rfl
  have E : card pair.G.E = 312 := card_E ..
  refine ⟨(soundAt pair 0 122.5 D ⟨ok, ex.inj, gr, by decide, one ▸ Set.finite_singleton _, by simp [one]⟩ (by norm_num)
    (Aes.crate.1 _ ⟨rfl, by decide⟩ _ le_rfl) (le_of_le_of_eq (by decide) (ch.symm.trans (@Nat.card_eq_fintype_card _ (_))))).1 _ _ _, ?_, ?_, ?_⟩
  · simp only [nv, blocks, E]; decide +kernel
  · refine Core.Proof.calls_left.2 (lawCalls_mono (cost_forge ok ..).2.law ?_)
    simp only [nvHide, keys, blocks, E]; decide +kernel
  refine le_trans (sub_le_sub_left (cipherFigure pair 112 9 (by omega) (by omega) (by omega) le_rfl ch rfl) 1)
    (unnamed_loses D ex gr ok (by decide) π₀ (fun _ => ⟨fun _ => ?_, fun _ _ _ => rfl⟩) (fun _ => rfl) (fun χ _ => ?_) fun χ _ _ => .inr ?_)
  · show algebraMap F2 (Math.Gf 128) 0 + algebraMap F2 _ 0 * algebraMap F2 _ 0 = 0
    simp
  · show ∑ k : Fin 2, χ k * unseen χ k = ∑ k : Fin 2, χ k * 0
    unfold unseen; split <;> simp [*, mul_comm]
  · refine Function.ne_iff.1 (show unseen χ ≠ 0 from fun e => ?_)
    unfold unseen at e; split at e
    · exact one_ne_zero e
    · next h => exact h (funext (Fin.forall_fin_two.2 ⟨neg_eq_zero.1 (congrFun e 1), congrFun e 0⟩))
end Vrf.Vole.Cipher.Witness
