import Vrf.Vole.Proof.CompleteCipher
import Vrf.Vole.Proof.CompleteFigures
import Vrf.Vole.Gadget.Main
/-! # Completeness: an instance, and what breaks it -/
noncomputable section
namespace Vrf.Vole.Witness
open Classical Common Gadget Shape

/-! ## The premises hold together at nine trees and 112 bits -/
abbrev G := Crt.even 9 112
/-- All bits are bits, and the first is 1. -/
abbrev rel : Rel G.K (Fin 128 ⊕ Fin 8) Empty :=
  plain (St := Unit) (fun _ (k : Fin 128 ⊕ Fin 8) x => x k * x k + x k) fun _ (_ : Unit) x => x (.inl 0) + 1
theorem graded : rel.Graded (8 + 1) where
  quad _ _ k w v := ⟨(.C (w (.inl k)) + .X * .C (v (.inl k))) ^ 2 + (.C (w (.inl k)) + .X * .C (v (.inl k))),
    by compute_degree, fun t => by simp [rel, plain]; ring⟩
  high _ _ _ _ w v := ⟨.C (w (.inl (.inl 0))) + .X * .C (v (.inl (.inl 0))) + 1, by compute_degree!, fun t => by simp [rel, plain]; ring⟩
theorem holds : rel.Holds ((), (), fun _ _ => ()) 1 := fun _ =>
  ⟨fun k => show algebraMap F2 G.K 1 * algebraMap F2 G.K 1 + algebraMap F2 G.K 1 = 0 by simp [add_self2],
    fun _ _ _ => by simp [rel, plain, up, add_self2]⟩
abbrev sizes (num : ℕ) : Sizes :=
  { Salt := Bits (Fin 256), Sent := Unit, D := Bits (Fin 256), Key := Unit, counters := 2 ^ 32, num, den := 2 ^ 64,
    covers := false, binds := false }
abbrev ops (num : ℕ) := leanOps (Com := Bits (Fin 136)) (dm := 8) (ln := 4) G (sizes num)
  (digests (S := G.lean _ _ _ _ _ _) rel _) .hashed (.derived ())
theorem honest {S : Shape} (R : Rel S.K S.Wit S.Pad) : (Outer.leak R).Honest ∧ (Outer.leak R).Carries :=
  ⟨fun _ _ h y hy => by cases (PMF.mem_support_pure_iff _ _).1 hy; exact h, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
theorem complete_9_112 (F once t) : ((ops (2 ^ 48 / 9)).system F (Outer.leak _) once t).Complete Pt.law fun _ => 1 / 2 ^ 1044 :=
  fun Q RQ E B q hB => (leanComplete _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F once t Crt.exact_9_112 graded (.inl rfl) (honest _).1 (honest _).2
    Q RQ E B q hB).trans (leanFigure G _ 112 9 q (by omega) (by omega) (by omega) le_rfl (Crt.exact_sets (9, 112) (by decide)).2.2.1
      rfl rfl rfl (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]))
/-- The same with AES trees. -/
def params : Cipher.Params where
  G := G
  tl := 8
  c := 136
  dm := 8
  nq := 136
  nh := 1
  thr := 2 ^ 48 / 9
  St := Unit
  Y := Unit
  Lane := G.Leaves (Bits (Fin 136))
  quad _ k x := x (finSumFinEquiv.symm k) * x (finSumFinEquiv.symm k) + x (finSumFinEquiv.symm k)
  high _ _ x := x (.inl 0) + 1
  shown := id
  toK := .ofFinrankEq _ _ (Nat.pow_right_injective (le_refl 2) (by
    have := Module.card_eq_pow_finrank (K := F2) (V := Math.Gf 128)
    simp only [ZMod.card, Math.Gf.card] at this
    simp [← this]))
  eno _ := 0
  sno _ := 0
  lane c _ := c
theorem cipher_9_112 (F once t) (Q RQ E B) : ((Cipher.ops params).system F (Outer.leak _) once t).incomplete
    (Core.beside (Q := Q) (R := RQ) E (Cipher.ideal params)) B ≤ 1 / 2 ^ 1044 := by
  refine (cipherComplete params _ _ _ _ F once t Crt.exact_9_112 ⟨fun s m k => graded.quad s m (finSumFinEquiv.symm k),
    fun s m l _ => graded.high s m l ()⟩ (honest _).1 (honest _).2 (by decide) Q RQ E B).trans ?_
  have := (stallFigures 112 9 (by omega) (by omega) (by omega) le_rfl).2
  rw [show Nat.card params.G.Chal = 2 ^ 112 from (Crt.exact_sets (9, 112) (by decide)).2.2.1, Nat.cast_pow, Nat.cast_ofNat]
  calc _ ≤ (2 ^ 256 : ℝ) * (1 / 2 ^ 1300) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by rw [show 1300 = 256 + 1044 from rfl, pow_add]; field_simp

variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e sa co}
/-- On some tables the prover returns a proof. -/
theorem returns (hT : T.Correct fun _ => True) (i : Fin X.counters) (hn : 0 < X.num) {c : S.Chal} (hc : c ≠ 0) (x w) :
    ∃ g π, some π ∈ (fixed g ((hashed T e (digests R X) sa co).prove x w)).support := by
  let g : (z : Pt R X) → z.Ans := fun | .grind .. => 0 | .delta .. => c | _ => Classical.arbitrary _
  have := val_mem_fixed g ((hashed T e (digests R X) sa co).prove x w)
  cases h : val g ((hashed T e (digests R X) sa co).prove x w) with
  | some π => exact ⟨g, π, h ▸ this⟩
  | none =>
    simp only [Ops.prove_eq, val_bind, val_map, Option.map_eq_none_iff] at h
    have := Ops.stuck_of_none (O := hashed T e (digests R X) sa co) hT h i (List.mem_finRange _) c
      (by simp [hashed, digests, lastCall, at', g, hn])
    simp [hc] at this

/-! ## A proof of work that no counter passes -/
section
variable {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} {P : α → Prop} {Q : β → Prop}
theorem leaves_bind {p : Prog Z V α} {f : α → Prog Z V β} (hp : Leaves P p) (h : ∀ a, P a → Leaves Q (f a)) : Leaves Q (p >>= f) := by
  induction p with
  | ret a => exact h a hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask _ _ ih => exact fun b => ih b (hp b)
theorem leaves_true (p : Prog Z V α) : Leaves (fun _ => True) p := by induction p <;> trivial
theorem leaves_via (h : (z : Z) → Prog Z' V' (V z)) {p : Prog Z V α} (hp : Leaves P p) : Leaves P (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask _ _ ih => exact leaves_bind (leaves_true _) fun b _ => ih b (hp b)
end
/-- The bound is then 1, and is met. -/
theorem gives_up (hn : X.num = 0) {St W K : Type} (U : Outer R St W K) (F once t) {s w} (hw : U.rel s w) :
    ((hashed T e (digests R X) sa co).system F U once t).incomplete (Nizk.rom .closed Pt.law) (pure (s, w)) = 1 := by
  have search : ∀ h r l, Leaves (· = .none) ((hashed T e (digests R X) sa co).search h r l) := fun h r l => by
    induction l with
    | nil => rfl
    | cons i l ih =>
      refine leaves_bind (P := (· = .none)) (fun a => ?_) fun a ha => by subst ha; exact ih
      show Leaves _ (if a.val < X.num then _ else _)
      rw [if_neg (by omega)]; rfl
  have none : Leaves (· = .none) (((hashed T e (digests R X) sa co).system F U once t).prove s w) := by
    rw [Ops.system_prove]
    exact leaves_bind (leaves_true _) fun y _ => leaves_bind (search _ _ _) fun a ha => by subst ha; rfl
  refine le_antisymm (Env.pr_le_one _ _) ?_
  rw [Nizk.System.incomplete, Env.pr_eq_mean, ← ENNReal.toReal_one]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (le_mean _ fun u _ => le_mean _ fun r hr => (ind_pos ?_).ge)
  refine lawWith_leaves (P := id) ?_ u r hr
  rw [pure_bind]
  refine leaves_bind (P := (· = false)) (leaves_via _ (leaves_bind none fun a ha => ?_)) fun a ha => ?_
  · subst ha; rfl
  · exact And.intro hw ha

/-! ## Tables that do not multiply -/
@[reducible] def flat : Shape :=
  { K := F2, E := Empty, Spare := Empty, τ := 1, n _ := 0, lead _ := True, lift := .proj ⟨⟨0, 0⟩, trivial⟩, free := 0, f := nofun, g := nofun,
    weight := nofun, res := 0, treeWeight _ := 0, Head := Empty, Tail := Empty, Pad := Empty, Seed := Unit, Com := Unit,
    Label := Empty, dm := 0, ln := 1, head _ := 0, cut := 0 }
@[reducible] def none : Rel flat.K flat.Wit flat.Pad := plain (St := Unit) (NQ := Empty) (NH := Empty) (fun _ => nofun) fun _ => nofun
/-- The digest is β, and a counter passes if β is zero. -/
def flatOps : Ops none Empty fun _ => Unit where
  Salt := Unit
  Sent := Unit
  T := { Tops := Unit, Open := Unit, grow _ _ _ := pure fun _ _ => (), reveal _ _ _ _ := pure (some ()), regrow _ _ _ := pure (some fun _ _ => ()) }
  C := { D := F2, counters := 1, first _ _ _ _ := pure 0, one _ := pure (0, ()), second _ _ β _ := pure (β 0), ask _ _ := pure (),
         next _ h _ := pure h, chi _ := pure nofun, third h _ _ := pure h, last h _ := pure (if h = 0 then some 1 else .none) }
  nonce := pure ()
  salt _ _ := pure ()
  coins _ _ _ := pure ((), 0)
  leaf _ _ j _ := pure ((), 0, fun _ => j)
  hash _ _ := nofun
/-- All premises of `Accepted` but `Exact` hold, and the prover's proof is refused. -/
theorem needs_exact : none.Graded (flat.dm + 1) ∧ flatOps.T.Correct (fun _ => True) ∧ flatOps.Plain ∧ ¬ flatOps.Accepts := by
  have hT : flatOps.T.Correct fun _ => True := ⟨fun _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial,
    fun _ _ _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ _ => by simp [flatOps], fun _ _ _ _ _ _ _ => ⟨_, rfl, fun _ _ _ => rfl⟩⟩
  have hO : flatOps.Plain := ⟨⟨fun _ _ _ _ => trivial, fun _ => trivial, fun _ _ _ _ => trivial, fun _ _ => trivial,
    fun _ _ _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial⟩, fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ => nofun⟩
  refine ⟨⟨fun _ _ => nofun, fun _ _ _ => nofun⟩, hT, hO, fun h => ?_⟩
  let x : none.St × none.Say := ((), (), fun _ _ => ())
  let g : Empty → Unit := fun _ => ()
  have m := val_mem_fixed g (flatOps.prove x 0)
  have one : (1 : flat.Chal) ≠ 0 := fun e => by simpa using congrFun e ⟨⟨0, 0⟩, trivial⟩
  cases e : val g (flatOps.prove x 0) with
  | none =>
    simp only [Ops.prove_eq, val_bind, val_map, Option.map_eq_none_iff] at e
    have := Ops.stuck_of_none hT e (0 : Fin 1) (List.mem_finRange _) 1
      (by simp [Ops.draft, Ops.commit, Chain.talk, flatOps, Chain.rounds, Rel.lines, tags, plain]; rfl)
    simp [one] at this
  | some π =>
    rw [e] at m
    have v := h g x 0 (fun _ => ⟨nofun, fun _ _ => nofun⟩) π m
    rw [fixed_eq_val g (Ops.noDraw_verify hT hO ..)] at v
    replace v : val g (flatOps.verify () π) = true := by simpa using congrArg (true ∈ ·.support) v.symm
    obtain ⟨sent, k, y, -, rfl⟩ := Ops.mem_prove g hT hO m
    have u : ∀ k m, masks (S := flat) (fun _ _ => ()) (fun _ j => ((), 0, fun _ => j)) k m = 1 := fun k m => by
      simp only [masks, mask, Prod.snd_sum, share, Finset.sum_apply, LinearMap.proj_apply, LinearMap.zero_apply, add_zero]
      exact ((Equiv.funUnique (Fin 1) F2).symm.sum_comp _).symm.trans (by simp [sum_F2])
    simp [Ops.verify, Ops.recover, Chain.accepts, Chain.replay, Ops.draft, Ops.commit, Chain.talk, flatOps, Chain.rounds, Rel.lines,
      Rel.beta, tags, plain, slopes, u] at v
    obtain ⟨h0, h1, h2⟩ := v
    exact one_ne_zero ((congrFun h2 _).trans h1)
end Vrf.Vole.Witness
