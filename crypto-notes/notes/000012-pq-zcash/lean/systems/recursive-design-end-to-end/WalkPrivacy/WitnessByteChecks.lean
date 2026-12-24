import WalkPrivacy.MachineTestDefs
import WalkPrivacy.StrayChances
import WalkPrivacy.OnlyReleasedForm
import WalkPrivacy.PlanForm
import Ledger.FinderTransfer
noncomputable section
namespace WalkPrivacy
open Reproofs Law MaskedHiding Adv NodeHiding PrunedLedger
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
section
variable {U : ℕ} {P : Params} {S : Scheme ℕ} {s : Bool} {E : Env U ℕ} {R : Rec U} {h : Hon U ℕ}
theorem rel_wits (hP : P.Ok) (hS : S.Correct) (hk : ∀ a, (E.K a).avk = S.pub (sigKey E.H (E.sk a))) (i : Iv P s E R h)
    {r} (m : r ∈ R.rels) : ∃ W : WForm, W.toForm = r.2 ∧ Wits P S E.H W := by
  obtain ⟨e, u, a, b, c, d, f⟩ := i.rel r m
  refine ⟨{pf P E e r.2.e r.2.fee with ℓ := r.2.ℓ, sw := (e.plan P E).sw (e.sig P S E)}, ?_,
    (pf_ring hP (i.ok e (List.mem_of_getElem? u)) a b).2, build_S (ch := []) (fee := 0) hS (hk _) rfl⟩
  simp only [pf, ← c, ← d, ← f]

variable {Q : ℕ} {Tau Td Ξ St In X Str Os D₁ D₂ Pt Rc Ob Out : Type}
  (w : World U Q Tau Td Ξ Unit St In X Str Os D₁ D₂ Pt Rc Ob) {τ : Tau}
theorem byte_chk (hP : P.Ok) (hS : S.Correct) (hk : ∀ a, (E.K a).avk = S.pub (sigKey E.H (E.sk a))) (hc : ∀ m, w.chk τ m ())
    {hv g ξ} {v : _ → Out} (A : AdvBox U) : ∀ R h B n, Iv P s E R h → Only A R →
    World.byte P S {w with chk := fun τ m _ => Sound P S E.H w.Fn τ m} hv g s v τ ξ E (lift A) R h B n
      = w.byte P S hv g s v τ ξ E (lift A) R h B n := by
  induction A with
  | move m k ih =>
    intro R h B n i q
    have c : Sound P S E.H w.Fn τ m := .inr fun Y hY _ => by
      obtain ⟨r, u⟩ := List.exists_mem_of_ne_nil _ (q.1 Y hY).1
      exact (q.1 Y hY).2 r u ▸ rel_wits hP hS hk i u
    simp only [lift, World.byte, c, hc, true_and]
    generalize cmOf _ _ = cm
    split
    · rfl
    rename_i ct
    have j := fun n => ih _ _ _ (moveR P S E h B (m.move s)).2.2 n (i.step (S := S) hP B m ((not_not.mp ct).1 s)) (q.2 _)
    simp only [j]; rfl
  | boxV => intro _ _ _ _ _ q; exact q.elim
  | _ => intros; rfl
end

theorem side_chk {U Q cap N} [NeZero N] {P S H} {Tau Td Ξ St In X Str Os D₁ D₂ Pt Rc Ob ν : Type} [Finite ν] {atom : ℕ → ν}
    (w : World U Q Tau Td Ξ Unit St In X Str Os D₁ D₂ Pt Rc Ob) (hP : P.Ok) (hS : S.Correct) (hc : ∀ τ m, w.chk τ m ())
    (A : AdvBox U) (hA : ∀ τ, w.A τ = lift A) (o : ∀ tx, Only A (.init tx)) (μ hv g s v) :
    World.side P S {w with chk := fun τ m _ => Sound P S H w.Fn τ m} N H atom cap μ hv g s v
      = w.side P S N H atom cap μ hv g s v := by
  have : World.tree P S {w with chk := fun τ m _ => Sound P S H w.Fn τ m} N H atom cap hv g s v
      = w.tree P S N H atom cap hv g s v := funext fun ω => by
    simp only [World.tree, hA]
    exact congrArg _ (byte_chk (E := envR S (KeyedHops.om H fun i => ω.2.1 (atom i))) w hP hS (fun _ => rfl) (hc _) A _ _ _ _
      (Reach.init.iv (S := S) hP) (o _))
  rw [World.side, this]; rfl

namespace WalletModelTests
open PrunedLedger.ToySizeRuns
instance dV (P : Params) (H x w) : Decidable (VCell P H x w) := by unfold VCell; infer_instance
instance dW (H W) : Decidable (Wits P S H W) := by unfold Wits; infer_instance
instance dN (s E h R cm Y) : Decidable (narrow (U := 2) P s E h R cm Y) := by unfold narrow; infer_instance
def mirror (s : Bool) (E : Env 2 ℕ) (v : End 2 Unit → Bool) : List (Pair 2) → Rec 2 → Hon 2 ℕ → Box → Bool
  | [], _, _, _ => v (.bit true)
  | m :: l, R, h, B =>
    let cm := cmOf E.H ([false, true].flatMap fun t => (R.names t m).filterMap (R.plain t))
    let r := moveR P S E h B (m.move s)
    if Counts P R B cm m then match m.chains.flatten.flatten.find? (narrow P s (host E) h R cm ·) with
      | some Y => v (.found R h m () Y) | none => mirror s E v l (R.after m r.1) r.2.1 r.2.2
    else v (.bit false)
theorem mirror_eq (W s E v a) : ∀ (l : List (Pair 2)) R h B n, n + l.length ≤ 9 →
    ((world W).byte P S True (narrow P) s v () () E (play l) R h B n).eval id a = mirror s E v l R h B
  | [], _, _, _, _, _ => rfl
  | m :: l, R, h, B, n, c => by
    have ok : ∀ q, (world W).ok () q := fun q => ⟨(), rfl, trivial⟩
    have lt : n < 9 := by simp at c; omega
    have ih := fun R h B n => mirror_eq W s E v a l R h B n
    simp only [play, World.byte, mirror, ok, show ∀ m, (world W).chk () m () from fun _ => trivial, true_and, dif_pos lt,
      not_true, if_false]
    generalize cmOf _ _ = cm
    by_cases q : Counts P R B cm m
    swap; · rw [if_pos q, if_neg q]; rfl
    rw [if_neg (not_not.mpr q), if_pos q, show (fun Y => @decide (narrow P s (host E) h R cm Y) (Classical.propDecidable _))
      = fun Y => decide (narrow P s (host E) h R cm Y) by funext Y; congr]
    cases List.find? _ _ with
    | some Y => rfl
    | none =>
      generalize moveR P S E h B (m.move s) = r
      rcases r with ⟨_ | _ | _, h', B'⟩ <;> exact ih _ _ _ _ (by simp at c; omega)
def look (G : Hash ℕ) (s : Bool) (W : WForm) (cl : Bool) : End 2 Unit → Bool
  | .found R h _ _ Y => Y = W.toForm ∧
      cl = (0 :: (calls P (host (env G)) h R s W).dedup.map (Call.val G)).Nodup
  | _ => false
def seen (G : Hash ℕ) (s : Bool) (W : WForm) (cl : Bool) : Bool := Wits P S G W ∧ mirror s (env G) (look G s W cl)
  (StrayFormTests.moves.reverse ++ [.credit fun s => (1, if s then 2 else 5, .change 0 1, [[W.toForm]])]) (.init (·.tx G)) ⟨[], [], []⟩ ⟨[], []⟩
theorem seenH : ∀ s, seen H s (StrayFormTests.form (env H) s 1 (StrayFormTests.own (env H)) [] 0) true := by decide +kernel
theorem seenEpoch : ∀ s, seen HEpoch s (StrayFormTests.strange HEpoch) false := by decide +kernel
theorem clean_iff {G D} : finder G D = none ↔ (0 :: D.dedup.map (Call.val G)).Nodup := by
  rw [List.nodup_cons, finder_none, List.nodup_map_iff_inj_on (List.nodup_dedup D), and_comm]
  simp only [Clean, List.mem_dedup, List.mem_map, not_exists, not_and]
end WalletModelTests
end WalkPrivacy
