import Armv9.SpecializationV1
import Armv9.ArmExtras
import Isa.A64.Forms.Base
/-! # Weakest preconditions for Sail's monad (proof machinery; the statements use St, get, set and Total of this file) -/
namespace SailArm
open Sail Sail.ConcurrencyInterfaceV1 Armv9
set_option linter.deprecated false

/-- Values that Sail leaves unknown are 0, false or the first case. -/
abbrev St := SequentialState RegisterType trivialChoiceSource
abbrev Err := Sail.Error exception

def WP (m : SailM α) (σ : St) (Q : α → St → Prop) (E : Err → St → Prop) : Prop :=
  match m σ with
  | .ok a τ => Q a τ
  | .error e τ => E e τ

def never : Err → St → Prop := fun _ _ => False

theorem WP.run {m : SailM α} (h : WP m σ Q never) : ∃ a τ, m σ = .ok a τ ∧ Q a τ := by
  unfold WP at h; split at h
  · exact ⟨_, _, ‹_›, h⟩
  · exact h.elim

theorem WP.eq {m : SailM α} (h : WP m σ (fun a τ => a = v ∧ τ = σ') never) : m σ = .ok v σ' := by
  obtain ⟨a, τ, e, rfl, rfl⟩ := h.run; exact e

theorem WP.of_eq {m : SailM α} (h : m σ = .ok v τ) (q : Q v τ) : WP m σ Q E := by
  unfold WP; rw [h]; exact q

theorem WP.mono {m : SailM α} (h : WP m σ P never) (q : ∀ a τ, P a τ → Q a τ) : WP m σ Q E := by
  obtain ⟨a, τ, e, p⟩ := h.run; exact .of_eq e (q _ _ p)

theorem WP.congr {m m' : SailM α} (h : m = m') (q : WP m' σ Q E) : WP m σ Q E := h ▸ q

theorem WP.pure {a : α} (q : Q a σ) : WP (Pure.pure a : SailM α) σ Q E := q

theorem WP.bind {x : SailM α} {f : α → SailM β} (q : WP x σ (fun a τ => WP (f a) τ Q E) E) : WP (x >>= f) σ Q E := by
  unfold WP at *; simp only [Bind.bind, EStateM.bind]; split at q <;> rename_i h <;> simp only [h] <;> exact q

theorem WP.ite_pos {c : Prop} [Decidable c] {x y : SailM α} (h : c) (q : WP x σ Q E) : WP (ite c x y) σ Q E := by
  rw [if_pos h]; exact q
theorem WP.ite_neg {c : Prop} [Decidable c] {x y : SailM α} (h : ¬ c) (q : WP y σ Q E) : WP (ite c x y) σ Q E := by
  rw [if_neg h]; exact q
theorem WP.ite_split {c : Prop} [Decidable c] {x y : SailM α} (p : c → WP x σ Q E) (q : ¬ c → WP y σ Q E) : WP (ite c x y) σ Q E := by
  split
  · exact p ‹_›
  · exact q ‹_›

theorem WP.andM {x y : SailM Bool} (q : WP x σ (fun b τ => WP (ite (b = true) y (Pure.pure false)) τ Q E) E) : WP (x <&&> y) σ Q E := by
  unfold _root_.andM; refine WP.bind ?_
  have : (fun (b : Bool) τ => WP (match toBool b with | true => y | false => Pure.pure b) τ Q E) = fun b τ => WP (ite (b = true) y (Pure.pure false)) τ Q E := by
    funext b τ; cases b <;> rfl
  exact this ▸ q
theorem WP.orM {x y : SailM Bool} (q : WP x σ (fun b τ => WP (ite (b = true) (Pure.pure true) y) τ Q E) E) : WP (x <||> y) σ Q E := by
  unfold _root_.orM; refine WP.bind ?_
  have : (fun (b : Bool) τ => WP (match toBool b with | true => Pure.pure b | false => y) τ Q E) = fun b τ => WP (ite (b = true) (Pure.pure true) y) τ Q E := by
    funext b τ; cases b <;> rfl
  exact this ▸ q

/-- A clause of a decoder whose pattern does not match. -/
theorem WP.skip {c : Bool} {r : SailM Bool} {x y : SailM α} (h : c = false) (q : WP y σ Q E) :
    WP ((Pure.pure c <&&> r) >>= fun b => ite (b = true) x y) σ Q E := by subst h; exact q

theorem WP.throw {e : exception} (q : E (.User e) σ) : WP (sailThrow e : SailM α) σ Q E := q
theorem WP.assert {p : Bool} (h : p = true) (q : Q () σ) : WP (sail_assert p s) σ Q E := by subst h; exact q

def catchK (h : exception → SailM α) (Q : α → St → Prop) (E : Err → St → Prop) : Err → St → Prop
  | .User u, τ => WP (h u) τ Q E
  | e, τ => E e τ
theorem catchK.user (q : WP (h u) τ Q E) : catchK h Q E (.User u) τ := q
theorem WP.tryCatch {x : SailM α} (q : WP x σ Q (catchK h Q E)) : WP (sailTryCatch x h) σ Q E := by
  unfold WP at q; unfold WP sailTryCatch PreSail.sailTryCatch EStateM.tryCatch
  split at q <;> rename_i hx <;> simp only [hx]
  · exact q
  · rename_i e τ; cases e <;> exact q

theorem WP.ubool (q : Q false σ) : WP (undefined_bool ()) σ Q E := q
theorem WP.ubit (q : Q 0#1 σ) : WP (undefined_bit ()) σ Q E := q
theorem WP.uint (q : Q 0 σ) : WP (undefined_int ()) σ Q E := q
theorem WP.unat (q : Q 0 σ) : WP (undefined_nat ()) σ Q E := q
theorem WP.ubits {Q : BitVec n → St → Prop} (q : Q 0#n σ) : WP (undefined_bitvector n) σ Q E := q
theorem WP.uvec {a : α} {Q : Vector α n → St → Prop} (q : Q (Vector.replicate n a) σ) : WP (undefined_vector n a) σ Q E := q
theorem WP.upick {a : α} (q : Q a σ) : WP (internal_pick (a :: l)) σ Q E := q

/-! ## Early return -/

def WPE (m : SailME ρ α) (σ : St) (Q : α → St → Prop) (R : ρ → St → Prop) (E : Err → St → Prop) : Prop :=
  match (ExceptT.run m : SailM _) σ with
  | .ok (.ok a) τ => Q a τ
  | .ok (.error (.inr r)) τ => R r τ
  | .ok (.error (.inl e)) τ => E e τ
  | .error e τ => E e τ

theorem WP.runE {m : SailME α α} (q : WPE m σ Q Q E) : WP (SailME.run m) σ Q E := by
  unfold WPE at q; unfold WP SailME.run PreSail.PreSailME.run
  simp only [Bind.bind, EStateM.bind]; split at q <;> rename_i h <;> simp only [h] <;> exact q
theorem WPE.congr {m m' : SailME ρ α} (h : m = m') (q : WPE m' σ Q R E) : WPE m σ Q R E := h ▸ q
theorem WPE.pure {a : α} (q : Q a σ) : WPE (Pure.pure a : SailME ρ α) σ Q R E := q
theorem WPE.throw {r : ρ} (q : R r σ) : WPE (SailME.throw r : SailME ρ α) σ Q R E := q
theorem WPE.bind {x : SailME ρ α} {f : α → SailME ρ β} (q : WPE x σ (fun a τ => WPE (f a) τ Q R E) R E) : WPE (x >>= f) σ Q R E := by
  unfold WPE at *
  simp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, EStateM.bind] at *
  split at q <;> rename_i h <;> simp only [h] <;> exact q
theorem WPE.lift {x : SailM α} (q : WP x σ Q E) : WPE (liftM x : SailME ρ α) σ Q R E := by
  unfold WP at q; unfold WPE
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.run, Functor.map, EStateM.map]
  split at q <;> rename_i h <;> simp only [h] <;> exact q
theorem WPE.ite_pos {c : Prop} [Decidable c] {x y : SailME ρ α} (h : c) (q : WPE x σ Q R E) : WPE (ite c x y) σ Q R E := by
  rw [if_pos h]; exact q
theorem WPE.ite_neg {c : Prop} [Decidable c] {x y : SailME ρ α} (h : ¬ c) (q : WPE y σ Q R E) : WPE (ite c x y) σ Q R E := by
  rw [if_neg h]; exact q
theorem WPE.ite_split {c : Prop} [Decidable c] {x y : SailME ρ α} (p : c → WPE x σ Q R E) (q : ¬ c → WPE y σ Q R E) : WPE (ite c x y) σ Q R E := by
  split
  · exact p ‹_›
  · exact q ‹_›
theorem WPE.andM {x y : SailME ρ Bool} (q : WPE x σ (fun b τ => WPE (ite (b = true) y (Pure.pure false)) τ Q R E) R E) : WPE (x <&&> y) σ Q R E := by
  unfold _root_.andM; refine WPE.bind ?_
  have : (fun (b : Bool) τ => WPE (match toBool b with | true => y | false => Pure.pure b) τ Q R E) = fun b τ => WPE (ite (b = true) y (Pure.pure false)) τ Q R E := by
    funext b τ; cases b <;> rfl
  exact this ▸ q
theorem WPE.orM {x y : SailME ρ Bool} (q : WPE x σ (fun b τ => WPE (ite (b = true) (Pure.pure true) y) τ Q R E) R E) : WPE (x <||> y) σ Q R E := by
  unfold _root_.orM; refine WPE.bind ?_
  have : (fun (b : Bool) τ => WPE (match toBool b with | true => Pure.pure b | false => y) τ Q R E) = fun b τ => WPE (ite (b = true) (Pure.pure true) y) τ Q R E := by
    funext b τ; cases b <;> rfl
  exact this ▸ q

/-! ## Loops -/

open Lean.Order in
instance : MonadTail SailM where
  instCCPO α := inferInstanceAs (CCPO (St → FlatOrder (EStateM.Result.error (α := α) Sail.Error.Unreachable (default : St))))
  bind_mono_right {_ _ a f₁ f₂} _ h := by
    intro σ
    change FlatOrder.rel (EStateM.bind a f₁ σ) (EStateM.bind a f₂ σ)
    unfold EStateM.bind; split
    · exact h _ _
    · exact .refl

theorem loop_eq {m : Type → Type} [Monad m] [LawfulMonad m] [Lean.Order.MonadTail m] (l : Lean.Loop) (b : β) (f : Unit → β → m (ForInStep β)) :
    forIn l b f = (f () b >>= fun r => match r with | .done v => pure v | .yield v => forIn l v f) :=
  Lean.Loop.forIn_eq_of_monadTail
theorem loop_eqM (l : Lean.Loop) (b : β) (f : Unit → β → SailM (ForInStep β)) :
    forIn l b f = (f () b >>= fun r => match r with | .done v => pure v | .yield v => forIn l v f) := loop_eq ..
theorem loop_eqE (l : Lean.Loop) (b : β) (f : Unit → β → SailME ρ (ForInStep β)) :
    forIn l b f = (f () b >>= fun r => match r with | .done v => pure v | .yield v => forIn l v f) := loop_eq ..

/-- for i in [lo:hi:1]i, as a recursion on the number of rounds -/
def rounds [Monad m] (f : Int → β → m (ForInStep β)) : Nat → Int → β → m β
  | 0, _, b => pure b
  | k + 1, i, b => f i b >>= fun r => match r with | .done v => pure v | .yield v => rounds f k (i + 1) v

theorem range_eq {m : Type → Type} [Monad m] (lo hi : Int) (h : (1 : Int) ≠ 0) (b : β) (f : Int → β → m (ForInStep β)) :
    forIn ({ start := lo, stop := hi, step := 1, step_pos := h } : IntRange) b f = rounds f (hi + 1 - lo).toNat lo b := by
  have : ∀ k i b hs, (hi + 1 - i).toNat = k → lo ≤ i →
      IntRange.forIn'.loop { start := lo, stop := hi, step := 1, step_pos := h } (fun i _ => f i) b i hs = rounds f k i b := by
    intro k; induction k with
    | zero => intro i b hs e l; rw [IntRange.forIn'.loop, dif_neg]; rfl; simp [Membership.mem]; omega
    | succ k ih =>
      intro i b hs e l; rw [IntRange.forIn'.loop, dif_pos (by simp [Membership.mem]; omega), rounds]
      congr 1; funext r; cases r with
      | done => rfl
      | yield v => exact ih (i + 1) _ _ (by omega) (by omega)
  exact this _ _ _ _ rfl (Int.le_refl _)

theorem rounds_zero [Monad m] (f : Int → β → m (ForInStep β)) : rounds f 0 i b = pure b := rfl
theorem rounds_succ [Monad m] (f : Int → β → m (ForInStep β)) :
    rounds f (k + 1) i b = (f i b >>= fun r => match r with | .done v => pure v | .yield v => rounds f k (i + 1) v) := rfl

/-- A loop with an invariant; I j b τ holds before round j. -/
theorem WP.rounds {f : Int → β → SailM (ForInStep β)} (I : Nat → β → St → Prop) (k : Nat) (lo : Int) (h0 : I 0 b σ)
    (hs : ∀ j b τ, j < k → I j b τ → WP (f (lo + j) b) τ (fun r τ' => ∃ v, r = .yield v ∧ I (j + 1) v τ') never)
    (q : ∀ v τ, I k v τ → Q v τ) : WP (rounds f k lo b) σ Q E := by
  induction k generalizing lo b σ I with
  | zero => exact q _ _ h0
  | succ k ih =>
    refine WP.bind ((hs 0 b σ (by omega) h0).mono ?_ |> fun x => by simpa using x)
    rintro r τ ⟨v, rfl, hv⟩
    refine ih (fun j => I (j + 1)) (lo + 1) hv (fun j b τ hj hI => ?_) q
    have := hs (j + 1) b τ (by omega) hI
    rwa [show lo + ((j + 1 : Nat) : Int) = lo + 1 + j by omega] at this

/-! ## Registers -/

set_option maxHeartbeats 0 in
instance (r : Register) : Nonempty (RegisterType r) := by cases r <;> exact ⟨default⟩

/-- The value of a register (all are present in the states of the theorems). -/
noncomputable def get (σ : St) (r : Register) : RegisterType r := (σ.regs.get? r).getD Classical.ofNonempty
def set (σ : St) (r : Register) (v : RegisterType r) : St := { σ with regs := σ.regs.insert r v }
def Total (σ : St) : Prop := ∀ r, (σ.regs.get? r).isSome

theorem get_set_same (σ : St) (r v) : get (set σ r v) r = v := by simp [get, set]
theorem get_set_ne (σ : St) {r r'} (v) (h : r ≠ r') : get (set σ r v) r' = get σ r' := by
  simp [get, set, Std.ExtDHashMap.get?_insert, h]
theorem Total.set (h : Total σ) (r v) : Total (set σ r v) := fun r' => by
  have := h r'; simp only [SailArm.set, Std.ExtDHashMap.get?_insert]; split <;> simp_all
theorem mem_set (σ : St) (r v) : (set σ r v).mem = σ.mem := rfl
theorem acc_set (σ : St) (r v) : (set σ r v).accesses = σ.accesses := rfl
theorem set_set (σ : St) (r v v') : set (set σ r v) r v' = set σ r v' := by
  simp only [set]; congr 1; ext r' x; simp only [Std.ExtDHashMap.get?_insert]; split <;> rfl
theorem set_get (h : Total σ) (r) : set σ r (get σ r) = σ := by
  have := h r
  simp only [set, get]; congr 1; ext r' x; simp only [Std.ExtDHashMap.get?_insert]; split
  · rename_i e; cases eq_of_beq e; cases hx : σ.regs.get? r <;> simp_all
  · rfl

theorem WP.read {Q : RegisterType r → St → Prop} (h : Total σ) (q : Q (get σ r) σ) : WP (readReg r) σ Q E := by
  have := h r
  unfold WP readReg PreSail.readReg get at *
  simp only [Bind.bind, EStateM.bind, getThe, MonadState.get, MonadStateOf.get, EStateM.get]
  cases hx : σ.regs.get? r <;> simp_all [Pure.pure, EStateM.pure]
theorem WP.write (q : Q () (set σ r v)) : WP (writeReg r v) σ Q E := q

end SailArm
