import VrfRefine.LatticeVrf.Proof.Abs
import VrfRefine.LatticeVrf.Statement.Calls
/-! # The model's programs at a fixed table -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open Common (Prog call each)
section
variable {Q α β : Type} {A : Q → Type} (h : (x : Q) → A x)
theorem fixed_bind (p : Prog Q A α) (f : α → Prog Q A β) : Common.fixed h (p >>= f) = (Common.fixed h p).bind fun a => Common.fixed h (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => Common.fixed h (f a)).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
theorem fixed_pure (a : α) : Common.fixed h (pure a : Prog Q A α) = .pure a := rfl
theorem fixed_map (p : Prog Q A α) (f : α → β) : Common.fixed h (f <$> p) = (Common.fixed h p).bind fun a => .pure (f a) :=
  fixed_bind h p _
theorem pure_inj {a b : α} (h : (PMF.pure a : PMF α) = .pure b) : a = b := by
  have : a ∈ (PMF.pure b : PMF α).support := h ▸ (PMF.mem_support_pure_iff _ _).2 rfl
  exact (PMF.mem_support_pure_iff _ _).1 this
theorem fixed_call (x : Q) : Common.fixed h (call x : Prog Q A (A x)) = .pure (h x) := rfl
theorem fixed_each (n : ℕ) (p : Fin n → Prog Q A α) (v : Fin n → α) (e : ∀ i, Common.fixed h (p i) = .pure (v i)) :
    Common.fixed h (each n p) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim ..)
  | succ n ih =>
    simp only [each, fixed_bind, e, ih (fun i => p i.succ) (fun i => v i.succ) fun i => e _, PMF.pure_bind, fixed_pure]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
end
section
open Classical
variable {P : Params} (g : Bytes → P.Stream)
theorem run_xof (t d) : Common.fixed g (xof P t d) = .pure (g (xofIn P t d)) := rfl
theorem run_hash (pk x t d) : Common.fixed g (hash P pk x t d) = .pure (g (hashIn P pk x t d)) := rfl
theorem run_shared : Common.fixed g (shared P) = .pure (.draw P fun i => g (xofIn P 0 [Fin.ofNat 256 (i.val + 1)])) := by
  rw [shared, fixed_map, fixed_each g 6 _ _ fun i => run_xof g _ _, PMF.pure_bind]
theorem run_out (pk x w) : Common.fixed g (out P pk x w) = .pure (output (g (hashIn P pk x 2 (digits P w)))) := by
  rw [out, fixed_map, run_hash, PMF.pure_bind]
theorem run_evaluate (k x) : Common.fixed g (evaluate P k x) =
    .pure (output (g (hashIn P k.pk x 2 (digits P (dot P (inputVec P (g (hashIn P k.pk x 0 []))) k.S.k))))) := by
  simp only [evaluate, fixed_bind, run_hash, PMF.pure_bind, run_out]
/-- Steps 3 to 6 of Verify at a table. -/
def decides (K : Head P) (K7 : Binding P) (pk : Bytes) (x : Input) (body claim : Bytes) : Option Output :=
  let m := decode P.tables K body
  if m.2 = 0 ∧ ∀ j, m.1.1 j % 2 = challenge (g (hashIn P pk x 1 (firstMessage K7 (inputVec P (g (hashIn P pk x 0 []))) claim m.1.1
    (fan K (low m.1.1) m.1.2.2)))) j then some (output (g (hashIn P pk x 2 (digits P (centres P claim))))) else none
theorem run_verify (pk x π) : Common.fixed g (verify P pk x π) = .pure (if KeyOk P pk ∧ ClaimOk P (π.drop P.body) then
    decides g (.read P (.draw P fun i => g (xofIn P 0 [Fin.ofNat 256 (i.val + 1)])) pk) (.read P (g (xofIn P 2 (pk.take (P.offset 6)))) pk)
      pk x (π.take P.body) (π.drop P.body) else none) := by
  unfold verify decides
  dsimp only
  split_ifs with h h1
  · simp only [fixed_bind, run_shared, PMF.pure_bind, h1.1, if_true, run_xof, run_hash, if_pos h1.2, fixed_map, run_out]
  · simp only [fixed_bind, run_shared, PMF.pure_bind]
    split_ifs with h2
    · simp only [fixed_bind, PMF.pure_bind, run_xof, run_hash, if_neg (not_and.1 h1 h2), fixed_pure]
    · rfl
  · rfl
/-- An attempt at a table. -/
def verdict (rule : Rule) (k : SecretKey P) (x : Input) (rnd : Seed) (b : Vec P.n6) (claim : Bytes) (a : ℕ) : Verdict P :=
  let s := g (hashIn P k.pk x 3 (List.ofFn k.seed ++ List.ofFn rnd ++ toLE 2 a)); let y := drawState P s
  judge k.K k.K7 b claim (walk rule k.S (challenge (g (hashIn P k.pk x 1 (y.message k.K k.K7 b claim)))) (fun j => coin P s (P.draws + j)) y)
def firstBody (f : ℕ → Verdict P) : List ℕ → Option Bytes × List (Verdict P)
  | [] => (none, [])
  | a :: l => if (f a).body.isSome then ((f a).body, [f a]) else ((firstBody f l).1, f a :: (firstBody f l).2)
theorem run_untilBody (p : ℕ → Hashing P (Verdict P)) (f) (e : ∀ a, Common.fixed g (p a) = .pure (f a)) (l) :
    Common.fixed g (untilBody p l) = .pure (firstBody f l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [untilBody, firstBody, fixed_bind, e, PMF.pure_bind]
    split_ifs
    · rfl
    · rw [fixed_map, ih, PMF.pure_bind]
def proved (rule : Rule) (k : SecretKey P) (x : Input) (rnd : Seed) (l : List ℕ) : Option Bytes → Option Bytes × Leak P
  | none => (none, k.repeats, none, [])
  | some claim => let r := firstBody (verdict g rule k x rnd (inputVec P (g (hashIn P k.pk x 0 []))) claim) l
    (r.1.map (· ++ claim), k.repeats, some claim, r.2)
theorem run_prove (rule k x rnd) : Common.fixed g (prove rule k x rnd) =
    .pure (proved g rule k x rnd (List.range 4096) (claimOf P (dot P (inputVec P (g (hashIn P k.pk x 0 []))) k.S.k))) := by
  simp only [prove, fixed_bind, run_hash, PMF.pure_bind]
  generalize List.range 4096 = l
  cases claimOf P (dot P (inputVec P (g (hashIn P k.pk x 0 []))) k.S.k)
  · rfl
  · dsimp only
    rw [fixed_bind, run_untilBody g _ _ fun a => by simp only [attempt, fixed_bind, run_hash, PMF.pure_bind, fixed_pure]; rfl,
      PMF.pure_bind]; rfl
theorem run_expand (seed) : Common.fixed g (expandSeed P seed) = .pure (
    let s := g (xofIn P 1 (List.ofFn seed)); let S := Secrets.draw P s
    let K := Head.make (.draw P fun i => g (xofIn P 0 [Fin.ofNat 256 (i.val + 1)])) S
    let K7 := Binding.make (.draw _ _ _ P.q (g (xofIn P 2 K.bytes))) S
    ⟨seed, S, Secrets.repeats P s, K, K7, K.bytes ++ encodeT P.q K7.t⟩) := by
  simp only [expandSeed, fixed_bind, run_xof, run_shared, PMF.pure_bind, fixed_pure]
end
theorem run_expandSeed (g : Oracle) (seed) : Common.fixed g (expandSeed cat1 seed) = .pure (keyOf g seed) := run_expand g seed
end VrfRefine.LatticeVrf
