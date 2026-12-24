import Vrf.Lattice.Proof.Secrecy.Plan
import Vrf.Math.Fresh
import Common.OracleGames.Proof.Law
import Common.Tools.OracleTable
/-! # A hybrid game as a mean over the matrices, the secrets and the uniform layers -/
noncomputable section
namespace Vrf.Lattice.Secrecy.Keys
open Classical Common Vrf.Core Vrf.Lattice.Streams Function
open scoped ENNReal

section Tables
variable {Z Y α : Type} {μ : PMF Y}
/-- The answer at z₀ passes through f. -/
def patched (z₀ : Z) [∀ z, Decidable (z = z₀)] (f : Y → Y) (z : Z) : Prog Z (fun _ => Y) Y := (fun y => if z = z₀ then f y else y) <$> call z
theorem lazy_patched (z₀ : Z) [∀ z, Decidable (z = z₀)] (f : Y → Y) (p : Prog Z (fun _ => Y) α) (T : Z → Option Y) (y : Y) :
    lazy (fun _ => μ) (p.via (patched z₀ f)) (update T z₀ (some y)) = lazy (fun _ => μ) p (update T z₀ (some (f y))) := by
  induction p generalizing T with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b T)
  | ask z k ih =>
    show lazy _ (.ask z fun v => (k (if z = z₀ then f v else v)).via (patched z₀ f)) _ = _
    by_cases h : z = z₀
    · subst h
      rw [lazy_ask_some _ (update_self ..), lazy_ask_some _ (update_self ..), if_pos rfl, ih]
    · simp only [if_neg h]
      cases e : T z with
      | some v => rw [lazy_ask_some _ ((update_of_ne h ..).trans e), lazy_ask_some _ ((update_of_ne h ..).trans e), ih]
      | none =>
        rw [lazy_ask_none _ ((update_of_ne h ..).trans e), lazy_ask_none _ ((update_of_ne h ..).trans e)]
        exact congrArg μ.bind (funext fun v => by rw [update_comm (Ne.symm h), update_comm (Ne.symm h), ih])
/-- The table that holds y at z₀ alone. -/
def only (z₀ : Z) (y : Y) : Z → Option Y := update (fun _ => none) z₀ (some y)
theorem only_self (z₀ : Z) (y : Y) : only z₀ y z₀ = some y := update_self ..
theorem lazy_only (z₀ : Z) (p : Prog Z (fun _ => Y) α) (a : α) :
    lazy (fun _ => μ) p (fun _ => none) a = mean μ fun y => lazy (fun _ => μ) p (only z₀ y) a := by
  rw [← fill p (z := z₀) (T := fun _ => none) rfl]; rfl
theorem lazy_via (z₀ : Z) [∀ z, Decidable (z = z₀)] (f : Y → Y) (p : Prog Z (fun _ => Y) α) (a : α) :
    lazy (fun _ => μ) (p.via (patched z₀ f)) (fun _ => none) a = mean μ fun y => lazy (fun _ => μ) p (only z₀ (f y)) a := by
  rw [lazy_only z₀]; simp only [only, lazy_patched]
theorem each_reads {n : ℕ} (z : Fin n → Z) (T : Z → Option Y) :
    ∀ r ∈ (lawWith (ro fun _ => μ) (each n fun i => (call (z i) : Prog Z (fun _ => Y) Y)) T).support,
      ∀ i y, T (z i) = some y → r.1 i = y := by
  induction n generalizing T with
  | zero => intro _ _ i; exact i.elim0
  | succ n ih =>
    intro r hr i y h
    rw [each_succ] at hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    obtain rfl := mem_lawWith_pure.1 hr
    rw [lawWith_call] at ha
    obtain ⟨e, e'⟩ := mem_ro _ ha
    refine Fin.cases (motive := fun i => T (z i) = some y → Fin.cons (α := fun _ => Y) a.1 b.1 i = y) (e' y) (fun i h => ?_) i h
    refine ih (fun i => z i.succ) _ b hb i y ?_
    rw [e]
    by_cases c : z i.succ = z 0
    · rw [c] at h ⊢; rw [update_self, e' y h]
    · rw [update_of_ne c, h]
end Tables

variable {P : Params} {G G' : Type} {RG : G → Type} {RG' : G' → Type} (h : (x : G) → Prog G' RG' (RG x))
theorem via_untilBody (f : ℕ → Prog G RG (Verdict P)) (l : List ℕ) : (untilBody f l).via h = untilBody (fun a => (f a).via h) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [untilBody, via_bind, via_ite, via_pure, via_map, ih]
theorem via_foldlM {α β : Type} (f : β → α → Prog G RG β) (l : List α) (b : β) :
    (l.foldlM f b).via h = l.foldlM (fun b a => (f b a).via h) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp only [List.foldlM_cons, via_bind, ih]
theorem via_simProve (H : Bytes → Prog G RG P.Stream) (claim : Input → Prog G RG (Option Bytes)) (k x rnd s) :
    (simProve H claim k x rnd s).via h = simProve (fun p => (H p).via h) (fun x => (claim x).via h) k x rnd s := by
  unfold simProve
  split
  · rfl
  · simp only [via_bind]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun c => ?_))
    cases c with
    | none => rfl
    | some c =>
      simp only [via_bind, via_untilBody, via_foldlM, via_sample, via_pure]
      refine congrArg _ (funext fun r => congrArg (· >>= _) ?_)
      congr 1; funext l v; cases v <;> rfl

variable (P) [NeZero P.q] (D : Player P Prop)
abbrev plain (i : ℕ) := hybrid P (J := Unit) i (fun _ _ s => s) fun _ _ U => U
/-- All that follows the first six layers. It reads the secrets through k and e_7 alone. -/
def tail (K : Head P) (k : Vec P.n6) (e7 : Blocks 1 P.bind) : Hashing P Prop := do
  let σ ← xof P 2 K.bytes
  let u : Public P := ⟨K, Layer.make P.q (.draw _ _ _ P.q σ) 0 e7 k, ← sample (repeatsLaw P)⟩
  Prod.fst <$> (D fun _ => u.pk).serve (plain P 0).host ((u, (), k), [], [])
def whole (κ : Shared P → Secrets P → Head P → Head P) : Hashing P Prop := do
  let A ← shared P; let S ← sample (idealSecrets P); let U ← sample (uniformHead P A)
  tail P D (κ A S U) S.k S.e7
theorem run_eq {J : Type} (i : ℕ) (put : J → Secrets P → Head P → Head P) (p₀ : Bytes) (f : J → P.Stream → P.Stream)
    (h₂ : ∀ d, xofIn P 2 d ≠ p₀) (h₃ : ∀ d, xofIn P 3 d ≠ p₀) (j : J) :
    (hybrid P i (fun j p s => if p = p₀ then f j s else s) put).run D j =
      (whole P D fun A S U => Head.mix i (put j S U) (.make A S)).via (patched p₀ (f j)) := by
  have c (p : Bytes) (e : p ≠ p₀) : patched p₀ (f j) p = call p := by simp only [patched, if_neg e]; exact id_map' _
  have e (x) (s : (plain P 0).σ) : (fun r => (r.1, ((r.2.1.1, j, r.2.1.2.2), r.2.2))) <$> ((plain P 0).host x s).via (patched p₀ (f j)) =
      (hybrid P i (fun j p s => if p = p₀ then f j s else s) put).host x ((s.1.1, j, s.1.2.2), s.2) := by
    have c' (pk x t d) : patched p₀ (f j) (hashIn P pk x t d) = call _ := c _ (h₃ _)
    rcases x with p | x | ⟨_, x, rnd⟩ | _ | x
    · simp only [plain, hybrid, simCode, lookup, via_map, Functor.map_map]
      cases s.2.1.find? _ <;> rfl
    · simp only [plain, hybrid, simCode, hash, id_map', via_bind, via_call, via_pure, c']
      have n (pk x t d) : hashIn P pk x t d ≠ p₀ := h₃ _
      simp only [n, if_false, id_map']; rfl
    · simp only [plain, hybrid, simCode, via_map, Functor.map_map, via_simProve, via_bind, hash, via_call, via_pure, c', id_map']
      rfl
    · first | exact x.elim | rfl
  simp only [Quantum.Code.run, whole, tail, via_bind, via_sample, via_map, xof, via_call, c _ (h₂ _)]
  simp only [hybrid, simCode, _root_.map_bind, LawfulMonad.bind_assoc, map_pure, pure_bind, xof]
  refine congrArg _ (funext fun A => congrArg _ (funext fun S => congrArg _ (funext fun U => congrArg _ (funext fun σ =>
    congrArg _ (funext fun rep => ?_)))))
  refine ((congrArg (· >>= _) (serve_abs (fun s : (plain P 0).σ => ((s.1.1, j, s.1.2.2), s.2)) e _ ((_, (), S.k), [], [])).symm)).trans ?_
  simp only [bind_pure_comp, Functor.map_map]
  exact congrArg _ (via_serve _ _ _ _).symm
theorem hyb_eq (i : ℕ) : (plain P i).run D () = whole P D fun A S U => Head.mix i U (.make A S) := by
  have := run_eq P D i (fun (_ : Unit) _ U => U) [] (fun _ s => s) (fun _ => by simp [xofIn]) (fun _ => by simp [xofIn]) ()
  simp only [ite_self] at this
  rw [this, show patched [] (fun s : P.Stream => s) = call from funext fun p => by simp [patched], via_self]

abbrev ν : Bytes → PMF P.Stream := fun _ => unif P.Stream
theorem lazy_whole (κ) (T) : lazy (ν P) (whole P D κ) T True = mean (lawWith (ro (ν P)) (shared P) T) fun r =>
    mean (idealSecrets P) fun S => mean (uniformHead P r.1) fun U => lazy (ν P) (tail P D (κ r.1 S U) S.k S.e7) r.2 True := by
  rw [whole, Math.lazy_seq]; rfl
omit [NeZero P.q] in
theorem shared_reads (T) (i : Fin 6) (τ) (e : T (xofIn P 0 [Fin.ofNat 256 (i.val + 1)]) = some τ) :
    ∀ r ∈ (lawWith (ro (ν P)) (shared P) T).support, ∃ s, r.1 = Shared.draw P s ∧ s i = τ := fun r hr => by
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
  exact ⟨x.1, rfl, each_reads _ T x hx i τ e⟩
end Vrf.Lattice.Secrecy.Keys
