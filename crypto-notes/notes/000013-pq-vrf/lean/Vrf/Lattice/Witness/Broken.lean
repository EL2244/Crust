import Vrf.Lattice.Statement
import Vrf.Lattice.Proof.Bytes.Calls
import Vrf.Core.Proof.Delta
import Vrf.Core.Proof.Hidden
import Vrf.Core.Proof.Tables
import Common.Hops.Proof.LawVia
/-! # Controls: a prover that leaks k or w, and a proof with a free byte -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common Quantum Vrf.Core
variable {Q L : Type} {R : Q → Type} (S : Scheme Q R)

/-- The prover also shows what `f` computes from its key. -/
@[reducible] def telling (f : S.SK → Prog Q R L) : Scheme Q R :=
  { S with Leak := S.Leak × L, prove := fun pk k x a => do let l ← f k; (fun r => ((r.1.1, r.1.2, l), r.2)) <$> S.prove pk k x a }
/-- One user, as in Theorems 4 and 5. -/
abbrev one := S.system (S.lasting 1 false true)
/-- Asks for a proof at `x`, and computes the output at `x'` from the leak. -/
def thief (f : S.SK → Prog Q R L) (ev : S.PK → L → S.In → Prog Q R (Option S.Out)) (x x' : S.In) (a : S.Aux) :
    (one (telling S f)).Player (List ((Fin 1 × S.In) × S.Out)) := fun pk => do
  let r ← call (R := Two R (one (telling S f)).Reply) (.inr (.act (.prove 0 x a)))
  (fun y => y.toList.map ((0, x'), ·)) <$> left (ev (pk 0) r.2.2 x')
/-- Evaluate, from the public key and k. -/
def fromK (P : Params) (pk : Bytes) (k : Vec P.n6) (x : Input) : Hashing P (Option Output) := do
  some <$> out P pk x (dot P (inputVec P (← hash P pk x 0 [])) k)
/-- One request and `n` calls of the hash predict a fresh output. The tester made of this wins, and every simulator is told from the prover. -/
def Loses {P : Params} (rule : Rule) (f : SecretKey P → Hashing P L) (ev : Bytes → L → Input → Hashing P (Option Output))
    (x x' : Input) (rnd : Seed) (n : ℕ) : Prop :=
  let U := one (telling (scheme P rule) f); let A := thief (scheme P rule) f ev x x' rnd; let B := (U.checks 1).run A
  let μ := fun _ => unif Output
  (∀ pk, Law.Calls Sum.isLeft (A pk) n) ∧ Sends Sum.isLeft A 1 ∧ U.chance (rom P) (U.predicts 1) A = 1 ∧
  1 - 1 / 2 ^ 256 ≤ U.pseudorandom (rom P) μ B ∧
  ∀ M : U.Sim, 1 - 1 / 2 ^ 256 ≤ M.delta (rom P) μ ((U.answers μ true).run B) + M.delta (rom P) μ ((U.answers μ false).run B)
/-- A leak of k loses, and so does a leak of the scalars w of an input that was not requested. -/
def Leaks : Prop := ∀ (P : Params) rule (x x' : Input) rnd, x ≠ x' → Loses rule (fun k => pure k.S.k) (fromK P) x x' rnd 2 ∧
  Loses rule (fun k => (fun s => dot P (inputVec P s) k.S.k) <$> hash P k.pk x' 0 []) (fun pk w x => some <$> out P pk x w) x x' rnd 1

/-- A proof carries a byte that the verifier does not read. -/
@[reducible] def padded : Scheme Q R := { S with
  Proof := S.Proof × Fin 256, verify := fun pk x p => S.verify pk x p.1
  prove := fun pk k x a => (fun r => ((r.1.1.map (·, 0), r.1.2), r.2)) <$> S.prove pk k x a }
/-- Asks for a proof and changes the byte. -/
def flip (x : S.In) (a : S.Aux) (p : S.Proof) : (one (padded S)).Player (Fin 1 × S.In × S.Proof × Fin 256) := fun _ =>
  (fun r => (0, x, (r.1.map (·.1)).getD p, 1)) <$> call (R := Two R (one (padded S)).Reply) (.inr (.act (.prove 0 x a)))
/-- With one request and no call of the hash, such proofs are altered whenever Prove succeeds. -/
def Mauls : Prop := ∀ (P : Params) rule x rnd, let S := scheme P rule; let A := flip S x rnd []
  (∀ pk, Law.Calls Sum.isLeft (A pk) 0) ∧ Sends Sum.isLeft A 1 ∧
  1 - S.gapAt (rom P) x rnd ≤ (one (padded S)).chance (rom P) (Scheme.mauls _) A ∧
  ∀ e, Complete P e → Precise P rule → 1 - 1 / 2 ^ e ≤ (one (padded S)).chance (rom P) (Scheme.mauls _) A

theorem serve_left (U : System Q R) {α : Type} (p : Prog Q R α) (s : U.State) : (left p).serve U.host s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem fixed_sure {α : Type} (g) {p : Prog Q R α} {E : α → Prop} (h : Leaves E p) {f : α → Prog Q R Prop}
    (hf : ∀ a, E a → fixed g (f a) = .pure True) : fixed g (p >>= f) = .pure True := by
  induction p with
  | ret a => exact hf a h
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b (h b))).trans (PMF.bind_const ..)
  | ask x k ih => exact ih _ (h _)
theorem pr_one {E : Env Q R} (hE : Tabled E fun _ => true) {p : Prog Q R Prop} (h : ∀ g, fixed g p = .pure True) : E.Pr p = 1 :=
  (Proof.pr_eq hE (p' := pure True) fun g => by rw [h]; rfl).trans (by simp [Env.Pr, Env.law, Pure.pure, lawWith, PMF.pure_map])
theorem one_run {α : Type} (win : (one S).Goal α) (A : (one S).Player α) : ((one S).game win).run A () =
    S.keygen >>= fun k => (A fun _ => k.1).serve (one S).host (fun _ => k.1, fun _ => (k.2, k.2), []) >>= fun r => win r.1 r.2 := by
  refine (Law.map_bind ..).trans ((Law.map_bind ..).trans ((Law.bind_assoc ..).trans (congrArg _ (funext fun k => ?_))))
  have e : (Fin.cons k Fin.elim0 : Fin 1 → _) = fun _ => k := funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  exact congrArg (fun v : Fin 1 → S.PK × S.SK => (A fun i => (v i).1).serve (one S).host
    (fun i => (v i).1, fun i => ((v i).2, (v i).2), []) >>= fun r => win r.1 r.2) e
theorem thief_wins {E : Env Q R} (hE : Tabled E fun _ => true) (f : S.SK → Prog Q R L) (ev) {x x' : S.In} (a) (n : x ≠ x')
    (hk : Leaves (fun y => NoDraw (f y.2) ∧ (∀ l, NoDraw (ev y.1 l x')) ∧ NoDraw (S.eval y.1 y.2 x') ∧ ∀ g, ∃ v,
      Hop.eval g (ev y.1 (Hop.eval g (f y.2)) x') = some v ∧ Hop.eval g (S.eval y.1 y.2 x') = some v) S.keygen) :
    (one (telling S f)).chance E ((one (telling S f)).predicts 1) (thief S f ev x x' a) = 1 := by
  refine pr_one hE fun g => ?_
  rw [one_run]
  refine fixed_sure g hk fun k ⟨nf, ne, nd, so⟩ => ?_
  obtain ⟨v, e, val⟩ := so g
  have run : (thief S f ev x x' a fun _ => k.1).serve (one (telling S f)).host (fun _ => k.1, fun _ => (k.2, k.2), []) =
      f k.2 >>= fun l => S.prove k.1 k.2 x a >>= fun r => (fun y => (y.toList.map ((0, x'), ·), (fun _ => k.1),
        Function.update (fun _ => (k.2, k.2)) 0 (k.2, r.2), [⟨.act (.prove 0 x a), r.1.1, r.1.2, l⟩])) <$> ev k.1 l x' := by
    refine (Law.map_bind ..).trans ((Law.map_bind ..).trans ((Law.bind_assoc ..).trans (congrArg _ (funext fun l =>
      (Law.map_bind ..).trans (congrArg _ (funext fun r => ?_))))))
    refine (Quantum.serve_map ..).trans ?_
    rw [serve_left]
    exact Law.map_bind ..
  rw [run, LawfulMonad.bind_assoc, Hop.fixed_bind, Hop.fixed_eval g nf, PMF.pure_bind, LawfulMonad.bind_assoc]
  refine fixed_sure g (Hop.leaves_true _) fun r _ => ?_
  rw [bind_map_left, Hop.fixed_bind, Hop.fixed_eval g (ne _), PMF.pure_bind, e]
  refine (Hop.fixed_bind ..).trans ((congrArg (PMF.bind · _) ((Hop.fixed_map ..).trans (congrArg _ (Hop.fixed_eval g nd)))).trans ?_)
  rw [PMF.pure_map, PMF.pure_bind]
  refine congrArg PMF.pure (eq_true (.inl ⟨⟨?_, by simp⟩, val⟩))
  rintro ⟨l, hl, ⟨l', h, -⟩ | ⟨y, b, h, rfl | ⟨⟨⟩⟩⟩⟩
  · simpa [System.acts] using (h.trans hl).subset List.mem_cons_self
  · simpa [System.acts, n.symm] using hl.subset h
theorem loses {P : Params} {rule} {f : SecretKey P → Hashing P L} {ev x x' rnd n}
    (win : (one (telling (scheme P rule) f)).chance (rom P) (System.predicts _ 1) (thief (scheme P rule) f ev x x' rnd) = 1)
    (c : ∀ pk, Law.Calls Sum.isLeft (thief (scheme P rule) f ev x x' rnd pk) n)
    (s : Sends Sum.isLeft (thief (scheme P rule) f ev x x' rnd) 1) : Loses rule f ev x x' rnd n := by
  unfold Loses
  intro U A B μ
  have test : 1 - 1 / 2 ^ 256 ≤ U.pseudorandom (rom P) μ B := by
    have := (Proof.hiddenIsUnpredictable _ _ U 1).1 μ (1 / 2 ^ 256) (rom P) A (by positivity) fun e y => by
      rw [show μ e y = _ from PMF.uniformOfFintype_apply (α := Fin 32 → Fin 256) y]; simp; norm_num
    rw [win] at this; linarith
  exact ⟨c, s, win, test, fun M => test.trans ((le_abs_self _).trans ((Proof.deltaHides _ _ U μ).1 M _ _))⟩
theorem leaks : Leaks := fun P rule x x' rnd n =>
  have tab := Proof.whole_tabled (Proof.whole_random fun _ : Bytes => unif P.Stream) fun _ => true
  have nd (k : SecretKey P) := Hop.noDraw_map some (evaluate_noDraw P x' k)
  ⟨loses (thief_wins _ tab _ _ _ n fun _ => Hop.leaves_map _ fun k => ⟨trivial, fun _ _ _ => trivial, nd k, fun _ => ⟨_, rfl, rfl⟩⟩)
    (fun _ => ⟨Nat.zero_le _, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩)
    fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
  loses (thief_wins _ tab _ _ _ n fun _ => Hop.leaves_map _ fun k => ⟨fun _ => trivial, fun _ _ => trivial, nd k, fun _ => ⟨_, rfl, rfl⟩⟩)
    (fun _ => ⟨Nat.zero_le _, fun _ => ⟨by simp, fun _ => trivial⟩⟩) fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩

theorem one_le_bind {α : Type} (p : PMF α) {f f' : α → PMF Prop} (h : ∀ a, 1 ≤ f a True + f' a True) :
    1 ≤ p.bind f True + p.bind f' True := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add, ← p.tsum_coe]
  exact ENNReal.tsum_le_tsum fun a => by rw [← mul_add]; exact le_mul_of_one_le_right' (h a)
theorem flip_wins {E : Env Q R} (hE : Tabled E fun _ => true) (x a p) :
    1 - S.gapAt E x a ≤ (one (padded S)).chance E (Scheme.mauls _) (flip S x a p) := by
  have := Proof.pr_le_sum hE (pure True) ![((one (padded S)).game (Scheme.mauls _)).run (flip S x a p) (),
    do let k ← S.keygen; S.fails true k.1 (k.2, k.2) x a] fun g => ?_
  · rw [pr_one hE fun _ => rfl, Fin.sum_univ_two] at this
    exact sub_le_iff_le_add.2 this
  rw [Fin.sum_univ_two]
  refine le_trans (PMF.coe_le_one _ _) ?_
  show 1 ≤ fixed g (Code.run _ _ _) True + fixed g (_ >>= _) True
  rw [one_run, Hop.fixed_bind, Hop.fixed_bind]
  refine one_le_bind _ fun k => ?_
  rw [Scheme.fails, ← PMF.bind_const (fixed g (S.eval k.1 k.2 x)) (fixed g (Prog.serve _ _ _ >>= _)), Hop.fixed_bind g (S.eval _ _ _)]
  refine one_le_bind _ fun y => ?_
  have run : (flip S x a p fun _ => k.1).serve (one (padded S)).host (fun _ => k.1, fun _ => (k.2, k.2), []) =
      (fun r => ((0, x, r.1.1.getD p, 1), (fun _ => k.1), Function.update (fun _ => (k.2, k.2)) 0 (k.2, r.2),
        [⟨.act (.prove 0 x a), r.1.1.map (·, 0), r.1.2⟩])) <$> S.prove k.1 k.2 x a := by
    refine (Law.map_bind ..).trans ((Law.map_bind ..).trans ((Law.map_bind ..).trans (congrArg _ (funext fun r => ?_))))
    obtain ⟨⟨_ | _, _⟩, _⟩ := r <;> rfl
  rw [run, bind_map_left, Hop.fixed_bind, Hop.fixed_bind]
  refine one_le_bind _ fun r => ?_
  cases e : r.1.1 with
  | none => exact le_add_left (by simp [fixed, Pure.pure])
  | some t =>
    simp only [Scheme.mauls, Option.elim, Option.getD, Hop.fixed_bind, Hop.fixed_map, PMF.map]
    refine one_le_bind _ fun v => ?_
    cases v with
    | none => exact le_add_left (by simp)
    | some v =>
      refine le_add_right ?_
      simp [fixed, Pure.pure, System.acts]
      exact (if_pos fun _ _ _ h => by cases h).ge
theorem mauls : Mauls := fun P rule x rnd =>
  have w := flip_wins (scheme P rule) (E := rom P) (Proof.whole_tabled (Proof.whole_random _) _) x rnd []
  ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩, w, fun _ c h => (sub_le_sub_left (c rule h x rnd) 1).trans w⟩
end Vrf.Lattice.Witness
