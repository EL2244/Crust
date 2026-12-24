import Vrf.Lattice.Witness.Broken
import Vrf.Lattice.Witness.Pins
import Vrf.Lattice.Witness.Proof.Guess
import Vrf.Lattice.Witness.Proof.Rank
/-! # Control: a prover that leaks the scalars w of each requested input. Pin: what an answer shows of w -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common Quantum Vrf.Core Matrix Lattice.Streams
variable {Q L : Type} {R : Q → Type}

/-- The prover also shows what `f` computes from its key and the requested input. -/
@[reducible] def tellingAt (S : Scheme Q R) (f : S.SK → S.In → Prog Q R L) : Scheme Q R :=
  { S with Leak := S.Leak × L, prove := fun pk k x a => do let l ← f k x; (fun r => ((r.1.1, r.1.2, l), r.2)) <$> S.prove pk k x a }
variable (P : Params) (rule : Rule)
/-- The scalars w of an input, as Evaluate computes them. -/
def scalars (k : SecretKey P) (x : Input) : Hashing P (Fin P.m → ℤ) := (fun s => dot P (inputVec P s) k.S.k) <$> hash P k.pk x 0 []
abbrev leaky := one (tellingAt (scheme P rule) (scalars P))
/-- The coefficients of k. -/
abbrev Unknowns := Fin P.n6 × Fin 256
/-- The first scalar is this row times k, modulo Q. -/
def row (b : Vec P.n6) : Unknowns P → ZMod P.Q := fun j => (Digest.Poly.sign 0 j.2 * b j.1 (0 - j.2) : ℤ)
/-- A function of a linear system modulo Q. -/
abbrev Solver (n : ℕ) := Matrix (Fin n) (Unknowns P) (ZMod P.Q) → (Fin n → ZMod P.Q) → Unknowns P → ZMod P.Q
/-- It returns some solution of each system that has one. -/
def Solves {n : ℕ} (solve : Solver P n) : Prop := ∀ M v, (∃ k, M *ᵥ k = v) → M *ᵥ solve M v = v
/-- Asks for a proof at each `xs i`, hashes these inputs, solves for k′ from the first scalars, and evaluates at `x'` with k′. -/
def eliminator (m : 0 < P.m) {n : ℕ} (solve : Solver P n) (xs : Fin n → Input) (x' : Input) (rnd : Seed) :
    (leaky P rule).Player (List ((Fin 1 × Input) × Output)) := fun pk => do
  let w ← each n fun i => (fun r => (r.2.2 ⟨0, m⟩ : ZMod P.Q)) <$> call (R := Two _ (leaky P rule).Reply) (.inr (.act (.prove 0 (xs i) rnd)))
  left do
    let M ← each n fun i => (fun s => row P (inputVec P s)) <$> hash P (pk 0) (xs i) 0 []
    (fun y => y.toList.map ((0, x'), ·)) <$> fromK P (pk 0) (liftVec fun l => .of fun u => solve (of M) w (l, u)) x'
/-- n = 256·n6 + t requests and n + 2 calls of the hash predict a fresh output but for 2^-t. The tester made of this, with at most
one more of each, wins, and every simulator is told from the prover. -/
def Solved (m : 0 < P.m) (t : ℕ) : Prop := let n := 256 * P.n6 + t
  ∀ solve : Solver P n, Solves P solve → ∀ xs x' rnd, Function.Injective xs → (∀ i, xs i ≠ x') →
  let U := leaky P rule; let A := eliminator P rule m solve xs x' rnd; let B := (U.checks 1).run A; let μ := fun _ => unif Output
  (∀ pk, Law.Calls Sum.isLeft (A pk) (n + 2)) ∧ Sends Sum.isLeft A n ∧ 1 - 1 / 2 ^ t ≤ U.chance (rom P) (U.predicts 1) A ∧
  (∀ pk, Law.Calls Sum.isLeft (B pk) (n + 3)) ∧ Sends Sum.isLeft B (n + 1) ∧ 1 - 1 / 2 ^ t - 1 / 2 ^ 256 ≤ U.pseudorandom (rom P) μ B ∧
  ∀ M : U.Sim, 1 - 1 / 2 ^ t - 1 / 2 ^ 256 ≤ M.delta (rom P) μ ((U.answers μ true).run B) + M.delta (rom P) μ ((U.answers μ false).run B)
/-- **A leak of w loses,** if a stream holds b, as it does at the four sets. There t = 128 takes 9,344, 12,416, 16,256 and 11,392 requests.
Solvers and inputs exist, and `telling` is the case of a leak that does not read the input. -/
def ScalarsLeak : Prop := (∀ P rule m t, 256 * P.n6 ≤ room P.stream 0 P.Q → Solved P rule m t) ∧
  Each (fun P n => 256 * P.n6 + 128 = n ∧ ∃ m, ∀ rule, Solved P rule m 128) 9344 12416 16256 11392 ∧
  (∀ P n, ∃ solve : Solver P n, Solves P solve) ∧
  (∀ n < 2 ^ 64, ∃ (xs : Fin n → Input) (x' : Input), Function.Injective xs ∧ ∀ i, xs i ≠ x') ∧
  ∀ (L : Type) P rule (f : SecretKey P → Hashing P L), telling (scheme P rule) f = tellingAt (scheme P rule) fun k _ => f k

/-! ## What an answer shows of w -/
/-- An answer to a request has the fields of `Shown` and no other, and each verdict is a function of public data, the claim and an end of
the walk. -/
def Fields : Prop := (∀ i x rnd, (user P rule).Ans (.prove i x rnd) = (Option Bytes × List Bool × Option Bytes × List (Verdict P))) ∧
  ∀ g (k : SecretKey P) x rnd, ∀ r ∈ (fixed g (prove rule k x rnd)).support, ∀ v ∈ r.2.2.2,
    ∃ c ∈ r.2.2.1, ∃ e, v = judge k.K k.K7 (inputVec P (g (hashIn P k.pk x 0 []))) c e
/-- On tables with the same hash and the same claim at x, the simulator's answer and its next state have the same law. -/
def Blind [NeZero P.q] : Prop := ∀ μ, let G := (simulator P rule).game μ
  ∀ (g g' : (z : Bytes ⊕ G.Z) → Two (fun _ => P.Stream) G.V z) x rnd s,
  let w : Fin P.m → Fin P.Q := g (.inr (.inl x)); let w' : Fin P.m → Fin P.Q := g' (.inr (.inl x))
  (∀ p, g (.inl p) = g' (.inl p)) → (claimOf P fun i => (w i).val) = (claimOf P fun i => (w' i).val) →
  fixed g (G.host (.inr (.act (.prove 0 x rnd))) s) = fixed g' (G.host (.inr (.act (.prove 0 x rnd))) s)
/-- No claim shows the low two bits of a scalar. -/
def Coarse : Prop := ∀ w w' : Fin P.m → ℤ, (∀ i, w i / 4 = w' i / 4) → claimOf P w = claimOf P w'
def OnlyClaim : Prop := (∀ P rule, Fields P rule) ∧ (∀ (P : Params) [NeZero P.q] rule, Blind P rule) ∧ Sets Coarse

variable {P rule}
open Hop Vrf.Math
open scoped ENNReal
/-- k modulo Q. -/
def unknowns (k : Vec P.n6) : Unknowns P → ZMod P.Q := fun j => k j.1 j.2
theorem first_eq (m : 0 < P.m) (b k : Vec P.n6) : (dot P b k ⟨0, m⟩ : ZMod P.Q) = row P b ⬝ᵥ unknowns k := by
  rw [dot, ZMod.intCast_mod, at', dif_pos (by norm_num), Digest.Poly.sum_apply, dotProduct, Fintype.sum_prod_type]
  simp only [Digest.Poly.mul_apply, row, unknowns]
  push_cast
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm
theorem dot_congr (b : Vec P.n6) {k k' : Vec P.n6} (h : unknowns k = unknowns k') : dot P b k = dot P b k' := funext fun i => by
  refine (ZMod.intCast_eq_intCast_iff' ..).1 ?_
  unfold at'; split_ifs
  swap; · rfl
  simp only [Digest.Poly.sum_apply, Digest.Poly.mul_apply]
  push_cast
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun u _ => by rw [show (k l u : ZMod P.Q) = k' l u from congrFun h (l, u)]
theorem row_law (h : 256 * P.n6 ≤ room P.stream 0 P.Q) : (unif P.Stream).map (fun s => row P (inputVec P s)) = unif _ := by
  have a := (Main.plant P.stream P.Q 0 P.n6 0).1.2.2
  rw [runOut, show {s | RunsOut s 0 P.Q (256 * P.n6)} = ∅ from Set.eq_empty_of_forall_notMem (Main.rare.2 _ 0 P.logQ _ h)] at a
  have a := congrArg (PMF.map (row P)) (statDist_eq_zero.1 (le_antisymm (a.trans (by simp)) (statDist_nonneg ..)))
  rw [PMF.map_comp, PMF.map_comp] at a
  let φ : (Fin P.n6 → Ring P.Q) →+ (Unknowns P → ZMod P.Q) :=
    .mk' (fun b j => Digest.Poly.sign 0 j.2 * b j.1 (0 - j.2)) fun _ _ => funext fun _ => mul_add ..
  have s (u : Fin 256) : (Digest.Poly.sign 0 u * Digest.Poly.sign 0 u : ZMod P.Q) = 1 := by unfold Digest.Poly.sign; split_ifs <;> simp
  refine a.trans (.trans (congrArg (PMF.map · _) (funext fun b => funext fun j => ?_))
    (unif_map_hom φ fun y => ⟨fun l => .of fun v => Digest.Poly.sign 0 (0 - v) * y (l, 0 - v), funext fun j => ?_⟩))
  · simp [row, liftVec, φ, Digest.Poly.sign, apply_ite Int.cast]
  · show _ * (Digest.Poly.sign 0 (0 - (0 - j.2)) * y (j.1, 0 - (0 - j.2))) = _
    rw [sub_sub_cancel, ← mul_assoc, s, one_mul]
/-- The rows of the requested inputs have a kernel. -/
def deficient {n : ℕ} (xs : Fin n → Input) (pk : Bytes) : Hashing P Prop :=
  (fun M => ∃ d, d ≠ 0 ∧ of M *ᵥ d = 0) <$> each n fun i => (fun s => row P (inputVec P s)) <$> hash P pk (xs i) 0 []
theorem deficient_le {t : ℕ} (h : 256 * P.n6 ≤ room P.stream 0 P.Q) {xs : Fin (256 * P.n6 + t) → Input} (inj : Function.Injective xs) :
    (rom P).Pr (keygen P >>= fun k => deficient xs k.1) ≤ 1 / 2 ^ t := by
  have a {t d} (h : t ≠ 3) : Fee (¬ ∃ pk x, · = hashIn P pk x 0 []) (fun _ => 0) (xofIn P t d) 0 :=
    ⟨fun ⟨_, _, e⟩ => xofIn_ne_hashIn h e, le_rfl⟩
  have av : Avoids (∃ pk x, · = hashIn P pk x 0 []) (keygen P) := fun seed =>
    (avoids_of (expandSeed_pays (fun _ => a (by decide)) (a (by decide)) fun _ => a (by decide))).bind fun _ => trivial
  refine Env.pr_le_ofReal _ (by positivity) ?_
  rw [rom, Env.law_random, lazy_after av (F := fun _ => (each (256 * P.n6 + t) fun _ => unif (Unknowns P → ZMod P.Q)).map fun M => ∃ d, d ≠ 0 ∧ of M *ᵥ d = 0)
    fun k T e => ?_, PMF.bind_const, ← mean_ind_true, Common.mean_map]
  · refine (mean_deficient (e := P.logQ) rfl).trans_eq ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm P.n6, pow_add, ← mul_assoc, ← mul_pow,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, one_mul, one_div, ← inv_pow, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have := FreshOn.each (C := fun i z => hashIn P k.1 (xs i) 0 [] = z) (p := fun i => (fun s => row P (inputVec P s)) <$> hash P k.1 (xs i) 0 [])
    (fun i => FreshOn.read (μ := unif P.Stream) (pt := fun _ => hashIn P k.1 (xs i) 0 []) (Avoids.pure ()) (fun _ => rfl) fun s => row P (inputVec P s))
    (fun i j l => ⟨fun e => inj.ne l ((hashIn_inj rfl).1 e).2.1.symm, fun _ => trivial⟩) T fun z ⟨_, c⟩ => e z ⟨_, _, c.symm⟩
  simp only [row_law h] at this
  rw [← this, deficient, lazy_eq_lawWith, lazy_eq_lawWith, PMF.map_comp]
  exact (congrArg _ (Common.lawWith_bind ..)).trans (PMF.map_comp ..)
theorem noDraw_host : ∀ c s, NoDraw ((leaky P rule).host c s)
  | .inl _, _ => fun _ => trivial
  | .inr (.output _), _ => noDraw_map _ (noDraw_map _ (evaluate_noDraw _ _ _))
  | .inr (.act (.prove ..)), _ => noDraw_map _ (noDraw_map _ (noDraw_bind (p := scalars ..) (fun _ => trivial) fun _ =>
      noDraw_map _ (noDraw_map _ (prove_noDraw _ _ _ _ _))))
  | .inr (.act (.corrupt _)), _ => trivial
theorem eval_requests {β : Type} (g) (φ : (Fin P.m → ℤ) → β) (pk) (k : SecretKey P) (rnd) {n : ℕ} (xs : Fin n → Input) (l) :
    ∃ l', eval g ((each n fun i => (fun r => φ r.2.2) <$> call (R := Two _ (leaky P rule).Reply) (.inr (.act (.prove 0 (xs i) rnd)))).serve
      (leaky P rule).host (pk, fun _ => (k, k), l)) = (fun i => φ (eval g (scalars P k (xs i))), pk, fun _ => (k, k), l') ∧
      ∀ c ∈ l', c ∈ l ∨ ∃ i r, c = ⟨.act (.prove 0 (xs i) rnd), r⟩ := by
  induction n generalizing l with
  | zero => exact ⟨l, Prod.ext (funext fun i => i.elim0) rfl, fun _ => .inl⟩
  | succ n ih =>
    obtain ⟨l', e, m⟩ := ih (fun i => xs i.succ) (⟨.act (.prove 0 (xs 0) rnd), (eval g (prove rule k (xs 0) rnd)).1,
      (eval g (prove rule k (xs 0) rnd)).2, eval g (scalars P k (xs 0))⟩ :: l)
    refine ⟨l', ?_, fun c hc => (m c hc).elim (fun h => (List.mem_cons.1 h).elim (fun h => .inr ⟨_, _, h⟩) .inl) fun ⟨_, _, h⟩ => .inr ⟨_, _, h⟩⟩
    simp only [each_succ, serve_seq, Common.serve_map, serve_call, eval_bind, eval_map, System.host, Function.update_eq_self]
    rw [e]
    exact Prod.ext (funext (Fin.cases rfl fun _ => rfl)) rfl
theorem eliminator_wins (m) {n} {solve : Solver P n} (hs : Solves P solve) {xs x'} (rnd) (ne : ∀ i, xs i ≠ x') :
    1 - (rom P).Pr (keygen P >>= fun k => deficient xs k.1) ≤
      (leaky P rule).chance (rom P) (System.predicts _ 1) (eliminator P rule m solve xs x' rnd) := by
  have tab := Proof.whole_tabled (Proof.whole_random fun _ : Bytes => unif P.Stream) fun _ => true
  have := Proof.pr_le_sum tab (pure True) ![((leaky P rule).game (System.predicts _ 1)).run (eliminator P rule m solve xs x' rnd) (),
    keygen P >>= fun k => deficient xs k.1] fun g => ?_
  · rw [pr_one tab fun _ => rfl, Fin.sum_univ_two] at this
    exact sub_le_iff_le_add.2 this
  rw [Fin.sum_univ_two]
  refine le_trans (PMF.coe_le_one _ _) ?_
  show 1 ≤ fixed g (Code.run _ _ _) True + fixed g (_ >>= _) True
  rw [one_run]
  simp only [keygen, LawfulMonad.bind_assoc, pure_bind, Hop.fixed_bind g (sample _), Hop.fixed_bind g (expandSeed _ _)]
  refine one_le_bind _ fun seed => one_le_bind _ fun k => ?_
  obtain ⟨l, e, hl⟩ := eval_requests (rule := rule) g (fun w => (w ⟨0, m⟩ : ZMod P.Q)) (fun _ => k.pk) k rnd xs []
  have nd (pk) : NoDraw (each n fun i => (fun s => row P (inputVec P s)) <$> hash P pk (xs i) 0 []) := noDraw_each fun _ _ => trivial
  have na (pk) : NoDraw (eliminator P rule m solve xs x' rnd pk) := noDraw_bind (noDraw_each fun _ => by exact fun _ => trivial)
    fun _ => noDraw_via (noDraw_bind (nd _) fun _ => by exact fun _ _ => trivial) fun _ _ => trivial
  rw [fixed_eval g (p := deficient ..) (noDraw_map _ (nd _)), fixed_eval g (noDraw_bind (noDraw_serve (na _) noDraw_host _) fun _ => by
    exact UniqueProof.noDraw_anyOf fun _ => noDraw_map _ (noDraw_map _ (evaluate_noDraw _ _ _)))]
  let M : Matrix (Fin n) _ _ := of fun i => row P (inputVec P (g (hashIn P k.pk (xs i) 0 [])))
  by_cases d : ∃ d, d ≠ 0 ∧ M *ᵥ d = 0
  · refine le_add_left ((PMF.pure_apply_self True).symm.trans (congrArg (PMF.pure · True) (eq_true ?_).symm)).le
    simp only [deficient, eval_map, eval_each]; exact d
  refine le_add_right ((PMF.pure_apply_self True).symm.trans (congrArg (PMF.pure · True) (eq_true ?_).symm)).le
  have sys : M *ᵥ unknowns k.S.k = fun i => (eval g (scalars P k (xs i)) ⟨0, m⟩ : ZMod P.Q) := funext fun i => (first_eq m ..).symm
  have same : solve M (fun i => (eval g (scalars P k (xs i)) ⟨0, m⟩ : ZMod P.Q)) = unknowns k.S.k :=
    sub_eq_zero.1 (by_contra fun z => d ⟨_, z, by rw [mulVec_sub, hs _ _ ⟨_, sys⟩, sys, sub_self]⟩)
  simp only [eliminator, serve_seq, eval_bind, e, serve_left, eval_map, eval_each]
  refine .inl ⟨⟨?_, fun r h => ?_⟩, ?_⟩
  · have f (a) (h : a ∈ System.acts l) : ∃ i b, a = (.prove 0 (xs i) rnd, b) := by
      obtain ⟨c, hc, h⟩ := List.mem_filterMap.1 h
      obtain ⟨i, r, rfl⟩ := (hl c hc).resolve_left List.not_mem_nil
      exact ⟨i, _, (Option.some.inj h).symm⟩
    rintro ⟨l', s, ⟨l'', h, -⟩ | ⟨y, b, h, rfl | ⟨⟨⟩⟩⟩⟩
    · obtain ⟨_, _, h⟩ := f _ ((h.trans s).subset List.mem_cons_self); cases h
    · obtain ⟨i, _, h⟩ := f _ (s.subset h); cases h; exact ne i rfl
  · obtain ⟨_, _, h⟩ := (hl _ h).resolve_left List.not_mem_nil; cases h
  · refine congrArg (fun w => some (eval g (out P k.pk x' w))) (dot_congr _ (.trans same.symm (funext fun j => ?_)))
    exact ((Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)).symm
theorem solved (m t) (h : 256 * P.n6 ≤ room P.stream 0 P.Q) : Solved P rule m t := by
  unfold Solved
  intro n solve hs xs x' rnd inj ne U A B μ
  have win : 1 - 1 / 2 ^ t ≤ U.chance (rom P) (U.predicts 1) A :=
    (sub_le_sub_left (deficient_le h inj) 1).trans (eliminator_wins m hs rnd ne)
  have test : 1 - 1 / 2 ^ t - 1 / 2 ^ 256 ≤ U.pseudorandom (rom P) μ B := by
    have := (Proof.hiddenIsUnpredictable _ _ U 1).1 μ (1 / 2 ^ 256) (rom P) A (by positivity) fun e y => by
      rw [show μ e y = _ from PMF.uniformOfFintype_apply (α := Fin 32 → Fin 256) y]; simp; norm_num
    linarith
  have c (o : Bytes ⊕ U.Ask → Bool) (a b : ℕ) (ha : ∀ c, (o (.inr c)).toNat ≤ a) (hb : ∀ c, (o (.inl c)).toNat ≤ b) (pk) :
      Law.Calls o (A pk) (n * a + b * (n * 1 + 2)) :=
    (Prog.Calls.bind (.each fun _ => by exact ⟨ha _, fun _ => trivial⟩) fun _ => .via (o := fun _ => true)
      (fun _ => by exact ⟨by simpa using hb _, fun _ => trivial⟩) (.bind (.each fun _ => by exact ⟨le_rfl, fun _ => trivial⟩)
        fun _ => by exact ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩)).law
  have r := (Proof.hiddenIsUnpredictable _ _ U 1).2.1
  exact ⟨fun pk => by simpa using c _ 0 1 (fun _ => le_rfl) (fun _ => le_rfl) pk, fun pk => by simpa using c _ 1 0 (fun _ => le_rfl) (fun _ => le_rfl) pk,
    win, r _ A _ (fun _ _ => rfl) fun pk => by simpa using c _ 0 1 (fun _ => le_rfl) (fun _ => le_rfl) pk,
    r _ A _ (fun _ _ => rfl) fun pk => by simpa using c _ 1 0 (fun _ => le_rfl) (fun _ => le_rfl) pk, test, fun M => test.trans ((le_abs_self _).trans ((Proof.deltaHides _ _ U μ).1 M _ _))⟩
theorem scalarsLeak : ScalarsLeak := by
  refine ⟨fun _ _ => solved, ⟨⟨rfl, by decide, fun _ => solved _ _ (by decide +kernel)⟩, ⟨rfl, by decide, fun _ => solved _ _ (by decide +kernel)⟩,
    ⟨rfl, by decide, fun _ => solved _ _ (by decide +kernel)⟩, rfl, by decide, fun _ => solved _ _ (by decide +kernel)⟩,
    fun P n => ⟨fun M v => epsilon (M *ᵥ · = v), fun _ _ => epsilon_spec⟩,
    fun n h => ⟨fun i => ⟨.replicate i 0, by simp; omega⟩, ⟨.replicate n 0, by simpa⟩, fun i j e => ?_, fun i e => ?_⟩, fun _ _ _ _ => rfl⟩
  all_goals have := congrArg (·.1.length) e; simp at this; omega

theorem leaves_verdicts {E : Verdict P → Prop} {f : ℕ → Prog Q R (Verdict P)} (h : ∀ a, Leaves E (f a)) (l : List ℕ) :
    Leaves (fun r => ∀ v ∈ r.2, E v) (untilBody f l) := by
  induction l with
  | nil => exact nofun
  | cons a l ih =>
    refine Live.bind_iff.2 (Live.imp (h a) fun v e => ?_)
    split_ifs
    exacts [List.forall_mem_singleton.2 e, Live.bind_iff.2 (Live.imp ih fun r h => List.forall_mem_cons.2 ⟨e, h⟩)]
theorem hasFields : Fields P rule := by
  refine ⟨fun _ _ _ => rfl, fun g k x rnd => ?_⟩
  unfold prove
  generalize List.range 4096 = l
  show ∀ r ∈ (fixed g (match claimOf P (dot P (inputVec P (g (hashIn P k.pk x 0 []))) k.S.k) with | none => _ | some c => _)).support, _
  cases claimOf P (dot P (inputVec P (g (hashIn P k.pk x 0 []))) k.S.k) with
  | none => exact mem_fixed nofun
  | some c => exact mem_fixed (Live.bind_iff.2 (Live.imp (leaves_verdicts (E := fun v => ∃ e, v = judge k.K k.K7 _ c e)
      (fun _ => by exact fun _ _ => ⟨_, rfl⟩) l)
      fun r h v m => ⟨c, rfl, h v m⟩))
theorem fixed_silent {α : Type} (g g') {p : Prog Q R α} (h : Avoids (fun _ => True) p) : fixed g p = fixed g' p := by
  induction p with
  | ret => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b (h b))
  | ask => exact (h.1 trivial).elim
theorem simProve_blind (g g' : (x : Q) → R x) {H claim} {k : Public P} {x rnd s b c}
    (hb : fixed g (H (hashIn P k.pk x 0 [])) = .pure b ∧ fixed g' (H (hashIn P k.pk x 0 [])) = .pure b)
    (hc : fixed g (claim x) = .pure c ∧ fixed g' (claim x) = .pure c) : fixed g (simProve H claim k x rnd s) = fixed g' (simProve H claim k x rnd s) := by
  unfold simProve
  generalize List.range 4096 = l
  split; · rfl
  simp only [Hop.fixed_bind _ (H _), Hop.fixed_bind _ (claim _), hb, hc, PMF.pure_bind]
  refine fixed_silent _ _ ?_
  split; · trivial
  refine .bind ?_ fun r => .bind ?_ fun _ => trivial
  · induction l with
    | nil => trivial
    | cons a l ih => exact fun _ => by show Avoids _ (ite ..); split_ifs; exacts [trivial, ih.map _]
  · generalize s.1 = n
    induction r.2 generalizing n with
    | nil => trivial
    | cons v l ih => exact .bind (by cases v; exacts [trivial, trivial, trivial, fun _ => trivial]) ih
theorem blind [NeZero P.q] : Blind P rule := by
  unfold Blind
  intro μ G g g' x rnd s w w' h c
  let M := simulator P rule; let l := (.prove 0 x rnd, true) :: s.2
  have run (g : (z : Bytes ⊕ G.Z) → Two (fun _ => P.Stream) G.V z) : fixed g (G.host (.inr (.act (.prove 0 x rnd))) s) =
      (fixed (fun z => eval g (M.under l (call z))) (M.act (.prove 0 x rnd) true s.1)).map fun r => (r.1, r.2, l) := by
    refine (Hop.fixed_bind g (M.under l (M.act (.prove 0 x rnd) true s.1)) _).trans (congrArg (PMF.bind · _) ?_)
    refine (Proof.fixed_via g ?_ _).trans (congrArg (fixed · _) (funext ?_)) <;> rintro ((_ | _) | _)
    exacts [fun _ => trivial, fun _ => trivial, by dsimp only; split_ifs; exacts [fun _ => trivial, trivial], rfl, rfl,
      congrArg _ (bind_pure (m := Prog _ _) _).symm]
  rw [run, run]
  exact congrArg _ ((Hop.fixed_map ..).trans ((congrArg _ (simProve_blind _ _ ⟨by rfl, by exact congrArg PMF.pure (h _).symm⟩
    ⟨by rfl, by exact congrArg PMF.pure c.symm⟩)).trans (Hop.fixed_map ..).symm))
theorem coarse (h : P.places P.longest + 2 ≤ P.logQ) : Coarse P := fun w w' e => by
  refine congrArg (List.find? _) (List.map_congr_left fun n m => congrArg (pack _) (congrArg List.ofFn (funext fun i => ?_)))
  have : P.places n ≤ P.places P.longest := Nat.div_le_div_right (by have := List.mem_range'_1.1 m; omega)
  rw [Params.unit, Params.Q, Nat.pow_div (by omega) two_pos, show P.logQ - P.places n = 2 + (P.logQ - P.places n - 2) by omega, pow_add]
  push_cast
  rw [← Int.ediv_ediv_of_nonneg (by norm_num), ← Int.ediv_ediv_of_nonneg (x := w' i) (by norm_num), e]
theorem onlyClaim : OnlyClaim := ⟨fun _ _ => hasFields, fun _ _ _ => blind,
  coarse (by decide), coarse (by decide), coarse (by decide), coarse (by decide)⟩
end Vrf.Lattice.Witness
