import ThreeXors.PublicKeys.PathHiding.ExtendingContexts
import ThreeXors.PublicKeys.PathHiding.SwitchingOneGate
import Foundations.Prob.Beside

/-! # The hybrids along a path

Theorem 14.10(b): the encoding is path hiding if its components are secure and have small circuits (`encoding_hiding`).
At each level of the path, the outer garbling is moved into the public string gate by gate, and is then simulated from
the obfuscated program of the child (`Context.step`). At the leaf, all that is left is the co-path and the output. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 2048

namespace Pke.Path.Pass.System

variable {n u w : ℕ} {St Out KX Om Pc Pd Ω R Text Rho Ξ : Type} [Bits Om] [Bits Pc]
  {S : System n u w St Out KX Om Pc Pd Ω R Text Rho Ξ} [Zero St] [Zero Out] [Zero KX] [Zero R] [AddCommGroup Pc]
  [LinearBits Pc] [Bits St] [Bits Out] [Bits KX] [Bits Pd] [Bits Ω] [Bits R] [Bits Text] [Finite Pc] [Finite Pd]
  [Nonempty Pd] [Finite Ω] [Nonempty Ω] [Finite Rho] [Nonempty Rho] [Finite Ξ] [Nonempty Ξ] {s s₀ t T i : ℕ} {ε η : ℝ}
  {Φ : V n → Text × (Group u w → Pc) → Law (View n u w Om Pc Text)}

/-! ## Changing the coins -/

section Coins
omit [LinearBits Pc] [Bits Pc]

omit [AddCommGroup Pc] [Finite Pc] in
private theorem put_put (e : Group u w → Pc) (l : V u) (v v' : V w → Pc) : put (put e l v) l v' = put e l v' :=
  funext fun g => by by_cases h : g.1 = l <;> simp [put, h]

omit [AddCommGroup Pc] [Finite Pc] in
private theorem put_self (e : Group u w → Pc) (l : V u) : (put e l fun j => e (l, j)) = e :=
  funext fun g => ite_eq_right_iff.2 fun h => by rw [← h]

omit [AddCommGroup Pc] [Finite Pc] in
private theorem put_level (e : Group u w → Pc) (l : V u) (v : V w → Pc) : (fun j => put e l v (l, j)) = v :=
  funext fun j => by simp [put]

/-- The coins held fixed throughout one level, namely the public string, the key of the child on the path,
and the keys of the other child. -/
private abbrev Fixed (n u w : ℕ) (Pc : Type) : Type := (Group u w → Pc) × V n × V n × V n × V n

/-- The coins of a node stay uniform if the three keys of the child `b` are drawn separately, and level `l` of the
public string is drawn as a function `p` of these keys plus a uniform string. -/
private theorem law_split (l : V u) (b : F2) (p : V n → V n → V w → Pc) :
    (law fun q : Fixed n u w Pc × V n × (V w → Pc) × V n × V n × Rho =>
      ((put q.1.1 l (p q.1.2.1 q.2.1 + q.2.2.1), q.2.2.2.2.1,
        fun b' => if b' = b then (q.1.2.1, q.2.1, q.2.2.2.1) else q.1.2.2, q.2.2.2.2.2) :
        (Group u w → Pc) × V n × Kids n × Rho)) = unif _ := by
  refine law_fst_of_bijective (Ω' := V w → Pc) (e := fun q => (_, fun j => q.1.1 (l, j)))
    (Function.bijective_iff_has_inverse.2 ⟨fun ((e, k, τ, ρ), v) => ((put e l v, (τ b).1, τ (b + 1)), (τ b).2.1,
      (fun j => e (l, j)) - p (τ b).1 (τ b).2.1, (τ b).2.2, k, ρ), fun q => ?_, fun ((e, k, τ, ρ), v) => ?_⟩)
  · simp [put_put, put_self, put_level]
  · have kids : (fun b' => if b' = b then τ b else τ (b + 1)) = τ := funext fun b' => by
      split_ifs with h
      · rw [h]
      · rw [F2.add_one_eq_of_ne h]
    simp [put_put, put_self, put_level, kids]

omit [AddCommGroup Pc] in
/-- The coins of the last hybrid of a level, in the order in which `extend` draws them. -/
private theorem law_reorder [Nonempty Pc] :
    (law fun q : Fixed n u w Pc × ((Kids n × Rho) × Ξ) × V n × V n =>
      (((q.1.1, q.1.2.1, q.2.1.1), (q.2.2.2, q.2.2.1), q.1.2.2, q.2.1.2) :
        ((Group u w → Pc) × V n × Kids n × Rho) × (V n × V n) × (V n × V n × V n) × Ξ)) = unif _ :=
  law_bijective (Function.bijective_iff_has_inverse.2
    ⟨fun q => ((q.1.1, q.1.2.1, q.2.2.1), (q.1.2.2, q.2.2.2), q.2.1.2, q.2.1.1), fun _ => rfl, fun _ => rfl⟩)

end Coins

/-! ## A single level -/

variable (S Φ) in
/-- The encoding that `Φ` makes from the public string `e` and a node with a fresh key `k` and the data `D k`. -/
private noncomputable def node (D : KX → Short n u w St Out KX) (e : Group u w → Pc) : Law (View n u w Om Pc Text) :=
  (unif (V n × Rho)).bind fun r => Φ r.1 (S.obf (D (S.whole r.1), 0) r.2, e)

omit [LinearBits Pc] [Bits St] [Bits Out] in
/-- By the security of the obfuscator, the data of a node can be exchanged for others with the same truth table. -/
private theorem Context.exchange (ctx : S.Context Φ i t s η) (secure : S.Secure s₀ ε) (le : s + t ≤ s₀)
    {D D' : KX → Short n u w St Out KX} (h : ∀ k, S.program (D k, 0) = S.program (D' k, 0)) (e : Group u w → Pc) :
    S.node Φ D e ≈[s, ε] S.node Φ D' e := by
  simp only [node, unif_prod, Law.bind_bind, Law.map_bind]
  exact Indist.bind _ fun k => (secure.obf _ _ (h _)).keeps
    ((ctx.keeps k).comp (f := fun y => (y, e)) (IsProj.hasCirc (s := 0) (by fun_prop))) le

omit [Zero St] [Zero KX] [AddCommGroup Pc] [LinearBits Pc] [Finite Pc] [Finite Pd] [Nonempty Pd] [Finite Ω] [Nonempty Ω]
  [Finite Ξ] [Nonempty Ξ] in
/-- A reduction can compute the encoding from one level of the public string. -/
private theorem Context.keeps_level (ctx : S.Context Φ i t s η) (small : S.Small T) (D : KX → Short n u w St Out KX)
    (e : Group u w → Pc) (l : V u) {f : (V w → Pc) → V w → Pc} (hf : IsShift f) :
    Keeps (fun v => S.node Φ D (put e l (f v))) (t + 10 * 2 ^ (u + w) * T ^ 3) := by
  have size : len (V w → Pc) ≤ 10 * 2 ^ (u + w) * T ^ 3 := by
    have := small.lens
    have h1 : 2 ^ w ≤ 10 * 2 ^ (u + w) := (Nat.pow_le_pow_right two_pos (w.le_add_left u)).trans (by omega)
    have h2 : len Pc ≤ T ^ 3 := le_trans (by omega) (Nat.le_self_pow three_ne_zero T)
    simpa using Nat.mul_le_mul h1 h2
  refine Keeps.mix _ fun r => (ctx.keeps r.1).comp (f := fun v => (_, put e l (f v))) ?_
  refine IsProj.comp_circ (g := fun v => (_, put e l v)) ?_ (hf.hasCirc.mono size)
  unfold put
  fun_prop

/-- **One level of the path.** The real node at depth `i` is replaced by a context around its child `b`, which knows
only the state of the other child. -/
theorem Context.step (ctx : S.Context Φ i t s η) (secure : S.Secure s₀ ε) (small : S.Small T)
    (le : s + t + 10 * 2 ^ (u + w) * T ^ 3 ≤ s₀) (lt : i < S.depth) (depth : S.depth < 2 ^ u) (b : F2) (a : St) :
    S.hybrid Φ (bin u i) a ≈[s, 2 ^ w * (2 * (η + (T + 3) * ε) + 5 * ε) + 4 * ε]
      S.hybrid (S.extend Φ (bin u i) b (S.next a (b + 1))) (bin u (i + 1)) (S.next a b) := by
  have level : num (bin u i) = i := num_bin (lt.trans depth)
  have succ : Frame.succ (bin u i) = bin u (i + 1) := by rw [Frame.succ, level]
  have le₀ : s + t ≤ s₀ := by omega
  have le₁ : s + t + 10 * T ^ 3 ≤ s₀ := by
    refine le_trans ?_ le
    gcongr
    exact Nat.le_mul_of_pos_right _ (by positivity)
  -- The seed of the child `b`, the real data of the node, its data with another record for `b`, and the public string
  -- that holds the masked outer garbling.
  let ζ (x : Fixed n u w Pc) (σ : V n) : Seed n u St KX := (bin u (i + 1), S.next a b, S.whole x.2.1, σ)
  let N (x : Fixed n u w Pc) (σ c : V n) (k : KX) : Short n u w St Out KX :=
    S.normal (bin u i) a k fun b' => if b' = b then (x.2.1, σ, c) else x.2.2
  let B (x : Fixed n u w Pc) (χ : Record n u w St KX) (k : KX) : Short n u w St Out KX :=
    body k (bin u i) fun b' => if b' = b then χ else S.record (Frame.succ (bin u i)) (S.next a (b + 1)) x.2.2
  let e (x : Fixed n u w Pc) (σ μ : V n) : Group u w → Pc := put x.1 (bin u i) (S.pieces (ζ x σ) + S.mask μ)
  -- Level `i` of the public string is uniform, so it may be drawn as the outer garbling plus a uniform string.
  have start : S.hybrid Φ (bin u i) a = (unif _).bind fun x => (unif _).bind fun σ => (unif _).bind fun v =>
      (unif _).bind fun c => S.node Φ (N x σ c) (put x.1 (bin u i) (S.pieces (ζ x σ) + v)) := by
    rw [hybrid, ← law_split (bin u i) b fun k' σ => S.pieces (bin u (i + 1), S.next a b, S.whole k', σ), law_bind]
    simp only [node, unif_prod, Law.bind_bind, Law.map_bind]
    rfl
  -- The last hybrid, with its coins in the same order.
  have finish : S.hybrid (S.extend Φ (bin u i) b (S.next a (b + 1))) (bin u (i + 1)) (S.next a b) =
      (unif _).bind fun x => (unif ((Kids n × Rho) × Ξ)).bind fun q => (unif _).bind fun μ => (unif _).bind fun c =>
        S.node Φ (B x (spent (S.whole x.2.1) (S.whole c) μ)) (put x.1 (bin u i) (S.sim q.2
          (S.obf (S.normal (bin u (i + 1)) (S.next a b) (S.whole x.2.1) q.1.1, 0) q.1.2) + S.mask μ)) := by
    have := congrArg (·.bind fun p => S.node Φ (B (p.1.1, p.1.2.1, p.2.2.1) (spent (S.whole p.1.2.1) (S.whole p.2.1.1)
      p.2.1.2)) (put p.1.1 (bin u i) (S.sim p.2.2.2 (S.obf (S.normal (bin u (i + 1)) (S.next a b) (S.whole p.1.2.1)
        p.1.2.2.1, 0) p.1.2.2.2) + S.mask p.2.1.2))) (law_reorder (Ξ := Ξ))
    simp only [law_bind, unif_prod, Law.bind_bind, Law.map_bind] at this
    simp only [hybrid, System.extend, unif_prod, Law.bind_bind, Law.map_bind]
    simp only [node, unif_prod, Law.bind_bind, Law.map_bind] at this ⊢
    exact this.symm
  rw [start, finish]
  refine Indist.bind _ fun x => ?_
  -- First, the uniform string is replaced by a pseudorandom mask.
  have mask (σ) := secure.mask.keeps (s' := s) (Keeps.mix (unif _) fun c =>
    ctx.keeps_level small (N x σ c) x.1 (bin u i) (f := fun v => S.pieces (ζ x σ) + v) (by fun_prop)) (by omega)
  -- Second, the key of the mask enters the record. At the threshold 0 this does not change the truth table.
  have enter (σ μ) : ((unif _).bind fun c => S.node Φ (N x σ c) (e x σ μ)) ≈[s, ε]
      (unif _).bind fun c => S.node Φ (B x (ζ x σ, S.whole c, μ, bin (w + 1) 0)) (e x σ μ) := by
    refine Indist.bind _ fun c => ctx.exchange secure le₀ (fun k => funext fun y => ?_) _
    have zero : num (0 : V (w + 1)) = 0 := by simp [num]
    by_cases h : y.1 = b
    · simp [N, B, ζ, Parts.program, Frame.normal, body, Parts.entry, Parts.hidden, Frame.record, level, lt.ne, succ, h,
        zero, num_bin]
    · simp [N, B, Parts.program, Frame.normal, body, level, lt.ne, h, F2.add_one_eq_of_ne h]
  -- Third, the threshold moves past all gates.
  have pass (σ μ) := Indist.chain
    (H := fun j => (unif _).bind fun c => S.node Φ (B x (ζ x σ, S.whole c, μ, bin (w + 1) j)) (e x σ μ))
    fun j hj => ctx.switch secure small le₁ (lt.trans depth) b _ (ζ x σ) μ x.1 hj
  -- Fourth, the state and the seed of the child are erased, since the truth table no longer depends on them.
  have forget (σ μ) : ((unif _).bind fun c => S.node Φ (B x (ζ x σ, S.whole c, μ, bin (w + 1) (2 ^ w))) (e x σ μ))
      ≈[s, ε] (unif _).bind fun c => S.node Φ (B x (spent (S.whole x.2.1) (S.whole c) μ)) (e x σ μ) := by
    refine Indist.bind _ fun c => ctx.exchange secure le₀ (fun k => funext fun y => ?_) _
    have top : num (bin (w + 1) (2 ^ w)) = 2 ^ w := num_bin (Nat.pow_lt_pow_succ one_lt_two)
    by_cases h : y.1 = b <;> simp [B, ζ, Parts.program, body, spent, Parts.entry, Parts.hidden, h, top, num_lt]
  -- Fifth, the outer garbling is simulated from the obfuscated program of the child.
  have simulate := (secure.outer (bin u (i + 1)) (S.next a b) (S.whole x.2.1)).keeps (s' := s)
    (Keeps.mix (unif _) fun μ => Keeps.mix (unif _) fun c => ctx.keeps_level small
      (B x (spent (S.whole x.2.1) (S.whole c) μ)) x.1 (bin u i) (f := fun v => v + S.mask μ) (by fun_prop)) (by omega)
  refine ((Indist.bind _ fun σ => (mask σ).symm.trans (Indist.bind _ fun μ =>
    ((enter σ μ).trans (pass σ μ)).trans (forget σ μ))).trans simulate).mono le_rfl (le_of_eq ?_)
  push_cast
  ring

/-! ## The full path -/

/-- Under any context, real nodes that agree off a path give indistinguishable encodings. Both sides descend one level
and arrive at the same context, since their siblings agree. At the leaf the two programs have the same truth table. -/
private theorem Context.agree (secure : S.Secure s₀ ε) (small : S.Small T) (depth : S.depth < 2 ^ u) {m : ℕ}
    (z : V m) (ctx : S.Context Φ i t s (i * ((T + 3) * ε))) (rest : i + m = S.depth)
    (le : s + t + m * (10 * 2 ^ (u + w) * T ^ 3) ≤ s₀) {a a' : St} (agree : S.toProgram.AgreeOff a a' z) :
    S.hybrid Φ (bin u i) a ≈[s, 2 * m * (2 ^ w * (2 * S.depth * (T + 3) + 5) * ε + 4 * ε) + ε]
      S.hybrid Φ (bin u i) a' := by
  have pos : 0 ≤ ε := secure.lab.nonneg
  induction m generalizing Φ i t a a' with
  | zero =>
    -- At a leaf, both programs always return the same output.
    have level : num (bin u i) = S.depth := (num_bin (by omega)).trans rest
    have out : S.out a = S.out a' := agree.1
    simp only [hybrid, unif_prod, Law.bind_bind, Law.map_bind]
    refine .mono (ε := ε) (Indist.bind _ fun e => Indist.bind _ fun k => Indist.bind _ fun τ => ?_) le_rfl (by simp)
    refine (secure.obf _ _ (funext fun y => ?_)).keeps
      ((ctx.keeps k).comp (f := fun y => (y, e)) (IsProj.hasCirc (s := 0) (by fun_prop))) (by omega)
    simp [Parts.program, Frame.normal, level, out]
  | succ m ih =>
    obtain ⟨b, z, rfl⟩ : ∃ (b : F2) (z' : V m), z = Fin.cons b z' := ⟨_, _, (Fin.cons_self_tail z).symm⟩
    obtain ⟨value, leaving⟩ := agree
    simp only [Program.value_cons, Program.leaving_cons, Fin.cons_inj] at value leaving
    have lt : i < S.depth := by omega
    have room : 10 * T ^ 3 ≤ 10 * 2 ^ (u + w) * T ^ 3 := by
      gcongr
      exact Nat.le_mul_of_pos_right _ (by positivity)
    rw [Nat.succ_mul] at le
    -- Both sides descend one level, into the same context.
    have down (a) := (ctx.step secure small (by omega) lt depth b a).mono le_rfl
      (δ := 2 ^ w * (2 * S.depth * (T + 3) + 5) * ε + 4 * ε) <| by
        have : (i + 1 : ℝ) ≤ S.depth := by exact_mod_cast lt
        calc _ = 2 ^ w * (2 * (i + 1) * (T + 3) + 5) * ε + 4 * ε := by ring
          _ ≤ _ := by gcongr
    -- Under that context, the two children agree off the rest of the path.
    have ctx' := ctx.extend secure small (by omega) (lt.trans depth) b (S.next a (b + 1))
    rw [← add_one_mul, ← Nat.cast_succ] at ctx'
    have below := ih z ctx' (by omega) (by omega) ⟨value, leaving.2⟩
    refine (((down a).trans below).trans (leaving.1 ▸ down a').symm).mono le_rfl (le_of_eq ?_)
    push_cast
    ring

/-- **The encoding is path hiding,** with a loss that is polynomial in the depth and the number of addresses. -/
theorem encoding_hiding (secure : S.Secure s₀ ε) (small : S.Small T) (depth : S.depth < 2 ^ u)
    (le : s + (S.depth + 2) * (10 * 2 ^ (u + w) * T ^ 3) ≤ s₀) :
    S.encoding.Hiding S.toProgram s (20 * (S.depth + 1) ^ 2 * 2 ^ w * (T + 1) * ε) := by
  intro a a' z agree
  have pos : 0 ≤ ε := secure.lab.nonneg
  have root : bin u 0 = 0 := funext fun _ => by simp [bin, binDigit]
  -- The real encoding is a context for the root. The rest bounds the total advantage.
  have := Context.agree secure small depth z (s := s) (i := 0) (by simpa using context_top small) (Nat.zero_add _)
    (by rw [Nat.add_mul] at le; omega) agree
  rw [root] at this
  refine this.mono le_rfl ?_
  have one : (1 : ℝ) ≤ 2 ^ w := one_le_pow₀ one_le_two
  calc _ = (2 * S.depth * (2 ^ w * (2 * S.depth * (T + 3) + 5) + 4 * 1) + 1) * ε := by ring
    _ ≤ (2 * S.depth * (2 ^ w * (2 * S.depth * (T + 3) + 5) + 4 * 2 ^ w) + 2 ^ w) * ε := by gcongr
    _ = (2 * S.depth * (2 * S.depth * (T + 3) + 9) + 1) * 2 ^ w * ε := by ring
    _ ≤ 20 * (S.depth + 1) ^ 2 * (T + 1) * 2 ^ w * ε := by
      gcongr
      have hd : (0 : ℝ) ≤ S.depth := by positivity
      have hT : (0 : ℝ) ≤ T := by positivity
      nlinarith [mul_nonneg hd hT, mul_nonneg (mul_nonneg hd hd) hT, mul_nonneg hd hd]
    _ = _ := by ring

end Pke.Path.Pass.System
