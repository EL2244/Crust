import CommitFirst.HonestProverProgram
import CommitFirst.CheckerCompleteness
import CommitFirst.AdmittedRowImages
/-! Completeness on records with G random: an honest prover, its calls, the chance that it gives up; the step is not void. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4)
open TerminalVerifier.FieldLiftQuotients (nall)
open SampledLists SampledLists.BuiltInstances UniformProbability LayoutChecks Fold Polynomial
attribute [local irreducible] Pr rk tg
variable {α : Type}
def mk (lane id w : ℕ) (col : ℕ → Ln) : ℕ → ℕ → OP D4
  | 0, y => leaf lane .ret id y w (col y)
  | h + 1, y => (mk lane id w col h (2 * y)).bind fun a => (mk lane id w col h (2 * y + 1)).bind fun b => .ask ⟨tg lane 3 (id + h + 1) y 0, iv, a, b⟩ fun o => .ret o.d
lemma mk_ok (lane id w col) : ∀ h y, (∀ G, (mk lane id w col h y).run G = dgs G lane id w col h y) ∧ (∀ b, Old b (mk lane id w col h y)) ∧
    (mk lane id w col h y).Dep (2 ^ h * (w + 2) - 1)
  | 0, y => ⟨fun G => walk_run _ _ _, fun b => old_walk (fun _ => by exact trivial) _ _ (by
      simp only [colB, List.forall_mem_map, tg_sq, rk_tg]; intro _ _; split_ifs <;> omega), dep_le (dep_walk (b := 0) (fun _ => by exact trivial) _ _) (by simp [colB]; omega)⟩
  | h + 1, y => have a := mk_ok lane id w col h
    ⟨fun G => by rw [mk, run_bind, run_bind, (a _).1, (a _).1]; rfl, fun b => ((a _).2.1 b).bind fun _ => ((a _).2.1 b).bind fun _ => by exact ⟨by simp [tg_sq, rk_tg], fun _ => trivial⟩,
      dep_le (dep_bind (fun _ => dep_bind (b := 1) (fun _ => by exact ⟨one_pos, fun _ => trivial⟩) (a _).2.2) (a _).2.2) (by
        have : 0 < 2 ^ h * (w + 2) := by positivity
        rw [pow_succ, mul_right_comm]; omega)⟩
def allP [Inhabited α] (f : ℕ → OP α) : ℕ → OP (ℕ → α)
  | 0 => .ret default
  | n + 1 => (allP f n).bind fun g => (f n).bind fun a => .ret (Function.update g n a)
lemma all_ok [Inhabited α] (f : ℕ → OP α) : ∀ n, (∀ G, ∀ i < n, (allP f n).run G i = (f i).run G) ∧ (∀ b, (∀ i, Old b (f i)) → Old b (allP f n)) ∧
    ∀ d, (∀ i < n, (f i).Dep d) → (allP f n).Dep (n * d)
  | 0 => ⟨nofun, fun _ _ => trivial, fun _ _ => trivial⟩
  | n + 1 => have a := all_ok f n
    ⟨fun G i l => by
      rw [allP, run_bind, run_bind, OP.run, Function.update_apply]
      split; exacts [by rw [‹i = n›], a.1 G i (by omega)], fun b h => (a.2.1 b h).bind fun _ => (h n).bind fun _ => by exact trivial,
      fun d h => dep_le (dep_bind (fun _ => dep_bind (b := 0) (fun _ => by exact trivial) (h n (by omega))) (a.2.2 d fun i l => h i (by omega))) (by rw [add_mul]; omega)⟩
lemma dep_chain {β lane} {k : _ → OP β} {b} (g : ∀ a, (k a).Dep b) : ∀ (l : List (Rs × Ln × ℕ)) s st a, (chain lane k l s st a).Dep (((l.map (·.1)).map fun r => 2 * r.k + (2 + 3 * ((r.n + 9) / 10))).sum + b)
  | [], _, _, _ => dep_le (g _) (by omega)
  | x :: l, _, _, _ => dep_le (dep_walk (fun o => by
      split; exacts [dep_sqz (fun _ => dep_chain g l _ _ _) _ _, dep_le (g _) (by omega)]) _ _) (by simp [Rs.blks, Rs.tags]; omega)
lemma dep_climb {β lane} {k : _ → OP β} {b id x} (g : ∀ a, (k a).Dep b) : ∀ l h a, (climb lane k id x l h a).Dep (l.length + b)
  | [], _, _ => dep_le (g _) (by omega)
  | _ :: l, _, _ => ⟨by simp, fun _ => dep_le (dep_climb g l _ _) (by simp)⟩
lemma dep_opens {β lane} {f : Bool → β} {d} : ∀ l : List Opn, (∀ o ∈ l, o.w + o.path.length < d) → (opens lane (fun b => .ret (f b)) l).Dep (l.length * d)
  | [], _ => trivial
  | o :: l, h => dep_le (dep_walk (fun _ => dep_climb (b := l.length * d) (fun _ => by
      split; exacts [dep_opens l fun o m => h o (.tail _ m), trivial]) _ _ _) _ _) (by have := h o (.head _); simp [colB, add_mul]; omega)
lemma opens_ok {β G lane} (k : Bool → OP β) : ∀ l : List Opn, (∀ o ∈ l, ∃ col d, o.col = col o.x ∧ o.top = dgs G lane o.id o.w col d (o.x >>> d) ∧
    o.path = (List.range' 0 d).map fun h => dgs G lane o.id o.w col h (o.x >>> h ^^^ 1)) → (opens lane k l).run G = (k true).run G
  | [], _ => rfl
  | o :: l, h => by
    obtain ⟨col, d, a, b, c⟩ := h o (.head _)
    rw [opens, leaf, walk_run, a, b, c]
    exact (climb_dg G lane _ _ col _ _ d 0).trans (by rw [Nat.zero_add, if_pos rfl, opens_ok k l fun o m => h o (.tail _ m)])
lemma Pr_not {Ω : Type} [Fintype Ω] [Nonempty Ω] (p : Ω → Prop) : Pr (fun x => ¬ p x) = 1 - Pr p := by
  classical
  rw [eq_sub_iff_add_eq, Pr_eq_Ex, Pr_eq_Ex, ← Ex_add, show (fun _ => _) = fun _ : Ω => (1 : ℚ) from funext fun x => by by_cases h : p x <;> simp [h]]; simp [Ex]
lemma pr_A (n) : Pr (fun x : Fin n → F => ¬ ∀ j, x j ∈ Aset F) ≤ n / 2 ^ 64 := by
  refine (PinProtocolCounts.union Finset.univ (fun j (x : Fin n → F) => x j ∉ Aset F) (fun _ => 1 / 2 ^ 64) (fun j _ => (Bal.one j (· ∉ Aset F)).trans ?_) _ fun x h => by simpa using h).trans (by simp [div_eq_mul_inv])
  have : ((2 ^ 128 - 2 ^ 64 : ℕ) : ℚ) ≤ (Aset F).card := Nat.cast_le.2 (A_card rk32 rk4)
  rw [Pr_not, Pr, cardF, show @Finset.filter _ (· ∈ Aset F) (fun _ => Classical.propDecidable _) .univ = Aset F by ext; simp]
  generalize ((Aset F).card : ℚ) = a at *
  norm_num at this ⊢; linarith
lemma pr_pos {q n} (hq : q ≤ 28) (hn : n ≤ 32) {a} (h : a ≤ 2 ^ n) : Pr (fun x : Fin (8 + 0) → F => ¬ ∀ u, (dPos q n (.ofFn x) u).1 < a) ≤ 1 - (a / 2 ^ n) ^ q := by
  refine (bal_pos hq hn fun Q => ¬ ∀ u, (Q u).1 < a).trans (le_of_eq ?_)
  rw [Pr_not, Pr_all (O := fun _ => Fin (2 ^ n)) fun _ y => y.1 < a, Finset.prod_const, Pr]
  congr 3
  · exact congrArg _ (Eq.trans (by congr) (Fin.card_filter_val_lt.trans (Nat.min_eq_right h)))
  all_goals simp
lemma pr_unit {b n l} (L : CommitFirst.Lv (ZMod 2) E F (Fin 128) b n l) (ζ : F) : Pr (fun c => ¬ IsUnit (L.el ζ c)) ≤ b / 2 ^ 128 := by
  have := Fintype.ofFinite (Rt L.T ζ)
  have fin := (L.hT.mon' ζ).finite_adjoinRoot
  have i : Function.Involutive fun c : Rt L.T ζ × F => (algebraMap F _ c.2 - c.1, c.2) := fun c => by simp
  rw [Pr_bij (L.el_bij ζ) fun a => ¬ IsUnit a, ← Pr_1 (B := F), ← Pr_bij i.bijective]
  refine (Pr_step (fun _ => False) _ (c := b / 2 ^ 128) (by positivity) fun a _ => ?_).trans (by rw [Pr_false fun _ => id, zero_add])
  refine (Pr_mono fun t h => by_contra fun z => ?_).trans ((Pr_poly (minpoly.ne_zero (.of_finite F a)) ((minpoly.natDegree_le a).trans (le_of_eq (b := b) (by
    rw [(AdjoinRoot.powerBasis' (L.hT.mon' ζ)).finrank]; simp [L.hT.deg])))).trans (by rw [cardF]; norm_num))
  have := spectrum.subset_polynomial_aeval a (minpoly F a) ⟨t, h, rfl⟩
  rw [minpoly.aeval, spectrum.mem_iff, sub_zero] at this
  exact this ((IsUnit.mk0 _ z).map _)
def cei (y : ℚ) : ℕ := y.num.toNat / y.den + 1
lemma le_cei {y : ℚ} : y ≤ cei y := by
  conv_lhs => rw [← Rat.num_div_den y]
  rw [div_le_iff₀ (by exact_mod_cast y.den_pos)]
  exact_mod_cast (Int.self_le_toNat _).trans (Nat.cast_le.2 ((Nat.lt_mul_div_succ _ y.den_pos).le.trans_eq (mul_comm _ _)))
lemma half {y : ℚ} (h : 0 < y) (h1 : y ≤ 1) (k) : (1 - y) ^ (k * cei (1 / y)) ≤ 1 / 2 ^ k := by
  have a := one_add_mul_le_pow (a := y) (by linarith) (cei (1 / y))
  have b := (div_le_iff₀ h).1 (le_cei (y := 1 / y))
  have c : ((1 - y) * (1 + y)) ^ cei (1 / y) ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  have d := pow_nonneg (sub_nonneg.2 h1) (cei (1 / y))
  rw [mul_comm, pow_mul, ← one_div_pow]; rw [mul_pow] at c
  exact pow_le_pow_left₀ d (by nlinarith) k
lemma sumL_le {f g : Rs → ℕ → ℚ} : ∀ l i, (∀ j r, l[j]? = some r → f r (i + j) ≤ g r (i + j)) → sumL f l i ≤ sumL g l i
  | [], _, _ => le_rfl
  | r :: l, i, h => add_le_add (h 0 r rfl) (sumL_le l _ fun j r e => by simpa only [Nat.add_assoc, Nat.add_comm 1] using h (j + 1) r e)
namespace Sh
variable (s : Sh) (k : ℕ)
def isC (i : ℕ) : Bool := i < 2 ∨ i = s.iZ + 1
/-- tree of round i: tag, first top, depth, tops, rows, pins -/
def par (i : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := if i = 0 then (0, 1, s.d, s.mt, s.RD, s.p) else if i = 1 then (256, 0, s.d2, s.mt2, s.rE, s.pE) else (512, 0, s.d2, s.mt2, s.rL, s.pL)
/-- the chance that the prover drops the coins of round i -/
def be (i : ℕ) : ℚ := (8 + s.rounds[i]!.n : ℕ) / 2 ^ 64 + if i = s.iZ then (s.mu / 2 ^ 128 : ℚ) else if i = s.iZ + 2 then 1 - (s.n1 / 2 ^ (s.d + clog s.mt)) ^ s.q else
  if i = s.iP + 4 then 1 - (s.n2 / 2 ^ (s.d2 + clog s.mt2)) ^ s.q2 else 0
def Tn (i : ℕ) : ℕ := if s.isC i then 1 else k * cei (1 / ((1 - s.be i) / 2 ^ s.rounds[i]!.g))
def Dn (i : ℕ) : ℕ := if s.isC i then (s.par i).2.2.2.1 * (2 ^ (s.par i).2.2.1 * (lanes (s.par i).2.2.2.2.1 + 2) - 1) else 0
def wd := lanes (s.RD + s.rE + s.rL) + 2
/-- calls of prover and checker; the chance of giving up -/
def callsP : ℕ := sumL (fun r i => s.Dn i + (2 * r.k + s.Tn k i * (3 + 3 * ((r.n + 9) / 10)))) s.rounds 0 + (s.q + 2 * s.q2) * (s.d * (2 ^ s.d * s.wd)) +
  ((s.rounds.map fun r => 2 * r.k + (2 + 3 * ((r.n + 9) / 10))).sum + (s.q + 2 * s.q2) * (s.wd + s.d))
def del : ℚ := sumL (fun _ i => s.Tn k i * (2 ^ 40 / 2 ^ 256) + if s.isC i then s.be i else 1 / 2 ^ k) s.rounds 0
def hon : Prop := (s.rounds.length = s.iP + 5 ∧ s.d2 ≤ s.d ∧ sumL (fun _ => s.Tn k) s.rounds 0 ≤ 2 ^ 40) ∧ ∀ i < s.iP + 5, let r := s.rounds[i]!; let p := s.par i
  (s.Tn k i ≤ 2 ^ 32 ∧ 0 ≤ s.be i ∧ s.be i < 1) ∧ r.cm = s.isC i ∧ if s.isC i then r.g = 0 ∧ r.w = 4 * (p.2.1 + p.2.2.2.1) ∧ r.n = 2 * p.2.2.2.2.2 else
    (i = s.iZ → r.n = s.p + s.mu) ∧ (i = s.iZ + 2 ∨ i = s.iP + 4 → r.n = 0)
instance : Decidable (s.hon k) := by unfold hon; infer_instance
def cl (i : ℕ) (nm : ℕ → Tm) (x : ℕ) : Ln := let p := s.par i; (tb (nm (p.2.1 + x >>> p.2.2.1)) p.2.2.1 (lanes p.2.2.2.2.1) x).getD #[]
def tr (i : ℕ) (nm : ℕ → Tm) := ByteVerifier.mk s.lane (s.par i).1 (lanes (s.par i).2.2.2.2.1) (s.cl i nm)
noncomputable def cmt (X : D4) (i : ℕ) (nm : ℕ → Tm) : OP Ln := let p := s.par i
  if s.isC i then (allP (s.tr i nm p.2.2.1) p.2.2.2.1).bind fun g => .ret (enc_d4 (fun j => if j < p.2.1 then X else g (j - p.2.1)) (p.2.1 + p.2.2.2.1)).choose else .ret #[]
def keep (i : ℕ) (a : A) : Prop := (∀ j : Fin (8 + s.rounds[i]!.n), a[j.1]! ∈ Aset F) ∧ if i = s.iZ then ∀ f : s.fit = true, IsUnit ((envV f).L1.el a[0]! fun e => a[8 + s.p + e.1]!) else
  if i = s.iZ + 2 then ∀ u, (dPos s.q (s.d + clog s.mt) a u).1 < s.n1 else i = s.iP + 4 → ∀ u, (dPos s.q2 (s.d2 + clog s.mt2) a u).1 < s.n2
def sel (t : Tx) (u : ℕ) : ℕ × ℕ := if u < s.q then (0, x1 s t u) else if u < s.q + s.q2 then (1, x2 s t (u - s.q)) else (s.iZ + 1, x2 s t (u - s.q - s.q2))
end Sh
def trP (a : List Pl') : Tr := (⟨(a.map (·.m)).toArray, (a.map (·.c)).toArray⟩, fun i => a[i]?.elim (fun _ => .leaf) (·.nm))
attribute [local irreducible] alg envV parseF Lv.init verdict
/-- any fitting shape and final test g: what the tests accept for all coins is accepted on a record -/
theorem honest0 {s : Sh} {k} (H : s.hon k) (f : s.fit = true) (ad : (s.q ≤ 28 ∧ s.q2 ≤ 28 ∧ s.d + clog s.mt ≤ 32 ∧ s.d2 + clog s.mt2 ≤ 32) ∧
    (s.rounds.map (·.k)).sum ≤ 4096 ∧ ∀ r ∈ s.rounds, r.ok) (X cid : D4) {g : Tx → Array Ln → ℕ}
    (h : HW s.rounds 0 fun τ => Free s τ.1 → Live s τ ∧ (d4 τ.1.M[0]! 0 = X → ∀ col, Opd s τ col → g τ.1 col = 0)) : ∃ p : OP (Option Rec),
    (p.bind fun R => R.elim (.ret 99) (check s cid g)).Dep (s.callsP k) ∧ Pr (fun G => p.run G = none) ≤ s.del k ∧
    ∀ G R, p.run G = some R → (check s cid g R).run G = 0 ∧ d4 R.M[0]! 0 = X := by
  obtain ⟨⟨hl, hd, hN⟩, H⟩ := H
  have z : 2 < s.iZ ∧ s.iZ + 3 < s.iP := by unfold Sh.iP Sh.iS Sh.iZ; omega
  have gr : ∀ {j r}, s.rounds[j]? = some r → j < s.iP + 5 ∧ s.rounds[j]! = r := fun e => ⟨hl ▸ (List.getElem?_eq_some_iff.1 e).1, by simp [e]⟩
  have nn : ∀ a d, a * 2 ^ d ≤ 2 ^ (d + clog a) := fun a d => by rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ (le_clog a)
  obtain ⟨p, p1, p2, p3⟩ := prover (N := 2 ^ 40) s.lane (s.cmt X) (s.Tn k) s.Dn s.keep s.be (fun i nm b => by
      unfold Sh.cmt Sh.Dn; dsimp only; split; swap; · exact ⟨trivial, trivial⟩
      exact ⟨((all_ok ..).2.1 b fun _ => (mk_ok ..).2.1 b).bind fun _ => by exact trivial, dep_bind (b := 0) (fun _ => by exact trivial) ((all_ok ..).2.2 _ fun _ _ => (mk_ok ..).2.2)⟩)
    _ 0 0 _ h (by omega) (fun j r e => by
      obtain ⟨l, rfl⟩ := gr e
      obtain ⟨a, -, c⟩ := H j l
      refine ⟨ad.2.2 _ (List.mem_of_getElem? e), by simpa using a.1, ?_⟩
      rw [Nat.zero_add]; simp only [Sh.keep, Sh.be, not_and_or]
      refine PinProtocolCounts.Pr_or ((Pr_mono fun x n y => n fun j => by rw [getElem!_pos _ _ (by rw [Array.size_ofFn]; exact j.2), Array.getElem_ofFn]; exact y j).trans (pr_A _)) ?_
      generalize s.rounds[j]! = r at c
      obtain ⟨_, _, _, _, n⟩ := r
      split_ifs with u v w
      · rw [if_neg (by simp [Sh.isC]; omega)] at c; obtain rfl := c.1 u
        exact (Pr_mono fun x n y => n fun _ => y).trans ((bal_z _ _ fun c => ¬ IsUnit ((envV f).L1.el c.1 c.2.2)).trans ((Pr_step (fun _ => False) _ (c := s.mu / 2 ^ 128) (by positivity) fun ζ _ =>
          (Pr_step (fun _ => False) _ (c := s.mu / 2 ^ 128) (by positivity) fun _ _ => pr_unit _ ζ).trans (by rw [Pr_false fun _ => id, zero_add])).trans (by rw [Pr_false fun _ => id, zero_add])))
      · rw [if_neg (by simp [Sh.isC]; omega)] at c; obtain rfl := c.2 (.inl v); exact pr_pos ad.1.1 ad.1.2.2.1 (nn _ _)
      · rw [if_neg (by simp [Sh.isC]; omega)] at c; obtain rfl := c.2 (.inr w); exact (Pr_mono fun x n y => n fun _ => y).trans (pr_pos ad.1.2.1 ad.1.2.2.2 (nn _ _))
      · exact (Pr_false fun _ n => n fun y => absurd y w).le) cid
  refine ⟨p.bind fun o => o.elim (.ret none) fun a => let τ := trP a; let e := s.sel τ.1; let b := a.map fun x => (x.st, x.c)
    (allP (fun u => allP (fun h => s.tr (e u).1 (τ.2 (e u).1) h ((e u).2 >>> h ^^^ 1)) s.d) (s.q + 2 * s.q2)).bind fun w => .ret (some ⟨τ.1.M, (a.map (·.nn)).toArray, b[1]!.1, b[s.iZ + 1]!.1,
      tab (s.q + 2 * s.q2) fun u => s.cl (e u).1 (τ.2 (e u).1) (e u).2, tab (s.q + 2 * s.q2) fun u => (List.range s.d).map (w u)⟩), ?_, ?_, fun G R e => ?_⟩
  · refine dep_bind (fun R => ?_) (dep_bind (fun o => ?_) p1)
    · cases R with
      | none => trivial
      | some R =>
        rw [← msgs_fst s R]
        refine dep_chain (fun a => ?_) _ _ _ _
        cases a; · trivial
        dsimp only; split; swap; · trivial
        refine dep_le (dep_opens (d := s.wd + s.d) _ ?_) (by simp [ops, two_mul])
        simp only [ops, List.forall_mem_append, List.forall_mem_map, dz, List.length_map, List.length_range, Sh.wd, lanes]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intros <;> omega
    · cases o; · trivial
      refine dep_bind (b := 0) (fun _ => by exact trivial) ((all_ok ..).2.2 _ fun u _ => (all_ok ..).2.2 _ fun h l => dep_le (mk_ok ..).2.2
        ((Nat.sub_le ..).trans (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos l.le) ?_)))
      unfold Sh.par Sh.wd lanes; split_ifs <;> dsimp only <;> omega
  · refine (Pr_mono fun G e => ?_).trans ((p2.mono le_rfl hN (sumL_le _ _ fun j r e => ?_)).run)
    · rw [run_bind] at e; cases y : p.run G; · rfl
      rw [y, Option.elim, run_bind] at e; cases e
    · obtain ⟨l, rfl⟩ := gr e
      obtain ⟨a, -, c⟩ := H j l
      rw [Nat.zero_add]; refine add_le_add (le_of_eq (by norm_num)) ?_
      unfold Sh.Tn; split <;> rename_i y
      · rw [if_pos y] at c; rw [c.1]; simp
      · exact half (div_pos (by linarith) (by positivity)) ((div_le_self (by linarith) (one_le_pow₀ one_le_two)).trans (by linarith)) k
  rw [run_bind] at e
  rcases y : p.run G with _ | a <;> rw [y] at e; · cases e
  rw [Option.elim, run_bind] at e
  obtain ⟨q1, q2, q3, q4⟩ := p3 G a y
  simp only [Nat.zero_add] at q3 q4
  have at' : ∀ j x, a[j]? = some x → At (trP a) j x.m x.nm x.c := fun j x u => by simp [At, trP, u]
  have ex : ∀ j < s.iP + 5, ∃ x, a[j]? = some x ∧ s.rounds[j]! = x.r := fun j l =>
    have : j < a.length := by rwa [← hl, ← q1, List.length_map] at l
    ⟨a[j], by simp, by simp [← q1, this]⟩
  have kp : ∀ j < s.iP + 5, s.keep j (trP a).1.C[j]! := fun j l => by obtain ⟨x, u, -⟩ := ex j l; rw [(at' j x u).2.2]; exact (q3 j x u).1
  have cm : ∀ j, s.isC j → (trP a).1.M[j]!.size = s.rounds[j]!.w ∧ s.rounds[j]!.n = 2 * (s.par j).2.2.2.2.2 ∧ (0 < (s.par j).2.1 → d4 (trP a).1.M[j]! (4 * 0) = X) ∧ ∀ y < (s.par j).2.2.2.1,
      d4 (trP a).1.M[j]! (4 * ((s.par j).2.1 + y)) = dgs G s.lane (s.par j).1 (lanes (s.par j).2.2.2.2.1) (s.cl j ((trP a).2 j)) (s.par j).2.2.1 y := fun j c => by
    have l : j < s.iP + 5 := by simp [Sh.isC] at c; omega
    obtain ⟨x, u, v⟩ := ex j l
    obtain ⟨-, h1, h2⟩ := H j l
    have := (q3 j x u).2.2
    rw [if_pos c] at h2
    rw [if_pos (by rw [← v, h1, c]), Sh.cmt, if_pos c, run_bind, OP.run] at this
    rw [(at' j x u).1, (at' j x u).2.1, this, h2.2.1]
    generalize_proofs y
    exact ⟨y.choose_spec.1, h2.2.2, fun o => by rw [y.choose_spec.2 _ (by omega), if_pos o], fun i o => by
      rw [y.choose_spec.2 _ (by omega), if_neg (by omega), Nat.add_sub_cancel_left, (all_ok ..).1 G _ o, Sh.tr, (mk_ok ..).1]⟩
  have c0 := cm 0 (by simp [Sh.isC]); have c1 := cm 1 (by simp [Sh.isC]); have c2 := cm (s.iZ + 1) (by simp [Sh.isC])
  have pz : s.par (s.iZ + 1) = (512, 0, s.d2, s.mt2, s.rL, s.pL) := by rw [Sh.par, if_neg (by omega), if_neg (by omega)]
  rw [pz] at c2; simp only [Sh.par, if_true, one_ne_zero, if_false] at c0 c1 c2
  have iA : ∀ j < s.iP + 5, ∀ i < 8 + s.rounds[j]!.n, deg4 ((trP a).1.c j i) = true := fun j l i o => (deg4_iff _).2 ((kp j l).1 ⟨i, o⟩)
  have nz : ∀ r n, r + n ≤ s.iP → (trP a).1.nz r n = true := fun r n l => nall.2 fun b _ => decide_eq_true fun e => by
    have := iA (r + b) (by omega) 0 (by omega); simp [e, deg4, fq_eq] at this
  have k0 := (kp s.iZ (by omega)).2; have k1 := (kp (s.iZ + 2) (by omega)).2; have k2 := (kp (s.iP + 4) (by omega)).2
  rw [if_pos rfl] at k0; rw [if_neg (by omega), if_pos rfl] at k1; rw [if_neg (by omega), if_neg (by omega)] at k2
  have r1 : ∀ u < s.q, x1 s (trP a).1 u < s.n1 := fun u l => k1 ⟨u, l⟩
  have r2 : ∀ u < s.q2, x2 s (trP a).1 u < s.n2 := fun u l => k2 rfl ⟨u, l⟩
  have sh : ∀ {x d m : ℕ}, x < m * 2 ^ d → x >>> d < m := fun l => by rw [Nat.shiftRight_eq_div_pow]; exact (Nat.div_lt_iff_lt_mul (by positivity)).2 l
  have rg : range s (trP a).1 = true := by simp only [range, Bool.and_eq_true, nall, decide_eq_true_eq]; exact ⟨fun u l => sh (r1 u l), fun u l => sh (r2 u l)⟩
  obtain ⟨⟨l0, l1, l2⟩, fin⟩ := q4 _ at' ⟨by
      rw [frontOk, nz, nz, nz]; rfl
      all_goals simp only [Sh.iP, Sh.iS, Sh.iZ, Sh.iF, Sh.iC, Sh.iU, Sh.iT]; omega, by
      simp only [refuse, Bool.and_eq_true, nall]
      refine ⟨⟨⟨⟨fun j l => iA _ (by omega) _ (by omega), fun j l => ?_⟩, iA _ (by omega) _ (by omega)⟩, iA _ (by omega) _ (by omega)⟩, nz _ _ le_rfl⟩
      unfold pin2 Sh.np at *; split <;> exact iA _ (by omega) _ (by omega), rg, k0⟩
  have s0 : ∀ u < s.q, s.sel (trP a).1 u = (0, x1 s (trP a).1 u) := fun u l => if_pos l
  have s1 : ∀ u < s.q2, s.sel (trP a).1 (s.q + u) = (1, x2 s (trP a).1 u) := fun u l => by rw [Sh.sel, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have s2 : ∀ u, s.sel (trP a).1 (s.q + s.q2 + u) = (s.iZ + 1, x2 s (trP a).1 u) := fun u => by rw [Sh.sel, if_neg (by omega), if_neg (by omega)]; congr 2; omega
  obtain rfl := Option.some.inj e
  refine ⟨?_, c0.2.2.1 one_pos⟩
  rw [check, chain_run, show msgs s _ = a.map fun x => (x.r, x.m, x.nn) from List.ext_getElem? fun j => ?_, q2]
  swap
  · simp only [msgs, ← q1, List.getElem?_mapIdx, List.getElem?_map]
    rcases u : a[j]? with _ | x; · rfl
    obtain ⟨l, v⟩ := gr (j := j) (r := x.r) (by simp [← q1, u])
    have w := q3 j x u
    have : x.m.size = x.r.w := by
      by_cases c : s.isC j
      exacts [by rw [← (at' j x u).1, (cm j c).1, v], (if_neg (by rwa [← v, (H j l).2.1])).mp w.2.2]
    simp only [Option.map_some, (at' j x u).1, ← this]
    congr 3
    · exact Array.ext (by simp [pad]) fun i _ l => by simp [pad, Array.getElem?_eq_getElem l]
    · split; exacts [by have := w.2.1; rw [Sh.Tn, if_pos (show s.isC j from decide_eq_true ‹_›)] at this; omega, by simp [u]]
  simp only [List.reverse_nil, List.nil_append, Option.map_some, List.map_map, Function.comp_def]
  refine Eq.trans (congrArg (OP.run G) (if_pos ⟨trivial, trivial, rg⟩)) ((opens_ok _ (ops s _ (trP a).1) ?_).trans (fin (c0.2.2.1 one_pos) _ ?_))
  · have pt : ∀ u < s.q + 2 * s.q2, ∀ d ≤ s.d, ∀ i x, s.sel (trP a).1 u = (i, x) → dz d ((List.range s.d).map (OP.run G (allP (fun u => allP (fun h => s.tr (s.sel (trP a).1 u).1
        ((trP a).2 (s.sel (trP a).1 u).1) h ((s.sel (trP a).1 u).2 >>> h ^^^ 1)) s.d) (s.q + 2 * s.q2)) u)) = (List.range' 0 d).map fun h =>
        dgs G s.lane (s.par i).1 (lanes (s.par i).2.2.2.2.1) (s.cl i ((trP a).2 i)) h (x >>> h ^^^ 1) := fun u l d o i x e => by
      rw [dz, ← List.range_eq_range', (all_ok ..).1 G u l, e]
      exact List.map_congr_left fun h m => by have : h < s.d := (List.mem_range.1 m).trans_le o; simp [this, (all_ok ..).1 G h this, Sh.tr, (mk_ok ..).1]
    simp only [ops, List.forall_mem_append, List.forall_mem_map, List.mem_range]
    refine ⟨⟨fun u l => ⟨_, s.d, ?_, (congrArg _ (by omega)).trans (c0.2.2.2 _ (sh (r1 u l))), ?_⟩, fun u l => ⟨_, s.d2, ?_, (congrArg _ (by omega)).trans (c1.2.2.2 _ (sh (r2 u l))), ?_⟩⟩,
      fun u l => ⟨_, s.d2, ?_, (congrArg _ (by omega)).trans (c2.2.2.2 _ (sh (r2 u l))), ?_⟩⟩ <;> rw [tab_get _ (by omega)]
    exacts [by rw [s0 u l], pt _ (by omega) _ le_rfl _ _ (s0 u l), by rw [s1 u l], pt _ (by omega) _ hd _ _ (s1 u l), by rw [s2], by rw [pt _ (by omega) _ hd _ _ (s2 u), pz]]
  · have o : ∀ {t : Option Ln} {w}, (∃ c, t = some (pad c w)) → t = some (pad (t.getD #[]) w) := by rintro _ _ ⟨c, rfl⟩; rw [Option.getD_some, pad_pad]
    refine ⟨fun u l => ?_, fun u l => ⟨?_, ?_⟩⟩ <;> rw [tab_get _ (by omega)]
    exacts [by rw [s0 u l]; exact o (l0 _ (r1 u l)), by rw [s1 u l]; exact o (l1 _ (r2 u l)), by rw [s2, Sh.cl, pz]; exact o (l2 _ (r2 u l))]
variable {m : Img} (h : m.Ok) {k} (H : m.s.hon k) (x cel : ℕ → TowerField.K) (hs : ∀ j, cnOf m.l ≤ j / 1024 ∨ m.s.RD ≤ j % 1024 → cel j = 0#64)
  (R : RelF m.b (parseF m.b) (cnOf m.l) (vOf (cnOf m.l) m.lk cel) x) (cid : D4)
include h H hs R
/-- **Completeness on records**: a prover; its calls and the checker's; it gives up with chance ≤ del; what it returns is accepted, for every G -/
theorem honest : ∃ p : OP (Option Rec), (p.bind (chkR m.s cid m.b)).Dep (m.s.callsP k) ∧ Pr (fun G => p.run G = none) ≤ m.s.del k ∧
    ∀ G R, p.run G = some R → (chkR m.s cid m.b (some R)).run G = 0 ∧ d4 R.M[0]! 0 = ⟨⟨x 0⟩, ⟨x 1⟩, ⟨x 2⟩, ⟨x 3⟩⟩ :=
  have a := Img.adm h
  honest0 H a.1.1 ⟨a.2.1, a.2.2.2⟩ _ cid ((alg_complete h x cel hs R).mono fun τ u v => (u v).imp_right fun w e => w fun i l => by
    simp only [d4, D4.mk.injEq] at e
    interval_cases i <;> simp only [e])
/-- **the step is not void**: some G has an accepted record and the extractor's event on the run's log -/
theorem nonvoid (z : m.s.del k + m.s.callsP k * (1 / 2 ^ m.s.lam + 4 * m.s.callsP k / 2 ^ 256) < 1) : ∃ (W : OP ℕ) (G : _) (r : Rec), W.Dep (m.s.callsP k) ∧
    (chkR m.s cid m.b (some r)).run G = 0 ∧ ∃ a ∈ chP G m.s.lane (msgs m.s r) 0 cid, m.Got (fun x v => RelF m.b (parseF m.b) (cnOf m.l) v x) (trOf m.s (W.log G []) r a) := by
  obtain ⟨p, a, b, c⟩ := honest h H x cel hs R cid
  have := PinProtocolCounts.Pr_or b (log_step (Adm := fun _ => True) (img := fun _ => m) (Wit := fun _ x v => RelF m.b (parseF m.b) (cnOf m.l) v x) (fun _ _ => ⟨h, rfl, le_rfl, fun _ _ => id⟩) _ a)
  by_contra n
  refine (this.trans_lt z).not_ge (le_trans (by rw [Pr_not fun _ : In → Out => False, Pr_false fun _ => id, sub_zero]) (Pr_mono fun G (_ : ¬ False) => ?_))
  rcases e : p.run G with _ | r; · exact .inl rfl
  have i := in_bind (log_in (G := G) (p.bind (chkR m.s cid m.b)) [] nofun).2
  rw [e] at i
  exact .inr fun y => n ⟨_, G, r, a, (c G r e).1, y cid r trivial i (c G r e).1⟩
omit h H hs R in
theorem hon_rows : ∀ e ∈ [(fMid, 60, 51), (fFast, 60, 52), (fShort, 28, 21)], e.1.hon e.2.1 ∧ e.1.del e.2.1 ≤ 1 / 2 ^ e.2.2 ∧ e.1.callsP e.2.1 ≤ 2 ^ 39 ∧
    e.1.del e.2.1 + e.1.callsP e.2.1 * (1 / 2 ^ e.1.lam + 4 * e.1.callsP e.2.1 / 2 ^ 256) < 1 := by decide +kernel
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.nonvoid
#print axioms CommitFirst.ByteVerifier.hon_rows
#print axioms CommitFirst.ByteVerifier.honest0
