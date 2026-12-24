import RefutingSat.Hints.Problem
import RefutingSat.Circuits.Bitwise

/-!
# A solver for the hint problem finds a secret from its locks (Lemma 10.14)

Suppose that, without knowing a secret `z`, we can lock any bit so that `z` opens it if `z p = b`, and nobody can open it
otherwise. Choose all hints at random, and lock each under the condition that makes it the active one. The result is a fresh
instance of the hint problem with the secret `z`. We can make as many instances as we like, with any bit of `z` in the first
place, so a solver finds all of `z`.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography

variable {V Text : Type} {M : ℕ}

/-- `lock p b m` hides the bit `m` under the condition `z p = b`. -/
structure AreLocks (lock : V → F2 → F2 → Law Text) (unlock : Text × (V → F2) → F2) (z : V → F2) (ε : ℝ) : Prop where
  opens (p : V) (m : F2) : ((lock p (z p) m).pr fun text => unlock (text, z) ≠ m) ≤ ε
  hides (p : V) (b m : F2) : b ≠ z p → Close ε (lock p b m) (lock p b 0)

/-- A bit of the hints is addressed by a pair, a position in the pair, and a position in the string. -/
abbrev HintBit (M : ℕ) : Type := Fin M × F2 × Fin M

/-- The public data and the hints, from a list of locked bits with their values. -/
def separate (c : HintBit M → Text × F2) : (HintBit M → Text) × (Fin M → F2 → Str M) :=
  (fun k => (c k).1, fun i b j => (c (i, b, j)).2)

/-- Uniform hints with their locks. The secret is spread over `M` bits, of which number `i` is the variable `place i`. -/
def lockedHints (lock : V → F2 → F2 → Law Text) (place : Fin M → V) : Law (HintBit M → Text × F2) :=
  Law.pi fun k => (unif F2).bind fun m => (lock (place k.1) k.2.1 m).map (·, m)

/-- The circuit of the instance opens the locks that its input selects. It finds the variable `a` at `home a`. -/
def openLocks (unlock : Text × (V → F2) → F2) (home : V → Fin M) (p : (HintBit M → Text) × Str M) (i j : Fin M) : F2 :=
  unlock (p.1 (i, p.2 i, j), fun a => p.2 (home a))

theorem AreLocks.mono {lock : V → F2 → F2 → Law Text} {unlock z} {ε δ : ℝ} (h : AreLocks lock unlock z ε) (le : ε ≤ δ) :
    AreLocks lock unlock z δ :=
  ⟨fun p m => (h.opens p m).trans le, fun p b m ne => (h.hides p b m ne).mono le⟩

/-- Locked hints are statistically close to an instance of the hint problem. -/
theorem AreLocks.close {lock : V → F2 → F2 → Law Text} {unlock z ε} (h : AreLocks lock unlock z ε) {place : Fin M → V}
    {home : V → Fin M} (back : ∀ a, place (home a) = a) :
    ∃ data : Law (HintBit M → Text), Close (2 * M ^ 2 * ε) ((lockedHints lock place).map separate)
      (data.bind fun ρ => (hints (openLocks unlock home (ρ, z ∘ place)) (z ∘ place)).map (ρ, ·)) := by
  let text (k : HintBit M) : Law Text :=
    if k.2.1 = z (place k.1) then (unif F2).bind (lock (place k.1) k.2.1) else lock (place k.1) k.2.1 0
  have each (k : HintBit M) : Close ε ((unif F2).bind fun m => (lock (place k.1) k.2.1 m).map (·, m))
      (((text k).prod (unif F2)).map fun q => (q.1, if k.2.1 = z (place k.1) then unlock (q.1, z) else q.2)) := by
    by_cases active : k.2.1 = z (place k.1) <;> simp only [text, active, ite_true, ite_false]
    · rw [← Law.map_map _ Prod.fst fun t => (t, unlock (t, z)), Law.prod_map_fst, Law.bind_map]
      exact .bind _ fun m => (close_map_map _ _ _).mono
        ((Law.pr_mono _ fun t ne e => ne (by rw [e])).trans (h.opens _ m))
    · rw [Law.map_id, ← Law.prod_map_swap, Law.prod, Law.bind_map]
      exact .bind _ fun m => (h.hides _ _ m active).map (·, m)
  refine ⟨Law.pi text, ?_⟩
  have all := ((Close.pi each).map separate).mono (δ := 2 * M ^ 2 * ε) (le_of_eq (by simp; ring_nf; simp))
  rw [Law.pi_map, Law.pi_prod, ← Law.iid, ← unif_fun] at all
  refine (congrArg (Close _ _) (Law.ext' fun φ => ?_)).mp all
  simp only [Law.ex_map, Law.ex_prod, Law.ex_bind, hints_eq, ex_law]
  refine (Law.pi text).ex_congr fun ρ => ?_
  refine (ex_unif_equiv (⟨fun u k => u k.1 k.2.1 k.2.2, fun u i b j => u (i, b, j), fun _ => rfl, fun _ => rfl⟩ :
    (Fin M → F2 → Str M) ≃ (HintBit M → F2)) _).symm.trans (Law.ex_congr _ fun u => congrArg φ ?_)
  refine Prod.ext rfl (funext₂ fun i b => funext fun j => ?_)
  by_cases active : b = z (place i) <;> simp [separate, openLocks, active, back]

theorem hasCirc_openLocks [Bits Text] [Finite V] {unlock : Text × (V → F2) → F2} {s : ℕ} (circ : HasCirc unlock s)
    (home : V → Fin M) : HasCirc (openLocks unlock home) (M * (M * (2 * s + 3))) := by
  have one (k : HintBit M) : HasCirc (fun p : (HintBit M → Text) × Str M => unlock (p.1 k, fun a => p.2 (home a))) s :=
    circ.comp_proj (.prodMk ((IsProj.apply k).comp IsProj.id.fst) (.pi fun _ => (IsProj.apply _).comp IsProj.id.snd))
  refine (HasCirc.pi_const fun i => .pi_const fun j => (HasCirc.ite (((IsProj.apply i).comp IsProj.id.snd).hasCirc (s := 0))
    (one (i, 1, j)) (one (i, 0, j))).congr fun p => ?_).mono (by simp [len_F2, two_mul])
  rcases F2.eq_zero_or_one (p.2 i) with h | h <;> simp [openLocks, h]

/-- **A solver finds the secret,** if the locks can be made from the input `Φ` by a small circuit with coins. -/
theorem exists_finder (d : ℕ) : ∃ d', ∀ {X Text : Type} [Bits X] [Faithful X] [Bits Text] {n N u L : ℕ}
    (lock : X → Fin n → F2 → F2 → Law Text) (unlock : Text × Str n → F2), ¬HintIsHard u L → len X ≤ N → n ≤ N →
    budget N (d + 1) ≤ 2 ^ u → Cheap N d unlock → (∀ p b m, Sampled (Bitwise N d) (lock · p b m)) →
    ∀ p, ∃ find : X → F2, Easy (2 ^ (L + 1 + u)) d' find ∧
      ∀ Φ z, AreLocks (lock Φ) unlock z (1 / 2 ^ (L + 2 * u + 2)) → find Φ = z p := by
  obtain ⟨e, solve⟩ := exists_solver
  refine ⟨d + e + 3 + 6, fun {X Text _ _ _ n N u L} lock unlock solved short few room cheap sampled p => ?_⟩
  have N_lt : N < 2 ^ u := (le_budget (by omega)).trans room
  have M_le : 2 ^ u ≤ 2 ^ (L + 1 + u) := Nat.pow_le_pow_right two_pos (by omega)
  let home (a : Fin n) : Fin (2 ^ u) := ⟨a + 1, by omega⟩
  let place (i : Fin (2 ^ u)) : Fin n := if h : 0 < i.val ∧ i.val ≤ n then ⟨i - 1, by omega⟩ else p
  have back (a) : place (home a) = a := dite_eq_left ⟨a.val.succ_pos, a.2⟩
  have first : place 0 = p := dite_eq_right (by simp)
  obtain ⟨solver, small, wins⟩ := solve u L solved _ (openLocks unlock home) ((hasCirc_openLocks cheap home).mono (by
    have := mul_le_budget (sixteen_le_budget N d) le_rfl
    have := sixteen_le_budget N d
    rw [pow_three]
    gcongr
    omega))
  let run (Φ : X) : Law Prop := solver.bind fun A => (lockedHints (lock Φ) place).map fun c => A (separate c) = 1
  have runs : Sampled (Easy (2 ^ (L + 1 + u)) (d + e + 3)) run := by
    have instances := Sampled.pi fun k : HintBit (2 ^ u) => .coins (P := Bitwise N d) (unif F2) fun m _ =>
      (sampled (place k.1) k.2.1 m).map (g := fun _ t => (t, m)) fun _ h => h.pair (.proj (.const m))
    refine .coins solver fun A hA => instances.map (g := fun _ c => A (separate c) = 1) fun c hc => ?_
    have circ : Cheap (2 ^ (L + 1 + u)) (e + 1) A := (small A hA).mono (add_le_budget
      (le_budget (le_add_right (Nat.pow_le_pow_right two_pos (by omega)))) (budget_mono M_le le_rfl))
    have input : Bitwise N d fun Φ => separate (c Φ) :=
      .pair (.pi fun k => (hc k).fst) (.pi fun i => .pi fun b => .pi fun j => (hc (i, b, j)).snd)
    exact (circ.easy.mono.comp_bitwise fun j => (input j).of_le (budget_mono (by omega) (by omega))).map (· = 1)
  obtain ⟨A, easy, separates⟩ := runs.exists_separator (by omega) (Nat.two_pow_pos _) (1 / 2)
  refine ⟨fun Φ => truth (A Φ), easy.map truth, fun Φ z locks => ?_⟩
  -- On locked hints the solver keeps half of its advantage.
  obtain ⟨data, close⟩ := locks.close back
  have gain : 1 / 2 + 1 / 2 ^ (L + 1) ≤
      solver.ex fun A => (lockedHints (lock Φ) place).pr fun c => A (separate c) = z p := by
    have ideal := data.const_le_ex fun ρ => wins ρ (z ∘ place)
    have loss := solver.ex_mono fun A => close.symm.pr_le (A · = z p)
    simp only [Law.ex_add, Law.ex_const, Law.pr_bind, Law.pr_map] at loss
    rw [data.ex_comm, Function.comp_apply, first] at ideal
    have : 2 * ((2 ^ u : ℕ) : ℝ) ^ 2 * (1 / 2 ^ (L + 2 * u + 2)) + 1 / 2 ^ (L + 1) = 1 / 2 ^ L := by
      push_cast
      field_simp
      ring
    linarith
  have pos : (0 : ℝ) < 1 / 2 ^ (L + 1) := by positivity
  rcases F2.eq_zero_or_one (z p) with h | h <;> rw [h] at gain ⊢
  · simp only [← F2.ne_one_iff, ne_eq, Law.pr_not, Law.ex_sub, Law.ex_const] at gain
    refine truth_eq_zero.2 fun accept => ((separates Φ).2 accept).not_ge ?_
    simp only [run, Law.pr_bind, Law.pr_map, id]
    linarith
  · refine truth_eq_one.2 ((separates Φ).1 (le_trans ?_ gain))
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.le_add_right (L + 1) u)))

end RefutingSat
