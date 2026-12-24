import WhiteBox.Cipher.Time
import WhiteBox.Separation.Break.Candidates
import WhiteBox.Separation.Machines

/-!
# Generators that have a name

The paper hands its helper the circuits in `W`. Our generators evaluate `W` with machines, so the helper is handed `W` and a
number that names the parameters and these machines. There are only countably many choices for them.
-/

noncomputable section
namespace WhiteBox.Break
open Complexity Cryptography Separation Shared

/-- The bound on the total length of a machine's queries. -/
def budget (degree t : ℕ) : ℕ := t + (t ^ degree + degree)

/-- A design consists of parameters, lengths, four oracle machines, and a polynomial that bounds all of them. -/
structure Design where
  p : ℕ → Params
  (r₀ r₁ length : ℕ → ℕ)
  (pub round inverse program : Machine)
  degree : ℕ
  params : Params.IsEfficient p
  sizes : PolyTime fun t => (r₀ t, r₁ t, length t)
  fits : ∀ t, Fits (p t) (Str (r₀ t) × Key (p t) × Str (r₁ t)) (budget degree t)
  cheap : ∀ t, pub.Within (Str (r₀ t) × Key (p t) × Str (r₁ t)) (Str (length t)) (budget degree t) t ∧
    round.Within (Str (length t) × Fin ((p t).L + 1) × Block (p t)) (Block (p t)) (budget degree t) t ∧
    inverse.Within (Str (length t) × Fin ((p t).L + 1) × Block (p t)) (Block (p t)) (budget degree t) t ∧
    program.Within (Str (length t) × Block (p t)) (Block (p t)) (budget degree t) t

abbrev Design.Coins (D : Design) (t : ℕ) : Type := Str (D.r₀ t) × Key (D.p t) × Str (D.r₁ t)

/-- Its machines, as decision trees. -/
def Design.generator (D : Design) (t : ℕ) :
    OracleGenerator (D.p t) (D.Coins t) (Str (D.length t)) (Query BitString) BitString where
  pub ρ := D.pub.algorithm t ρ
  described W :=
    { round ℓ y := D.round.algorithm t (W, ℓ, y)
      inverse ℓ x := D.inverse.algorithm t (W, ℓ, x)
      program v := D.program.algorithm t (W, v) }

/-! ## There are countably many designs -/

/-- At the security parameter `t`, the machine `M` performs the operations of `p`. -/
def Performs (M : TuringMachine) (t : ℕ) (p : Params) : Prop :=
  ∀ ℓ x y, ∃ T, M.Outputs (encode (t, ℓ, x, y)) (encode ((p.op ℓ).combine x y, (p.op ℓ).undo x y, (p.op ℓ).solve x y)) T

theorem Performs.params_eq {M : TuringMachine} {t : ℕ} {p q : Params} (hp : Performs M t p) (hq : Performs M t q)
    (sizes : (p.n, p.L, 2 ^ p.a, p.b, p.n') = (q.n, q.L, 2 ^ q.a, q.b, q.n')) : p = q := by
  obtain ⟨n, L, a, b, n', op, _, _⟩ := p
  obtain ⟨_, _, _, _, _, op', _, _⟩ := q
  simp only [Prod.mk.injEq, Nat.pow_right_inj Nat.one_lt_two] at sizes
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := sizes
  obtain rfl : op = op' := funext fun ℓ => by
    have same (x y) := encode_injective ((hp ℓ x y).choose_spec.unique (hq ℓ x y).choose_spec)
    simp only [Prod.mk.injEq, forall_and, ← funext_iff] at same
    exact (Operation.mk.injEq ..).mpr same
  rfl

/-- Efficient parameters are determined by their sizes and by a machine for their operations. -/
instance : Countable {p : ℕ → Params // Params.IsEfficient p} := by
  have (p : {p // Params.IsEfficient p}) : ∃ M, ∀ t, Performs M t (p.1 t) :=
    p.2.op.imp fun _ ⟨_, outputs⟩ t ℓ x y => ⟨_, outputs ⟨t, ℓ, x, y⟩⟩
  choose M performs using this
  refine Function.Injective.countable (f := fun p => (M p, Subtype.mk _ p.2.sizes)) fun p q same => ?_
  obtain ⟨machine, sizes⟩ := Prod.mk.inj same
  exact Subtype.ext (funext fun t => (performs p t).params_eq (machine ▸ performs q t) congr($sizes.1 t))

instance : Countable Design := by
  refine Function.Injective.countable (f := fun D : Design =>
    (Subtype.mk _ D.params, Subtype.mk _ D.sizes, D.pub, D.round, D.inverse, D.program, D.degree)) ?_
  rintro ⟨⟩ ⟨⟩ same
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at same
  obtain ⟨rfl, lengths, rfl, rfl, rfl, rfl, rfl⟩ := same
  replace lengths := congrFun lengths
  simp only [Prod.mk.injEq, forall_and, ← funext_iff] at lengths
  obtain ⟨rfl, rfl, rfl⟩ := lengths
  rfl

/-- A design is written as its number. Any numbering will do, since Eve has the number of her one design built in. -/
instance : Coded Design := .comap _ (exists_injective_nat Design).choose_spec

/-! ## Every efficient generator has a design -/

theorem exists_card_le {X : ℕ → Type} [∀ t, Coded (X t)] (short : Bounded enc X) :
    ∃ n, PolyBounded n ∧ ∀ t, Nat.card (X t) ≤ 2 ^ n t := by
  obtain ⟨b, hb, le⟩ := short
  refine ⟨fun t => 2 * b t, (PolyBounded.const 2).mul (polyBounded_of_pbound hb), fun t => ?_⟩
  have length (x : X t) : (encode x).length ≤ b t := (codeLength_eq x).trans_le (le t x)
  refine (Nat.card_le_card_of_injective (fun (x : X t) (i : Fin (b t)) => (encode x)[i.val]?) fun x y same => ?_).trans ?_
  · refine encode_injective (List.ext_getElem? fun i => ?_)
    rcases lt_or_ge i (b t) with lt | ge
    · exact congrFun same ⟨i, lt⟩
    · rw [List.getElem?_eq_none ((length x).trans ge), List.getElem?_eq_none ((length y).trans ge)]
  · rw [Nat.card_fun, Nat.card_fin, pow_mul]
    exact Nat.pow_le_pow_left (by simp) _

theorem exists_fits {p : ℕ → Params} {G : ∀ t, Generator (p t)} {π : Power} (h : PGenerator enc G π) :
    ∃ n, PolyBounded n ∧ ∀ t, Fits (p t) (G t).Coins (n t) := by
  obtain ⟨a, ha, coins⟩ := exists_card_le (X := fun t => (G t).Coins) (by ptime)
  obtain ⟨b, hb, probes⟩ := exists_card_le (X := fun t => Probe (p t)) (by ptime)
  obtain ⟨c, hc, keys⟩ := exists_card_le (X := fun t => Key (p t) × Target (p t)) (by ptime)
  have hL := polyBounded_of_pbound h.params.L.pbound
  refine ⟨fun t => (p t).L + 2 + a t + b t + c t, by fun_prop, fun t => ?_⟩
  beta_reduce
  refine ⟨by omega, (coins t).trans ?_, (probes t).trans ?_, (keys t).trans ?_⟩ <;>
    exact Nat.pow_le_pow_right two_pos (by omega)

/-- With the oracle `O`, the algorithms of `M` compute the maps of `G`. -/
structure OracleGenerator.Computes {p : Params} {Q R : Type} (G : Generator p)
    (M : OracleGenerator p G.Coins (Str G.length) Q R) (O : Q → R) : Prop where
  pub : ∀ ρ, (M.pub ρ).run O = G.pub ρ
  rounds : ∀ W, (M.described W).rounds O = G.round W
  inverses : ∀ W, (M.described W).inverses O = G.inverse W
  program : ∀ W v, ((M.described W).program v).run O = G.program W v

/-- The budget of the design may be any large enough polynomial. -/
theorem exists_design {Γ : ObfuscationOracle} {B : Oracle} {p : ℕ → Params} {G : ∀ t, Generator (p t)}
    (h : Generator.IsEfficient (.oracles Γ.oracle B) G) {m : ℕ → ℕ} (hm : PolyBounded m) :
    ∃ pub round inverse program degree fits cheap, ∀ t, m t ≤ budget degree t ∧
      (Design.generator ⟨p, _, _, _, pub, round, inverse, program, degree, h.params, h.sizes, fits, cheap⟩ t).Computes
        (G t) Γ.ask := by
  have hG := h.hostile
  obtain ⟨n, hn, fits⟩ := exists_fits hG
  obtain ⟨pub, a, ha, wa, hpub⟩ := exists_machine h.pub
  obtain ⟨round, b, hb, wb, hround⟩ := exists_machine h.round
  obtain ⟨inverse, c, hc, wc, hinverse⟩ := exists_machine h.inverse
  obtain ⟨program, d, hd, wd, hprogram⟩ := exists_machine h.program
  obtain ⟨degree, large⟩ : PolyBounded fun t => m t + n t + a t + b t + c t + d t := by fun_prop
  replace large (t : ℕ) : m t + n t + a t + b t + c t + d t ≤ budget degree t := (large t).trans (Nat.le_add_left ..)
  refine ⟨pub, round, inverse, program, degree, fun t => ?_, fun t => ?_, fun t => ?_⟩ <;> have := large t
  · exact (fits t).mono (by omega)
  · exact ⟨wa t _ (by omega), wb t _ (by omega), wc t _ (by omega), wd t _ (by omega)⟩
  · exact ⟨by omega, hpub t, fun W => funext₂ fun ℓ y => hround t (W, ℓ, y),
      fun W => funext₂ fun ℓ x => hinverse t (W, ℓ, x), fun W v => hprogram t (W, v)⟩

end WhiteBox.Break
