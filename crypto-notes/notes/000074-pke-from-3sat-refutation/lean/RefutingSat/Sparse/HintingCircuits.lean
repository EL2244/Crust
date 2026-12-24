import RefutingSat.Sparse.LongLabels
import RefutingSat.Forger.Tree
import Shared.Complexity.Circuit.Gates
import PlainMinRank.Definitions.Primitives

/-!
# Hinting circuits (Lemma 11.18, second part)

Up to a constant, every Boolean gate is a product of two affine forms in its inputs. So the circuit of a puzzle can be
written with such gates, and its public data wired into the constant terms of the forms.
-/

noncomputable section
namespace RefutingSat.Sparse
open Complexity Cryptography PlainMinRank

/-- The affine form with the coefficients `p`, at two bits. -/
def affine (p : F2 × F2 × F2) (a b : F2) : F2 := p.1 + p.2.1 * a + p.2.2 * b

theorem exists_factors (op : F2 → F2 → F2) : ∃ p q c, ∀ a b, affine p a b * affine q a b + c = op a b := by
  have table : ∀ t₀ t₁ t₂ t₃ : F2, ∃ p q c, ∀ a b,
      affine p a b * affine q a b + c = if a = 0 then (if b = 0 then t₀ else t₁) else if b = 0 then t₂ else t₃ := by
    decide +kernel
  obtain ⟨p, q, c, h⟩ := table (op 0 0) (op 0 1) (op 1 0) (op 1 1)
  refine ⟨p, q, c, fun a b => (h a b).trans ?_⟩
  rcases F2.eq_zero_or_one a with rfl | rfl <;> rcases F2.eq_zero_or_one b with rfl | rfl <;> rfl

variable {R : Type} [Bits R] {M g k v : ℕ}

/-- The same form, at two forms. -/
def combine (p : F2 × F2 × F2) (φ ψ : Form M v) : Form M v := (affine p φ.1 ψ.1, p.2.1 • φ.2 + p.2.2 • ψ.2)

theorem eval_combine (p : F2 × F2 × F2) (φ ψ : Form M v) (u : Str M) (gates : Str v) :
    (combine p φ ψ).eval u gates = affine p (φ.eval u gates) (ψ.eval u gates) := by
  simp only [combine, Form.eval, affine, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_dotProduct,
    smul_dotProduct, smul_eq_mul]
  ring

/-- A wire of a Boolean circuit, as a form in the secret and the first `v` products. Gate `j` is product `j` plus
`c j`. -/
def wireForm (c : Fin g → F2) (ρ : R) (v : ℕ) : (Idx R ⊕ (_ : Fin M) × Unit) ⊕ F2 ⊕ Fin g → Form M v
  | .inl (.inl i) => (bit i ρ, 0, 0)
  | .inl (.inr i) => (0, Pi.single i.1 1, 0)
  | .inr (.inl b) => (b, 0, 0)
  | .inr (.inr j) => if h : j.val < v then (c j, 0, Pi.single ⟨j, h⟩ 1) else (0, 0, 0)

/-- A circuit with `g` gates becomes one with `g` products, and each coefficient is computed from the public data by one
gate. -/
theorem exists_xorAndCircuit [NeZero M] {labels : R × Str M → Fin M → Str k} (circ : HasCirc labels g) :
    ∃ C : R → XorAndCircuit M g k, LocalCirc C 1 ∧ ∀ ρ u, (C ρ).hidden.eval u ((C ρ).value u) = u 0 ∧
      ∀ i e, ((C ρ).label i e).eval u ((C ρ).value u) = labels (ρ, u) i e := by
  obtain ⟨B, computes⟩ := hasCirc_iff_gates.1 circ
  choose p q c factors using fun j => exists_factors (B.op j)
  let factor (ρ : R) (j : Fin g) (p) : Form M j := combine p (wireForm c ρ j (B.left j)) (wireForm c ρ j (B.right j))
  let C (ρ : R) : XorAndCircuit M g k :=
    ⟨fun j => (factor ρ j (p j), factor ρ j (q j)), (0, Pi.single 0 1, 0), fun i e => wireForm c ρ g (B.out ⟨i, e, ()⟩)⟩
  refine ⟨C, ?_, fun ρ u => ⟨by simp [C, Form.eval, single_dotProduct], fun i e => ?_⟩⟩
  · have proj (v w) : IsProj fun ρ : R => wireForm (M := M) c ρ v w := by
      rcases w with (i | _) | _ | _
      exacts [(IsProj.id.bit i).prodMk (.const _), .const _, .const _, .const _]
    have fixed (v w) : ∃ linear, ∀ ρ : R, (wireForm (M := M) c ρ v w).2 = linear := by
      rcases w with (_ | _) | _ | _ <;> simp only [wireForm] <;> exact ⟨_, fun _ => rfl⟩
    have local_factor (j p) : LocalCirc (factor · j p) 1 := by
      choose linear eq using fixed
      simp only [factor, combine, eq j (B.left j), eq j (B.right j)]
      exact (IsProj.op (affine p) (proj _ _).fst (proj _ _).fst).localCirc.prodMk (IsProj.const _).localCirc
    exact (show LocalCirc (fun ρ => ((C ρ).gate, (C ρ).hidden, (C ρ).label)) 1 from
      .prodMk (.pi fun j => (local_factor j _).prodMk (local_factor j _))
        ((IsProj.const _).prodMk (.pi fun _ => .pi fun _ => proj _ _)).localCirc)
  · have wire (v) (gates : Str v) (right : ∀ (j : Fin g) h, gates ⟨j, h⟩ + c j = B.value (bits (ρ, u)) j)
        (w : Idx (R × Str M) ⊕ F2 ⊕ Fin g) : (wireForm c ρ v w).eval u gates =
          w.elim (bits (ρ, u)) (Sum.elim id fun j => if j.val < v then B.value (bits (ρ, u)) j else 0) := by
      rcases w with (i | i) | b | j
      · exact (by simp [Form.eval] : Form.eval (bit i ρ, 0, 0) u gates = bit i ρ)
      · exact (by simp [Form.eval, single_dotProduct] : Form.eval (0, Pi.single i.1 1, 0) u gates = u i.1)
      · exact (by simp [Form.eval] : Form.eval (b, 0, 0) u gates = b)
      · change Form.eval (dite ..) u gates = ite ..
        split_ifs with h
        · simp [Form.eval, single_dotProduct, ← right j h, add_comm]
        · simp [Form.eval]
    have gate (n) : ∀ j : Fin g, j.val = n → (C ρ).value u j + c j = B.value (bits (ρ, u)) j := by
      induction n using Nat.strong_induction_on with | _ n ih => ?_
      rintro j rfl
      have earlier := wire j (fun i => (C ρ).value u ⟨i, i.2.trans j.2⟩) fun i h => ih i h i rfl
      rw [XorAndCircuit.value, Gates.value_eq, ← factors]
      exact congrArg₂ (· * · + c j) ((eval_combine ..).trans (congrArg₂ _ (earlier _) (earlier _)))
        ((eval_combine ..).trans (congrArg₂ _ (earlier _) (earlier _)))
    refine (wire g _ (fun j _ => gate j j rfl) _).trans (Eq.trans ?_ (congrFun (computes (ρ, u)) ⟨i, e, ()⟩))
    simp only [Fin.is_lt, ite_true]
    rfl

/-- Hard puzzles with labels of `k` bits are a hinting circuit. -/
theorem hasHintingCircuit_of_puzzles [NeZero M] {c L S : ℕ} {ε : ℝ} {labels : R × Str M → Fin M → Str k}
    {μ : F2 → Law (R × Str M)} (circ : HasCirc labels ((M * k) ^ c / 2)) (first : ∀ τ, ∀ p ∈ (μ τ).support, p.2 0 = τ)
    (alike : puzzle labels (μ 0) ≈[2 ^ (L + 2), ε] puzzle labels (μ 1)) (size : S ≤ 2 ^ L) :
    Circuits.classical.HasHintingCircuit c M k S ε := by
  obtain ⟨C, cheap, computes⟩ := exists_xorAndCircuit circ
  refine ⟨fun τ => (μ τ).map fun p => (p.2, C p.1), fun τ u C' mem => ?_, ?_⟩
  · obtain ⟨p, hp, ⟨⟩⟩ := Law.mem_support_map.1 mem
    exact (computes _ _).1.trans (first τ p hp)
  · have := alike.map_local (s' := S) ((cheap.comp_proj IsProj.id.fst).prodMk IsProj.id.snd.localCirc)
      (by rw [pow_add]; have := Nat.two_pow_pos L; omega)
    simp only [puzzle, hints, Law.bind_map, law_map] at this
    simpa only [Circuits.Indist, Law.map_bind, XorAndCircuit.withLabels, (computes _ _).2, ← ite_apply] using this

/-- **Lemma 11.18.** A hard hint problem and a generator give hinting circuits. -/
theorem exists_hintingCircuits : ∃ c ≥ 2, ∀ u w N L S, S ≤ 2 ^ L → 0 < u → (N + 1) * 4 ^ w ≤ 2 ^ u →
    HintIsHard u (L + 4) → HasGenerator (2 ^ u) (2 ^ N) w (L + u + 3) →
      Circuits.classical.HasHintingCircuits c (2 ^ u) N S (1 / 2 ^ L) := by
  obtain ⟨c, puzzles⟩ := exists_hard_puzzles
  refine ⟨c + 7, by omega, fun u w N L S size pos small hard ⟨ι, _, _, G, simple, looks⟩ => ?_⟩
  have two : 2 ≤ 2 ^ u := Nat.le_self_pow pos.ne' 2
  refine ⟨two, fun k long short => ?_⟩
  obtain ⟨r, g, μ, -, circ, first, alike⟩ := puzzles u (L + 2) pos hard
  obtain ⟨seed, looks⟩ := looks k short
  have pad := HasCirc.pi_const fun j : Fin k => (simple N j (j.2.trans_le short)).2.mono small
  refine hasHintingCircuit_of_puzzles (μ := fun τ => withHeaders seed (fun x (j : Fin k) => G j x) g (μ τ))
    ((hasCirc_longLabels circ pad).mono ?_) (fun τ p mem => ?_)
    ((long_puzzles_look_alike (looks.mono (Nat.pow_le_pow_right two_pos (by omega)) le_rfl) alike).mono le_rfl ?_) size
  · simp only [len_fun, len_F2, Fintype.card_fin, mul_one, pow_mul']
    generalize 2 ^ u = M at two ⊢
    have hM : M ≤ M * k := by nlinarith
    have hk : k ≤ M * k := by nlinarith
    rw [mul_comm k M, Nat.le_div_iff_mul_le two_pos]
    generalize M * k = x at hM hk ⊢
    have old : M ^ c ≤ x ^ (c + 1) := (Nat.pow_le_pow_left hM c).trans (Nat.pow_le_pow_right (by omega) c.le_succ)
    have := Nat.le_self_pow (show c + 1 ≠ 0 by omega) x
    calc _ ≤ x * (2 ^ 4 * x ^ (c + 1)) * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul hM (by omega))
      _ ≤ x * (x ^ 4 * x ^ (c + 1)) * x := by gcongr <;> omega
      _ = _ := by ring
  · obtain ⟨p, hp, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨_, -, rfl⟩ := Law.mem_support_map.1 mem
    exact first τ p hp
  · refine le_trans (le_of_eq ?_) (mul_inv_two_pow_le (c := 3) 2 (by norm_num) le_rfl)
    rw [Fintype.card_fin]; push_cast; field_simp; ring

end RefutingSat.Sparse
