import BlockCiphers.ShortWitnesses.Summation.PublicPointSimulator

/-! Bounds the lengths and the opening circuit of encapsulation at a public point. One more level multiplies the
size bound by 32 N^3, where N bounds the key length, the order of the field and the cost of a linear combination of
values (`Pub.small_succ`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

open Finset

namespace Pub

variable {lam h t S N : ℕ} {K : BinField h} {σ : Type} [Finite σ] {A : Str} {P : Pub lam K σ (.of (Key lam))}
  {φ : K →+ F2} {κ : F2 → K → K} {pad : Key lam → (Call lam → P.T × Key lam) × A}

theorem card_call (b : Bound lam h N) : Fintype.card (Call lam) ≤ N ^ 2 := by
  simpa [sq] using Nat.mul_le_mul b.key.le b.key.le

theorem hasCirc_sides (b : Bound lam h N) : HasCirc (P.sides φ κ) (N ^ 2 * (6 * N)) := by
  refine (HasCirc.pi_const (s := 6 * N) fun c => ?_).mono (Nat.mul_le_mul_right _ (card_call b))
  have value := (IsAffine.of_additive φ.map_add).hasCirc.comp ((hasCirc_comb (κ 0)).comp_proj
    (f := fun (p : (Call lam → F2) × (Call lam × Option P.X.X → F2) × (Call lam × K × Option (F2 × P.Q) → K)) θ =>
      p.2.2 (c, θ, none)) (by fun_prop))
  refine ((((IsProj.hasCirc (s := 0) (by fun_prop)).add value).add (IsProj.hasCirc (s := 0) (by fun_prop))).add
    ((IsProj.const 1).hasCirc (s := 0))).mono ?_
  have := one_le_two.trans b.two_le
  have := b.bits
  have := b.comb
  simp only [len_F2, K.len_eq]
  omega

theorem hasCirc_key (b : Bound lam h N) : HasCirc (key (lam := lam)) (N ^ 2) := by
  refine (HasCirc.pi_const fun j => HasCirc.sum univ fun j' _ => (IsProj.apply (j, j')).hasCirc (s := 0)).mono ?_
  simpa using card_call b

/-- The input from which a single call is opened. -/
abbrev CallIn (P : Pub lam K σ (.of (Key lam))) : Type :=
  F2 × (P.T × Key lam) × (Option P.X.X → F2) × (K × Option (F2 × P.Q) → K)

theorem hasCirc_openCall (b : Bound lam h N) (hP : P.Small S t) (hS : 1 ≤ S) (ht : 1 ≤ t) :
    HasCirc (P.openCall κ) (18 * N * (S * t)) := by
  have values : HasCirc (fun (p : P.CallIn) q => ∑ θ, κ p.1 θ * p.2.2.2 (θ, some (p.1, q))) _ :=
    HasCirc.pi_const fun q => HasCirc.cases (f := fun s (p : P.CallIn) => ∑ θ, κ s θ * p.2.2.2 (θ, some (s, q)))
      (IsProj.hasCirc (s := 0) (by fun_prop)) fun s => (hasCirc_comb (κ s)).comp_proj (by fun_prop)
  have child := hP.op_circ.comp ((IsProj.hasCirc (f := fun p : P.CallIn => p.2.1.1) (s := 0) (by fun_prop)).prodMk
    ((IsProj.hasCirc (f := fun (p : P.CallIn) a => p.2.2.1 (some a)) (s := 0) (by fun_prop)).prodMk values))
  have entries : HasCirc (fun (p : P.CallIn × Key lam × (P.X.X → Key lam)) (o : Option P.X.X) =>
      o.elim (p.1.2.1.2 + p.2.1) p.2.2) _ := HasCirc.pi_const (s := lam) fun o => by
    cases o with
    | none =>
      exact ((IsProj.hasCirc (s := 0) (by fun_prop)).add (IsProj.hasCirc (s := 0) (by fun_prop))).mono (by simp)
    | some a => exact IsProj.hasCirc (by simp only [Option.elim]; fun_prop)
  refine (HasCirc.ite (IsProj.hasCirc (s := 0) (by fun_prop)) (child.share entries)
    ((IsProj.const 0).hasCirc (s := 0))).mono ?_
  simp only [len_fun, len_F2, K.len_eq, Fintype.card_option, Fintype.card_fin, ZMod.card, mul_one, zero_add, add_zero]
  have one := one_le_two.trans b.two_le
  have key := b.key.le
  have bits := b.bits
  have comb := b.comb
  have le : S ≤ S * t := Nat.le_mul_of_pos_right _ ht
  have pos := hS.trans le
  have cardQ := hP.card_Q.trans le
  have cardX := hP.card_X.trans le
  calc _ ≤ S * (N + N) * t + S * t * (2 * (N + N + 2 * N)) + (S * t + S * t) * N + 3 * ((S * t + S * t) * N) := by
        gcongr
    _ = _ := by ring

/-- A bound on the total length of the strings of all calls. -/
theorem len_calls (b : Bound lam h N) (hP : P.Small S t) (hS : lam ≤ S) :
    len (Call lam → P.T × Key lam) ≤ N ^ 2 * (2 * S) := by
  have := hP.len_T
  rw [len_fun]
  exact Nat.mul_le_mul (card_call b) (by simp; omega)

/-- The input from which the construction with one additional level is opened. -/
abbrev SuccIn (P : Pub lam K σ (.of (Key lam))) : Type :=
  ((Call lam → F2) × (Call lam → P.T × Key lam)) × (Call lam × Option P.X.X → F2) ×
    (Call lam × K × Option (F2 × P.Q) → K)

theorem hasCirc_succ (b : Bound lam h N) (hP : P.Small S t) (hS : 1 ≤ S) (key_le : lam ≤ S) (ht : 1 ≤ t)
    (hpad : LocalCirc pad t) : HasCirc (P.succ φ κ pad).op (32 * N ^ 3 * S * (len A + 1) * t) := by
  have sides := (hasCirc_sides (φ := φ) (κ := κ) b).comp_proj (f := fun p : P.SuccIn => (p.1.1, p.2)) (by fun_prop)
  have mask := (hpad.hasCirc.comp (hasCirc_key b)).comp_proj (f := fun p : P.SuccIn × (Call lam → F2) => p.2)
    (by fun_prop)
  have opened : HasCirc (fun (p : (P.SuccIn × (Call lam → F2)) × (Call lam → P.T × Key lam) × A) c =>
      P.openCall κ (p.1.2 c, p.1.1.1.2 c + p.2.1 c, fun o => p.1.1.2.1 (c, o), fun q => p.1.1.2.2 (c, q))) _ :=
    HasCirc.pi_const fun c => (hasCirc_openCall b hP hS ht).comp ((IsProj.hasCirc (s := 0) (by fun_prop)).prodMk
      (((IsProj.hasCirc (s := 0) (by fun_prop)).add (IsProj.hasCirc (s := 0) (by fun_prop))).prodMk
        (IsProj.hasCirc (s := 0) (by fun_prop))))
  have flat : IsProj fun (v : Call lam → Option P.X.X → Key lam) (a : Call lam × Option P.X.X) => v a.1 a.2 := by
    fun_prop
  refine (sides.share (mask.share ((IsProj.id.snd.snd.hasCirc (s := 0)).prodMk (flat.comp_circ opened)))).mono ?_
  have one := one_le_two.trans b.two_le
  have calls := card_call b
  have strings := len_calls b hP key_le
  have call : len (P.T × Key lam) ≤ 2 * S := by have := hP.len_T; simp; omega
  have bound (i x : ℕ) (hi : i ≤ 3) (hx : x ≤ S * (len A + 1) * t) : N ^ i * x ≤ N ^ 3 * (S * (len A + 1) * t) := by
    gcongr
  have le : S ≤ S * t := Nat.le_mul_of_pos_right _ ht
  have le' : S * t ≤ S * (len A + 1) * t := by gcongr; exact Nat.le_mul_of_pos_right _ (by omega)
  have le'' : len A * t ≤ S * (len A + 1) * t := by gcongr; exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hS)
  rw [len_prod (α := Call lam → _)]
  calc _ ≤ N ^ 2 * (6 * N) + ((N ^ 2 * (2 * S) + len A) * t + N ^ 2 +
        (0 + N ^ 2 * (18 * N * (S * t) + (0 + (0 + 0 + 2 * S + 0))))) := by gcongr
    _ ≤ _ := by
      linarith [bound 3 1 le_rfl (by omega), bound 2 _ (by decide) le', bound 0 _ (by decide) le'',
        bound 2 1 (by decide) (by omega), bound 3 _ le_rfl le', bound 2 S (by decide) (by omega),
        Nat.zero_le (N ^ 3 * (S * (len A + 1) * t))]

theorem small_succ (b : Bound lam h N) (hP : P.Small S t) (hS : 1 ≤ S) (key_le : lam ≤ S) (ht : 1 ≤ t)
    (hpad : LocalCirc pad t) : (P.succ φ κ pad).Small (32 * N ^ 3 * S) t := by
  have calls := card_call b
  have one := one_le_two.trans b.two_le
  have sq : N ^ 2 * S ≤ N ^ 3 * S := by gcongr; decide
  refine ⟨?_, ?_, ?_, hasCirc_succ b hP hS key_le ht hpad⟩
  · have := len_calls b hP key_le
    have : N ^ 2 ≤ N ^ 2 * S := Nat.le_mul_of_pos_right _ hS
    change len ((Call lam → F2) × (Call lam → P.T × Key lam)) ≤ _
    rw [len_prod, len_fun, len_F2]
    linarith
  · have := hP.card_X
    change Fintype.card (Call lam × Option P.X.X) ≤ _
    rw [Fintype.card_prod, Fintype.card_option]
    calc _ ≤ N ^ 2 * (S + S) := by gcongr
      _ ≤ _ := by linarith [Nat.zero_le (N ^ 3 * S)]
  · have := hP.card_Q
    have := b.field
    change Fintype.card (Call lam × K × Option (F2 × P.Q)) ≤ _
    rw [Fintype.card_prod, Fintype.card_prod K, Fintype.card_option, Fintype.card_prod F2, K.card, ZMod.card]
    calc _ ≤ N ^ 2 * (N * (2 * S + S)) := by gcongr
      _ ≤ _ := by linarith [Nat.zero_le (N ^ 3 * S)]

theorem small_zero : (zero lam φ σ A).Small S t :=
  have empty : Fintype.card Empty ≤ S := by simp
  ⟨(by simp : len (Empty → F2) ≤ S), empty, empty, (IsProj.const _).hasCirc⟩

end Pub

theorem exists_pub : ∃ c, ∀ {lam s M t h : ℕ} {ε : ℝ}, Sec lam s ε M t → 1 ≤ h → ∀ (K : BinField h) (φ : K →+ F2)
    (σ : Type) [Finite σ], ∀ i ≤ h, ∀ (A : Str) (S : ℕ), S = (lam * 2 ^ h) ^ (c * (i + 1)) → S + len A ≤ M →
      ∃ P : Pub lam K σ A, P.Small S t ∧ P.Secure φ (2 ^ i) s (S * ε) := by
  refine ⟨14, fun {lam s M t h ε} sec pos K φ σ _ i => ?_⟩
  have two := sec.two_le
  have nonneg := sec.nonneg
  have b := sec.bound pos
  have key_le : lam ≤ lam * 2 ^ h := Nat.le_mul_of_pos_right _ (by positivity)
  generalize lam * 2 ^ h = n at b key_le
  induction i with
  | zero => exact fun _ A S _ _ => ⟨.zero lam φ σ A, Pub.small_zero, Pub.secure_zero.mono (by positivity)⟩
  | succ i ih =>
    rintro hi A _ rfl fits
    obtain ⟨S, hS⟩ : ∃ S, S = n ^ (14 * (i + 1)) := ⟨_, rfl⟩
    have key : lam ≤ S := hS ▸ key_le.trans (Nat.le_self_pow (by omega) n)
    have step : 32 * (n ^ 3) ^ 3 * S ≤ n ^ (14 * (i + 1 + 1)) := by
      rw [mul_add 14, pow_add, ← hS, mul_comm S, ← pow_mul]
      exact Nat.mul_le_mul_right _ (le_pow_add 5 (by omega) le_rfl)
    have calls : (n ^ 3) ^ 2 * S ≤ (n ^ 3) ^ 3 * S := by have := one_le_two.trans b.two_le; gcongr; decide
    have le : S ≤ (n ^ 3) ^ 2 * S := Nat.le_mul_of_pos_left _ (pow_pos (two_pos.trans_le b.two_le) _)
    obtain ⟨P, small, secure⟩ := ih (by omega) (.of (Key lam)) S hS (by simp; linarith)
    obtain ⟨κ, hκ⟩ := exists_isSplit K (show i < h by omega)
    obtain ⟨pad, random, circ⟩ := sec.pads (.of ((Pub.Call lam → P.T × Key lam) × A)) <| by
      have := Pub.len_calls b small key
      rw [len_prod]
      linarith
    refine ⟨P.succ φ κ pad, (Pub.small_succ b small (by omega) key sec.one_le circ).mono step step (by gcongr), ?_⟩
    rw [pow_succ' 2 i]
    refine (secure.succ hκ random sec.small).mono ?_
    have sq : lam ^ 2 * S ≤ (n ^ 3) ^ 2 * S := by have := b.key.le; gcongr
    have : lam ^ 2 * S + 2 ≤ n ^ (14 * (i + 1 + 1)) := by linarith
    calc _ = ((lam ^ 2 * S + 2 : ℕ) : ℝ) * ε := by push_cast; ring
      _ ≤ _ := by gcongr

end Pke.Kdm
