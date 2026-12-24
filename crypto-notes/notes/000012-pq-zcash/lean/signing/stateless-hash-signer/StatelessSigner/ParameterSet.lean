import StatelessSigner.RandomFunctionLink
import StatelessSigner.BoundFigures
/-! The parameter set, the injectivity of the encoding, and the counts. -/
open Finset BigOperators
set_option exponentiation.threshold 600
namespace HashSigs.ConcreteParams
open HashSigs.Cover
abbrev By (n : ℕ) := Fin n → Fin 256
abbrev Word := Fin (2 ^ 64)
def bit (y : By 16) (j : ℕ) : ℕ := if h : j / 8 < 16 then ((y ⟨j / 8, h⟩).1.testBit (j % 8)).toNat else 0
def digit (y : By 16) (i : ℕ) : ℕ := bit y i + 2 * bit y (64 + i)
def base (j : ℕ) : ℕ := min (64 * (2 * j + 1) / (2 * 71) - 7) 49
set_option synthInstance.maxSize 1000 in
def win (y : By 16) : Bool := decide (∑ i ∈ range 64, digit y i = 71 ∧ ∀ i ∈ range 64, 0 < digit y i →
  base (∑ j ∈ range (i + 1), digit y j - 1) ≤ i ∧ i < base (∑ j ∈ range (i + 1), digit y j - 1) + 15)
def hs (l : ℕ) : ℕ := if l = 0 then 4 else if l ≤ 5 then 6 else 5
def first (o : By 32) : By 16 := fun i => o (Fin.castAdd 16 i)
def parts (o : By 32) : By 8 × By 23 := (fun i => o ⟨i, by omega⟩, fun i => o ⟨8 + i, by omega⟩)
/-- The counters below n, in order. -/
irreducible_def upto (n : ℕ) : List Word := (List.range n).map (Fin.ofNat _)
theorem bit_le (y j) : bit y j ≤ 1 := by unfold bit; split_ifs; exact Bool.toNat_le _; omega
noncomputable def par : Par Word (By 16) (By 32) (By 16) where
  L := 12
  a := 8
  k := 23
  v := 64
  w := 3
  d := 71
  sp := 59
  hs := hs
  tr := first
  dig := first
  digit := digit
  win := win
  search := upto (2 ^ 24)
  idx D := finFunctionFinEquiv (parts D).1
  lf D i := if h : i < 23 then (parts D).2 ⟨i, h⟩ else 0
  L_pos := by omega
  d_pos := by omega
  digit_le y i := by have := bit_le y i; have := bit_le y (64 + i); unfold digit; omega
  digit_inj y y' h := by
    have hb : ∀ j < 128, bit y j = bit y' j := by
      intro j hj
      have := h (j % 64) (by omega)
      have := bit_le y (j % 64); have := bit_le y' (j % 64)
      unfold digit at *
      by_cases hj : j < 64
      · rw [Nat.mod_eq_of_lt hj] at *; omega
      · rw [show 64 + j % 64 = j by omega] at *; omega
    funext b
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 8
    · have := hb (8 * b + i) (by omega)
      simp only [bit, show (8 * b.1 + i) / 8 = b.1 by omega, show (8 * b.1 + i) % 8 = i by omega,
        b.2, dif_pos, Fin.eta] at this
      revert this
      cases (y b).1.testBit i <;> cases (y' b).1.testBit i <;> simp
    · have : 256 ≤ 2 ^ i := Nat.pow_le_pow_right (n := 2) (by omega) (show 8 ≤ i by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  win_sum y h := (of_decide_eq_true h).1
  idx_lt D := (finFunctionFinEquiv (parts D).1).2.trans_le (by decide +kernel)
  lf_lt D i := by split_ifs; exact Fin.is_lt _; omega
theorem cum_L : par.cum par.L = 64 := by decide +kernel
abbrev Msg := {l : List (By 16) // l.length ≤ 59}
noncomputable instance : Fintype Msg := (List.finite_length_le (By 16) 59).fintype
def mk (l : List (By 16)) : Msg := ⟨l.take 59, List.length_take_le _ _⟩
theorem crd_by (n) : crd (By n) = 256 ^ n := by simp [crd]
theorem kids_le (T) : (par.kids T).length ≤ 59 := by
  rcases T with _ | _ | ⟨l, _ | j, β⟩ | _ | ⟨I, i, _ | j, β⟩ | I <;> simp [Par.kids, Par.ends, par]
theorem first_bal (x) : pr (fun o => first o = x) ≤ 1 / crd (By 16) := by
  have := Bal.of_equiv (Fin.appendEquiv (α := Fin 256) 16 16).symm (fun y => if y = x then 1 else 0)
  rw [ex_ind] at this
  refine le_of_eq (Eq.trans ?_ this)
  unfold pr; congr; funext o; congr
theorem fit : par.Fit mk where
  mk_inj T x y _ a b h := by
    have := kids_le T
    have h := congrArg Subtype.val h
    simp only [mk] at h
    rwa [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h
  tr_bal := first_bal
  dig_bal := first_bal
theorem parts_bal : Bal parts :=
  Bal.of_equiv (((Fin.appendEquiv (α := Fin 256) (8 + 23) 1).symm).trans
    (Equiv.prodCongr (Fin.appendEquiv 8 23).symm (Equiv.refl _)))
theorem share_eq {Q} (L : Fin Q → By 32) : par.share L =
    pr fun D => ∀ i, ∃ j, (parts (L j)).1 = (parts D).1 ∧ (parts (L j)).2 i = (parts D).2 i := by
  unfold Par.share; congr 1; funext D; apply propext
  simp only [par, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq]
  constructor
  · intro h i
    obtain ⟨j, a, b⟩ := h i i.2
    simp only [i.2, dif_pos, Fin.val_inj] at b
    exact ⟨j, a, b⟩
  · intro h i hi
    obtain ⟨j, a, b⟩ := h ⟨i, hi⟩
    exact ⟨j, a, by simp only [hi, dif_pos, b]⟩
variable (U : Type) [Fintype U]
theorem eps1_le (hU : crd U ≤ 2 ^ 30) : Par.eps1 U (By 32) (By 32) Word (By 32) ≤ 1 / 2 ^ 192 := by
  have : crd U / 256 ^ 32 ≤ 1 / 2 ^ 192 := by
    rw [div_le_iff₀ (by positivity)]; refine hU.trans (by norm_num)
  simp only [Par.eps1, crd_by]
  refine max_le ?_ (max_le this this)
  simp only [crd, Fintype.card_fin]; norm_num
theorem eps2_le (hU : crd U ≤ 2 ^ 30) {Q} (hQ : Q = 2 ^ 64) :
    par.eps2 U Q ≤ 1 / 2 ^ 127 + (2 : ℝ) ^ (-137.8 : ℝ) := by
  classical
  refine le_trans (le_of_eq ?_) (Cover.eps2_digit hQ (by rw [crd_by]; norm_num) (by simp [crd])
    parts parts_bal U hU)
  have : crd U / 256 ^ 32 ≤ 2 / 256 ^ 16 := by
    rw [div_le_iff₀ (by positivity)]; refine hU.trans (by norm_num)
  simp only [Par.eps2, crd_by, share_eq]
  rw [max_eq_left (max_le (by norm_num) this), show (2 : ℝ) / 256 ^ 16 = 1 / 2 ^ 127 by norm_num]
theorem phi_eq : Par.phi (By 32) U (By 32) (By 32) (By 32) = 5 * crd U ^ 2 / 2 ^ 257 := by
  simp only [Par.phi, crd_by]; ring
theorem phi_le (hU : crd U ≤ 2 ^ 30) : Par.phi (By 32) U (By 32) (By 32) (By 32) ≤ 1 / 2 ^ 194 := by
  rw [phi_eq]
  have : crd U ^ 2 ≤ (2 ^ 30) ^ 2 := by gcongr
  rw [div_le_iff₀ (by positivity)]; nlinarith

/-! Injectivity of the encoding. -/
def ad (s l r : ℕ) : ℕ := s + 16 * l + 2 ^ 14 * r
/-- The words that follow P and id, for address T and message words x. -/
def enc : Addr Word → List ℕ → List ℕ
  | .chain l α i p, x => α :: ad 1 l p :: x ++ [2 ^ i]
  | .leaf0 l α, x => α :: ad 2 l 0 :: x
  | .node l 0 α, x => α :: ad 2 l 1 :: x
  | .node l (j + 1) β, x => β :: ad 3 l (j + 1) :: x
  | .dg l α γ, x => α :: ad 4 l 0 :: x ++ [γ.1]
  | .fnode I i 0 J, x => I :: ad 5 0 (512 * i + J) :: x
  | .fnode I i (j + 1) β, x => I :: ad 6 (j + 1) (512 * i + β) :: x
  | .fkey I, x => I :: ad 7 0 0 :: x
def small : Addr Word → Prop
  | .chain l α i p => l < 12 ∧ α < 2 ^ 64 ∧ i < 64 ∧ p < 3
  | .leaf0 l α => l < 12 ∧ α < 2 ^ 64
  | .node l j β => l < 12 ∧ j ≤ 6 ∧ β < 2 ^ 64
  | .dg l α _ => l < 12 ∧ α < 2 ^ 64
  | .fnode I i j β => I < 2 ^ 64 ∧ i < 23 ∧ j ≤ 8 ∧ β < 256
  | .fkey I => I < 2 ^ 64
theorem small_ok {T} (h : par.ok T) : small T := by
  have p2 : ∀ {x n}, x < 2 ^ n → n ≤ par.cum par.L → x < 2 ^ 64 :=
    fun a b => a.trans_le (Nat.pow_le_pow_right (by omega) (cum_L ▸ b))
  rcases T with _ | _ | ⟨l, j, β⟩ | _ | _ | _
  · exact ⟨h.1, p2 h.2.1 (par.cum_mono h.1), h.2.2⟩
  · exact ⟨h.1, p2 h.2 (par.cum_mono h.1)⟩
  · have := par.hs_le h.1
    refine ⟨h.1, h.2.1.trans ?_, p2 h.2.2 (by omega)⟩
    show hs l ≤ 6; unfold hs; split_ifs <;> omega
  · exact ⟨h.1, p2 h.2 (par.cum_mono h.1)⟩
  · exact ⟨p2 h.1 le_rfl, h.2.1, h.2.2.1,
      h.2.2.2.trans_le (Nat.pow_le_pow_right (n := 2) (by omega) (Nat.sub_le 8 _))⟩
  · exact p2 h le_rfl
theorem enc_inj {T T' x x'} (h : par.ok T) (h' : par.ok T') (e : enc T x = enc T' x') :
    T = T' ∧ x = x' := by
  have h := small_ok h; have h' := small_ok h'
  rcases T with _ | _ | ⟨l, _ | j, β⟩ | _ | ⟨I, i, _ | j, β⟩ | I <;>
  rcases T' with _ | _ | ⟨l, _ | j, β⟩ | _ | ⟨I, i, _ | j, β⟩ | I <;>
  simp only [enc, ad, small, List.cons_append, List.cons.injEq, List.append_singleton_inj,
    Nat.pow_right_inj (show 1 < 2 by omega), Fin.val_inj] at h h' e <;>
  first
    | (exfalso; omega)
    | (refine ⟨?_, by tauto⟩; congr 1 <;> first | omega | tauto)
theorem enc_not8 {T x y} (h : par.ok T) : enc T x ≠ 0 :: 8 :: y := by
  rcases T with _ | _ | ⟨l, _ | j, β⟩ | _ | ⟨I, i, _ | j, β⟩ | I <;>
  simp only [enc, ad, List.cons_append, ne_eq, List.cons.injEq] <;> omega
theorem enc_words {T x} (h : par.ok T) (hx : ∀ a ∈ x, a < 2 ^ 64) (hl : x.length = 2 * (par.kids T).length) :
    (∀ a ∈ enc T x, a < 2 ^ 64) ∧ (enc T x).length ≤ 120 := by
  have h := small_ok h
  have hk := kids_le T
  rcases T with ⟨l, α, i, p⟩ | _ | ⟨l, _ | j, β⟩ | ⟨_, _, γ⟩ | ⟨I, i, _ | j, β⟩ | I <;>
  simp only [enc, ad, small, List.cons_append, List.forall_mem_cons, List.forall_mem_append,
    List.length_cons, List.length_append, List.length_nil] at h ⊢
  · have : 2 ^ i < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) h.2.2.1
    exact ⟨⟨by omega, by omega, hx, this, by simp⟩, by rw [hl]; simp [Par.kids]⟩
  case dg => exact ⟨⟨by omega, by omega, hx, γ.2, by simp⟩, by rw [hl]; simp [Par.kids]⟩
  all_goals exact ⟨⟨by omega, by omega, hx⟩, by omega⟩
/-- Where a secret comes from: the two input words of the PRF Λ under K1, and the secret's position in the output stream. -/
def encS : Sec → ℕ × ℕ × ℕ
  | .start l α i => (α, ad 9 l 0, i)
  | .fors I i J => (I, ad 10 0 (512 * i), J)
theorem encS_inj {s s'} (h : par.okS s) (h' : par.okS s') (e : encS s = encS s') : s = s' := by
  rcases s with _ | _ <;> rcases s' with _ | _ <;> simp only [encS, ad, Prod.mk.injEq] at e <;>
  first
    | (exfalso; omega)
    | (congr 1 <;> omega)
theorem encS_type (s) : (encS s).2.1 % 16 = 9 ∨ (encS s).2.1 % 16 = 10 := by
  rcases s with _ | _ <;> simp only [encS, ad] <;> omega
theorem enc11 : ad 11 0 0 ≠ ad 11 0 1 ∧ ad 11 0 0 % 16 = 11 ∧ ad 11 0 1 % 16 = 11 := by decide
/-- 1,161 evaluations with the one of type 8; 16,736 bytes with counters of 4 bytes. -/
theorem evals {h σ vk D} (hv : par.vfD h σ vk D) : 1 + (par.trace h σ D).length = 1161 := by
  rw [Par.trace_length hv, cum_L]; rfl
theorem bytes : 32 + 32 + 16 * (par.k * (1 + par.a)) + par.L * (4 + 16 * par.v) + 16 * par.cum par.L
    = 16736 := by rw [cum_L]; rfl
end HashSigs.ConcreteParams
