import BlockCiphers.ShortWitnesses.Summation.AnswersAsHiddenBits
import BlockCiphers.ShortWitnesses.Summation.BlindGarblingOfCircuits
import BlockCiphers.ShortWitnesses.Summation.ConditionalEncapsulation

/-! Defines `SecH`: keys from an arbitrary distribution, which needs no sampler, stretch to pseudorandom pads whose
bits have small circuits. A uniform key is used by publishing its sum with such a key, the header (`headed`). The
garbling, lock, release and summation steps are stated for these pads. -/

open scoped Classical

section
noncomputable section

namespace Pke.Kdm

/-- Locks with sides k and g queries, for every field with 2 ^ h elements and for all points and strings. -/
def Locks (k : Sides) (lam s : ℕ) (ε : ℝ) (M t h x c g : ℕ) : Prop :=
  ∀ (K : BinField h) (σ ρ : Type) [Finite σ] [Finite ρ] (A : Str) (φ : K →+ F2) (S : ℕ),
    S = (len A + len (σ ⊕ ρ → K) + x) ^ c * g * t → S ≤ M → Labels k lam s ε K σ ρ A φ g S

/-- There is a space of strings such that all locks for these strings admit a release of the sum over ρ bits
opening r locks. -/
def Releases (lam s : ℕ) (ε : ℝ) (M ρ y c r : ℕ) : Prop :=
  y ^ c ≤ M → ∃ A : Str, len A ≤ y ^ c ∧ ∀ S, (S + y) ^ c ≤ M → ∀ {Pt K : Str} (σ : LockSig lam Pt K A) (g : ℕ),
    σ.Small S S g → ∃ R : Release σ (Fin ρ → F2) s (((S + y) ^ c : ℕ) * ε), R.Small ((S + y) ^ c) (r * g)

/-- The bound for the step dominates the fifth power of the bound for its parts. -/
private theorem le_add_pow {n y e c : ℕ} (h2 : 2 ≤ y) (hc : 5 * e + 2 ≤ c) :
    (n + 2) * (2 * (y ^ e) ^ 5) ≤ (n + y) ^ c :=
  calc _ ≤ (n + y) * (y * (y ^ e) ^ 5) := by gcongr
    _ = (n + y) * y ^ (5 * e + 1) := by ring
    _ ≤ (n + y) * (n + y) ^ (5 * e + 1) := by gcongr; omega
    _ = (n + y) ^ (5 * e + 2) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hc

theorem exists_steps (c₁ c₂ c₃ : ℕ) : ∃ c₀, ∀ c, c₀ ≤ c → ∀ {k : Sides} {lam s M t h ρ x y g r g' : ℕ} {ε : ℝ},
    Sec lam s ε M t → Locks k lam s ε M t h x c₁ g → Releases lam s ε M ρ y c₃ r → lam ≤ y → t ≤ y → h ≤ y → x ≤ y →
    g ≤ y ^ c₂ → h * (r * g) ≤ g' → Steps k lam s ε M h ρ y c g' := by
  obtain ⟨c₄, garble⟩ := garbleStatement.of_le
  -- the exponents of y are a (locks), b (garblings) and e (everything)
  obtain ⟨a, ha⟩ : ∃ a, a = (c₃ + 4) * c₁ + c₂ + c₃ + 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (a + 3) * c₄ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = (a + b + 4) * c₃ + a + b := ⟨_, rfl⟩
  refine ⟨5 * e + 2, fun c hc => ?_⟩
  intro k lam s M t h ρ x y g r g' ε sec label release hlam ht hh hx hg hg' K σ _ hσ P hP F n B T w hF sides hB hw hM
  have h2 : 2 ≤ y := sec.two_le.trans hlam
  have up {i j : ℕ} (hij : i ≤ j) : y ^ i ≤ y ^ j := Nat.pow_le_pow_right (by omega) hij
  have one {z i : ℕ} (hz : z ≤ y) (hi : 1 ≤ i) : z ≤ y ^ i := hz.trans (Nat.le_self_pow (by omega) y)
  have two {z z' i : ℕ} (hz : z ≤ y) (hz' : z' ≤ y) (hi : 2 ≤ i) : z * z' ≤ y ^ i :=
    (Nat.mul_le_mul hz hz').trans ((sq y).ge.trans (up hi))
  have hwe : (n + 2) * (2 * (y ^ e) ^ 5) ≤ w := hw ▸ le_add_pow h2 hc
  have top : y ^ e ≤ M := ((Nat.le_self_pow (by decide) _).trans ((Nat.le_mul_of_pos_left _ two_pos).trans
    (Nat.le_mul_of_pos_left _ (by omega)))).trans (hwe.trans hM)
  obtain ⟨A, hA, release⟩ := release ((up (by omega)).trans top)
  -- the lock part
  have hpt : len (σ ⊕ Fin ρ → K) ≤ y ^ 2 := by
    rw [len_fun, K.len_eq, Fintype.card_sum, Fintype.card_fin]
    exact two hσ hh le_rfl
  have hpt' : len (K.pts σ) ≤ y ^ a := by
    rw [len_fun, K.len_eq]
    exact two (by omega) hh (by omega)
  have hS : (len A + len (σ ⊕ Fin ρ → K) + x) ^ c₁ * g * t ≤ y ^ a := by
    have : len A + len (σ ⊕ Fin ρ → K) + x ≤ y ^ (c₃ + 4) := le_pow_add 2 h2 (l := c₃ + 2) (by
      have := hA.trans (up (j := c₃ + 2) (by omega))
      have := hpt.trans (up (j := c₃ + 2) (by omega))
      have := one (i := c₃ + 2) hx (by omega)
      omega)
    exact (mul_le_pow_add (mul_le_pow_add (pow_le_pow_mul this c₁) hg) (one ht le_rfl)).trans (up (by omega))
  choose sg env Cst asm small locks hCst hasm sim using fun i : Idx K => label K σ (Fin ρ) A
    (AddMonoidHom.mk' (bit i) (LinearBits.bit_add i)) _ rfl (hS.trans ((up (by omega)).trans top))
  choose Ω _ _ cst sim using fun i => sim i P hP
  let β (i : Idx K) (z : K.pts σ) (j : Fin ρ → F2) : F2 := bit i (P (Sum.elim z (embed K j)))
  let L (b : F.Node) : Maker lam (Pt' := K.pts (σ ⊕ Fin ρ)) (K := K.str) A P (β b.2) s (g * ε) :=
    { sg := sg b.2, env := env b.2, Cst := Cst b.2, asm := asm b.2, Ω := Ω b.2
      cst := fun ω j => cst b.2 ω (embed K j), sim := fun z => (sim b.2 z).imp fun _ hI j => hI (embed K j) }
  have hL (b : F.Node) : (L b).sg.Small (y ^ a) (y ^ a) g := (small b.2).mono hS hS le_rfl
  have hread (b : F.Node) : Fintype.card (F.Q.Read b.1) ≤ y ^ a := (F.Q.card_read _).trans hpt'
  -- the garbling part
  obtain ⟨W, hW'⟩ : ∃ W, W = (8 * y ^ a) ^ c₄ := ⟨_, rfl⟩
  have hW : W ≤ y ^ b := hW' ▸ hb ▸ pow_le_pow_mul (le_pow_add 3 h2 le_rfl) c₄
  have Gb (q : F.Node) := (hW' ▸ garble (X := 8 * y ^ a) sec
    (fun p : (L q).Cst × (F.Q.Read q.1 → F2) => (L q).asm (p.1, F.Q.assemble q.1 p.2))
    (((hasm q.2).comp_proj (IsProj.id.fst.prodMk ((F.Q.isProj_assemble _).comp IsProj.id.snd))).mono hS)
    (by linarith [(hCst q.2).trans hS, hread q, (hL q).len_T, one (i := a) hlam (by omega), one (i := a) ht (by omega)])
    (hW' ▸ hW.trans ((up (by omega)).trans top))).some
  -- the release part
  have hN : ((y ^ a + 2) * (W + 2) + y) ^ c₃ ≤ y ^ e := by
    have h₁ : y ^ a + 2 ≤ y ^ (a + 1) := add_le_pow_succ h2 le_rfl (one h2 le_rfl) (by omega)
    have h₂ : W + 2 ≤ y ^ (b + 2) := le_pow_add 2 h2 (by have := Nat.one_le_pow b y (by omega); omega)
    refine (pow_le_pow_mul (add_le_pow_succ h2 (mul_le_pow_add h₁ h₂) (one le_rfl le_rfl) (by omega)) c₃).trans (up ?_)
    rw [he, show a + 1 + (b + 2) + 1 = a + b + 4 by omega]
    omega
  choose R hR using fun q => release _ (hN.trans top) _ g ((L q).small_garbled (Gb q) (hL q) (hread q))
  have err {z : ℕ} (hz : z ≤ y ^ e) : z * ε ≤ (y ^ e : ℕ) * ε :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hz) sec.nonneg
  have := sec.nonneg
  obtain ⟨F', ι, hF', rest⟩ := Frame.Parts.step ⟨L, Gb, R⟩ sec
    (P₀ := fun z => ∑ j : Fin ρ → F2, P (Sum.elim z (embed K j))) (fun i z => (bit_sum _ _ i).symm) sides
    (fun b => locks b.2) hF
    (by rw [Fintype.card_prod, card_idx, K.len_eq]; exact two (hF.card_Q.trans hB) hh (by omega))
    (hpt'.trans (up (by omega))) (fun q => (hR q).mono hN le_rfl) (hW.trans (up (by omega)))
    (one hlam (by omega)) (one ht (by omega)) (by positivity) (by positivity) (err (hg.trans (up (by omega))))
    (err (hW.trans (up (by omega)))) (err hN) hwe hM
  refine ⟨F', ι, ⟨hF'.card_X.trans ?_, hF'.card_Q.trans ?_, hF'.len_D, hF'.circ⟩, rest⟩
  · rw [← pow_mul]
    exact Nat.add_le_add_left (up (by omega)) n
  · rw [K.len_eq, mul_assoc, mul_comm]
    exact Nat.mul_le_mul_right B hg'

end Pke.Kdm
end
end

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.Kdm
open Finset

/-- Every space of at most M bits has a pad that is pseudorandom at the keys dk ω, and each bit of the pad
is computed from the key by a circuit of size t. -/
structure SecH (lam s : ℕ) (ε : ℝ) (M t : ℕ) : Prop where
  pads : ∀ A : Str, len A ≤ M → ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (dk : Ω → Key lam) (pad : Key lam → A),
    Pseudorandom s ε (fun ω => pad (dk ω)) ∧ LocalCirc pad t
  small : (lam : ℝ) / 2 ^ lam ≤ ε
  two_le : 2 ≤ lam
  one_le : 1 ≤ t

section
variable {lam s M t : ℕ} {ε : ℝ}
theorem SecH.nonneg (sec : SecH lam s ε M t) : 0 ≤ ε := le_trans (by positivity) sec.small
theorem SecH.one_div_le (sec : SecH lam s ε M t) : 1 / 2 ^ lam ≤ ε :=
  le_trans (by gcongr; exact_mod_cast one_le_two.trans sec.two_le) sec.small
theorem SecH.le_mul_two_pow (sec : SecH lam s ε M t) {h : ℕ} (pos : 1 ≤ h) :
    lam < lam * 2 ^ h ∧ 2 ^ h ≤ lam * 2 ^ h ∧ 4 ≤ lam * 2 ^ h :=
  have two := sec.two_le
  have field : 2 ≤ 2 ^ h := Nat.le_self_pow (by omega) 2
  ⟨(Nat.lt_mul_iff_one_lt_right (by omega)).2 field, Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul two field⟩
theorem SecH.bound {h : ℕ} (sec : SecH lam s ε M t) (pos : 1 ≤ h) : Bound lam h ((lam * 2 ^ h) ^ 3) :=
  have ⟨key, field, _⟩ := sec.le_mul_two_pow pos
  .cube (by omega) key field

/-- A uniform key k enters by way of the header k + dk ω; the pair of header and pad is pseudorandom. -/
theorem headed {Ω P : Type} [Finite Ω] [Nonempty Ω] [Bits P] [Finite P] [Nonempty P] {dk : Ω → Key lam} {pad : Key lam → P}
    (h : Pseudorandom s ε fun ω => pad (dk ω)) :
    Pseudorandom s ε fun p : Key lam × Ω => (p.1 + dk p.2, pad (dk p.2)) := by
  have := h.unif_pair (β := Key lam)
  unfold Pseudorandom at this ⊢
  convert this using 1
  rw [law_prod', law_prod']
  exact congrArg _ (funext fun ω => law_comp (law_add_right (dk ω)) fun k => (k, pad (dk ω)))
end

/-- A garbling of f in which the constants C are hidden and the input values are public;
the simulated rows are independent of the constants. -/
structure GarblingH {C I : Type} {O : Str} [Bits C] [Finite I] (f : C × (I → F2) → O) (s : ℕ) (δ : ℝ) (W : ℕ) :
    Type 1 where
  (Pd R : Str) (Ω Sm : Type)
  [finite : Finite Ω] [nonempty : Nonempty Ω] [finiteSm : Finite Sm] [nonemptySm : Nonempty Sm]
  gb : Ω → C × (I → F2 → Pd) → R × O
  ev : (I → F2) × (I → Pd) × R → O
  rows : Sm → (I → F2) → (I → Pd) → R
  len_Pd : len Pd ≤ W
  len_R : len R ≤ W
  gb_circ : ∀ ω, HasCirc (gb ω) W
  ev_circ : HasCirc ev W
  shift : ∀ ω c, EntryShift fun T => gb ω (c, T)
  sim : ∀ c x act, (law fun p : Ω × (I → F2 → Pd) => gb p.1 (c, plant₂ act x p.2)) ≈[s, δ]
    law fun ξ : Sm => (rows ξ x act, ev (x, act, rows ξ x act) + f (c, x))

attribute [instance] GarblingH.finite GarblingH.nonempty GarblingH.finiteSm GarblingH.nonemptySm

/-- Given the pads, every function with a small circuit has a garbling of polynomial size. -/
def GarbleStatementH : Prop := ∃ c₀, ∀ {lam s M t T X : ℕ} {ε : ℝ}, SecH lam s ε M t →
    ∀ {C I : Type} {O : Str} [Bits C] [Fintype I] (f : C × (I → F2) → O), HasCirc f T →
      T + len C + Fintype.card I + len O + lam + t ≤ X → X ^ c₀ ≤ M →
      Nonempty (GarblingH f s ((X ^ c₀ : ℕ) * ε) (X ^ c₀))

def SolveStatementH (k : Sides) : Prop :=
  ∃ c₀, ∀ {lam s₀ M t n s Z T : ℕ} {ε : ℝ}, SecH lam s₀ ε M t → Notions.HintSolved n s Z → s ≤ Z →
    ∀ c : Coord, c.HasSides k → ∀ (D : Str) (g : D → (c.X → F2) → c.X → Key lam),
      HasCirc (fun p : D × _ => g p.1 p.2) T → (Fintype.card c.X + lam + t) ^ c₀ ≤ n → T + len D + n ^ 2 ≤ s →
      Z ^ 3 * s ^ c₀ ≤ s₀ → Z ^ 2 * s ^ c₀ ≤ M → ∀ a, ¬c.one a → c.Finds g (· a) (Z ^ 3 * s ^ c₀) (1 / 16 + s ^ c₀ * ε)

def LabelStatementH : Prop :=
  ∃ c, ∀ {lam s M t h : ℕ} {ε : ℝ}, SecH lam s ε M t → 1 ≤ h → ∀ (K : BinField h) (σ ρ : Type) [Finite σ] [Finite ρ]
    (A : Str) (φ : K →+ F2) (g S : ℕ), g = (lam * 2 ^ h) ^ (c * h) → S = (len A + len (σ ⊕ ρ → K) + 2) ^ c * g * t →
    S ≤ M → Labels .mixed lam s ε K σ ρ A φ g S

def TopStatementH : Prop :=
  ∃ c, ∀ {lam s M t : ℕ} {ε δ₀ δ₁ : ℝ}, SecH lam s ε M t → ∀ {D : Type} [Fintype D] (B : Deal lam D s δ₀ δ₁)
    {p a W : ℕ}, B.Small p a W → ∀ {Pt K : Str} (σ : LockSig lam Pt K B.Sh) {S g G : ℕ}, σ.Small S (S * t) g →
      (W + lam + t + p + a) ^ c ≤ G → G ≤ M → S ≤ M → ∃ R : Release σ D s (G * ε + (δ₀ + δ₁)),
        Fintype.card R.Call ≤ p * a ∧ R.Small (8 * p * a * (S + G) * t) (p * g)

def ReleaseStatementH : Prop :=
  ∃ c, ∀ {lam s M t e W : ℕ} {ε : ℝ} (cap a : ℕ → ℕ), SecH lam s ε M t → 2 ≤ e →
    (∀ r (D : Type) [Fintype D] [Nonempty D], Fintype.card D ≤ cap r →
      ∃ B : Block lam D s ε, B.Small (cap (r + 1)) (a r) e W) →
    ∀ k r (D : Type) [Fintype D] [Nonempty D], Fintype.card D ≤ cap r → ∃ A : Str, len A ≤ W ∧
      ∀ {Pt K : Str} (σ : LockSig lam Pt K A) (S g N : ℕ), σ.Small S S g →
        N = ((S + W + t) * (∏ j ∈ range (k + 1), e * a (r + j)) * (∑ j ∈ range (k + 1), cap (r + j + 1))) ^ c → N ≤ M →
        ∃ R : Release σ D s (N * ε), R.Small N (e ^ k * cap (r + k + 1) * g)

/-- Locks and releases together give the summation step. -/
def StepsStatementH : Prop := ∀ (c₁ c₂ c₃ : ℕ), ∃ c₀, ∀ c, c₀ ≤ c → ∀ {k : Sides} {lam s M t h ρ x y g r g' : ℕ} {ε : ℝ},
    SecH lam s ε M t → Locks k lam s ε M t h x c₁ g → Releases lam s ε M ρ y c₃ r → lam ≤ y → t ≤ y → h ≤ y → x ≤ y →
    g ≤ y ^ c₂ → h * (r * g) ≤ g' → Steps k lam s ε M h ρ y c g'

def CoreStatementH : Prop :=
  ∀ {k}, SolveStatementH k → ∀ b, ∃ c, ∀ {lam s₀ M t h ρ y g n s Z v : ℕ} {ε : ℝ}, SecH lam s₀ ε M t →
    Steps k lam s₀ ε M h ρ y b g → Notions.HintSolved n s Z → s ≤ Z → n ^ 3 ≤ s → y ^ c ≤ n → Z ^ 3 * s ^ c ≤ s₀ →
    Z ^ 2 * s ^ c ≤ M → s ^ c * ε ≤ 1 → 1 ≤ h → 1 ≤ ρ → ρ ≤ v → g ^ (v / ρ) ≤ y →
    2 * v + 2 ^ ρ + 2 ^ h + lam + t ≤ y → Notions.SumsEasy v (2 ^ h - 1) (2 * · ≤ y) (Z ^ 3 * s ^ c)

end Pke.Kdm
