import NoAdvice.Hint.Labels
import NoAdvice.Hint.Writing
import NoAdvice.Inverter.HardParities
import NoAdvice.Lpn.Samples

/-! # The hint problem from LPN

The hidden bits are an LPN secret and one more bit. The public string encrypts the selected labels under the secret, and
φ decrypts them. Given both labels, the selected one is an affine function of the secret, and LPN encrypts such
functions safely: their linear part can be moved into the equations. So the public string looks uniform and hides the
extra bit. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice.Lpn
open Pke Unif Finset

variable {K J : Type} [Fintype K] {M u : ℕ}

/-- The hidden bits. -/
def hidden (b : F2) (σ : K → F2) (v : Option K) : F2 := v.elim b σ

/-- Bit t of the label of v is encrypted M times. -/
abbrev Slot (K J : Type) (M : ℕ) : Type := (Option K × J) × Fin M

def encrypt (G : Option K → J → F2) (y : (Slot K J M → K → F2) × (Slot K J M → F2)) :
    (Slot K J M → K → F2) × (Slot K J M → F2) := (y.1, fun i => y.2 i + G i.1.1 i.1.2)

def decrypt (y : ((Slot K J M → K → F2) × (Slot K J M → F2)) × (Option K → F2)) (v : Option K) (t : J) : F2 :=
  majority fun l => y.1.2 ((v, t), l) + ∑ j, y.1.1 ((v, t), l) j * y.2 (some j)

/-- The encryption of the selected labels, made from both labels without the secret. -/
def forge [DecidableEq K] (b : F2) (Y : Option K → F2 → J → F2) (y : (Slot K J M → K → F2) × (Slot K J M → F2)) :
    (Slot K J M → K → F2) × (Slot K J M → F2) :=
  (fun i j => y.1 i j + if i.1.1 = some j then Y i.1.1 0 i.1.2 + Y i.1.1 1 i.1.2 else 0,
    fun i => y.2 i + Y i.1.1 (hidden b (fun _ => 0) i.1.1) i.1.2)

variable [Fintype J]

/-- Ciphertexts that are forged from LPN samples have the law of honest ones. -/
theorem law_forge [DecidableEq K] (b : F2) (Y : Option K → F2 → J → F2) :
    (law fun ω => forge (M := M) b Y (lpn (rareBit (u := u)) ω)) =
      law fun ω => encrypt (fun v => Y v (hidden b ω.2.1 v)) (lpn (rareBit (u := u)) ω) := by
  let shift (i : Slot K J M) (j : K) : F2 := if i.1.1 = some j then Y i.1.1 0 i.1.2 + Y i.1.1 1 i.1.2 else 0
  have moved := law_comp_fst (e := fun (_ : (K → F2) × (Slot K J M → V u)) A => A + shift)
    (fun _ => law_add_right shift) fun ω => encrypt (fun v => Y v (hidden b ω.2.1 v)) (lpn (rareBit (u := u)) ω)
  rw [← moved]
  refine law_congr fun ω => Prod.ext rfl (funext ?_)
  rintro ⟨⟨v, t⟩, l⟩
  cases v with
  | none => simp [forge, encrypt, lpn, hidden, shift]
  | some v =>
    simp only [forge, encrypt, lpn, hidden, shift, Pi.add_apply, add_mul (ω.1 _ _), sum_add_distrib, Option.some.injEq,
      ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, Option.elim_some]
    exact (by decide : ∀ (y : F2 → F2) (s n c : F2), s + n + y 0 = s + (y 0 + y 1) * c + n + y c)
      (fun b => Y (some v) b t) _ _ _

/-- Among 16 E ciphertexts, the noise rarely has the majority. -/
theorem pr_decrypt_ne (two : 2 ≤ u) (E : ℕ) (b : F2) (G : Option K → J → F2) (A σ) :
    ((unif (Slot K J (16 * E) → V u)).pr fun y => decrypt (encrypt G (lpn rareBit (A, σ, y)), hidden b σ) ≠ G) ≤
      Fintype.card (Option K × J) * (1 / 2 ^ E) := by
  refine le_trans (Law.pr_mono _
    (E' := fun y => ∃ p : Option K × J, (majority fun l => rareBit (y (p, l)) + G p.1 p.2) ≠ G p.1 p.2)
    fun y ne => not_forall.1 fun all => ne (funext₂ fun v t => ?_)) (Law.pr_exists_le_card_mul_const _ fun p => ?_)
  · simpa only [decrypt, encrypt, lpn, hidden, Option.elim_some,
      (by decide : ∀ s n g : F2, s + n + g + s = n + g)] using all (v, t)
  have vote := pr_majority_ne_le (ι := Fin (16 * E)) (X := fun _ (y : V u) => rareBit y + G p.1 p.2) (c := G p.1 p.2)
    (η := 1 / 4) (by norm_num) fun _ => by
      simp only [(by decide : ∀ b g : F2, b + g = g ↔ ¬b = 1), Law.pr_not, pr_rareBit]
      linarith [one_div_two_pow_le two]
  rw [← law_restrict (Prod.mk_right_injective (β := Fin (16 * E)) p), Fintype.card_fin] at vote
  exact vote.trans (one_sub_pow_le_half_pow (by norm_num) (by norm_num) E)

/-- Unless decryption fails, a puzzle is what the reduction forges from LPN samples. -/
theorem close_forged [DecidableEq K] (two : 2 ≤ u) (E : ℕ) (t : F2) : Close (Fintype.card (Option K × J) * (1 / 2 ^ E))
    (law fun p : ((F2 × (Option K → J → F2)) × _ × _ × (Slot K J (16 * E) → V u)) × (Option K → F2 → J → F2) =>
      ((encrypt p.1.1.2 (lpn rareBit p.1.2), plant₂
        (decrypt (encrypt p.1.1.2 (lpn rareBit p.1.2), hidden p.1.1.1 p.1.2.2.1)) (hidden p.1.1.1 p.1.2.2.1) p.2),
        p.1.1.1 + t)) (law fun p : (F2 × (Option K → F2 → J → F2)) × _ =>
          ((forge (M := 16 * E) p.1.1 p.1.2 (lpn (rareBit (u := u)) p.2), p.1.2), p.1.1 + t)) := by
  let W := (Slot K J (16 * E) → K → F2) × (K → F2) × (Slot K J (16 * E) → V u)
  have planted (c : Option K → F2) : (law fun p : (Option K → J → F2) × _ => plant₂ p.1 c p.2) = unif _ :=
    (law_prod_congr fun G => law_plant_eq_labels G c).trans (law_labels c)
  let σ : ((F2 × (Option K → J → F2)) × W) × (Option K → F2 → J → F2) ≃
      (F2 × W) × (Option K → J → F2) × (Option K → F2 → J → F2) :=
    ⟨fun p => ((p.1.1.1, p.1.2), p.1.1.2, p.2), fun p => (((p.1.1, p.2.1), p.1.2), p.2.2), fun _ => rfl, fun _ => rfl⟩
  let F (p : (F2 × W) × (Option K → F2 → J → F2)) :=
    ((encrypt (fun v => p.2 v (hidden p.1.1 p.1.2.2.1 v)) (lpn rareBit p.1.2), p.2), p.1.1 + t)
  have same :
      (law fun p : (F2 × (Option K → F2 → J → F2)) × W => ((forge p.1.1 p.1.2 (lpn rareBit p.2), p.1.2), p.1.1 + t)) =
      _ := (law_prod_congr (Y := fun p : (F2 × _) × W => F ((p.1.1, p.2), p.1.2))
        fun ξ => law_comp_congr (law_forge ξ.1 ξ.2) fun y => ((y, ξ.2), ξ.1 + t)).trans ((law_right_comm _).trans
          ((law_equiv σ _).trans (law_comp_snd (fun p : F2 × W => planted (hidden p.1 p.2.2.1)) F)).symm)
  rw [same]
  refine (Close.of_bad (unif (((F2 × (Option K → J → F2)) × W) × (Option K → F2 → J → F2))) (f := fun _ => .pure _)
    (g := fun _ => .pure _)
    (fun p (good : ¬decrypt (encrypt p.1.1.2 (lpn rareBit p.1.2), hidden p.1.1.1 p.1.2.2.1) ≠ p.1.1.2) => ?_)).mono ?_
  · rw [Classical.not_not.1 good]
    simp [F, σ, plant₂]
  · rw [pr_unif_fst fun p : (F2 × (Option K → J → F2)) × W =>
      decrypt (encrypt p.1.2 (lpn rareBit p.2), hidden p.1.1 p.2.2.1) ≠ p.1.2]
    refine (pr_unif_prod _).trans_le (Law.ex_le_const _ fun ξ => ?_)
    refine (pr_unif_prod _).trans_le (Law.ex_le_const _ fun A => ?_)
    refine (pr_unif_prod _).trans_le (Law.ex_le_const _ fun s => ?_)
    dsimp only
    exact pr_decrypt_ne two E ξ.1 ξ.2 A s

variable {q C : ℕ} {T : ℕ → ℕ}

/-- The puzzle that is made from LPN hides its bit (Lemma 14.2(c)). -/
theorem hardOnAverage {α : Type} [HasInput α] {e : α → Unif.Tree} {u N : α → ℕ} (h : LpnSecure q C T) (hT : Regime T)
    (budget : WithinBudget T u) (hu : LogSize e u) (hN : PTime e N)
    (sizes : ∀ a, 2 ≤ u a ∧ Nat.card (Slot (V (q * u a)) (Fin (N a)) (16 * 2 ^ u a)) ≤ 2 ^ (q * u a * C)) :
    HardOnAverage e (fun a => decrypt (K := V (q * u a)) (J := Fin (N a)) (M := 16 * 2 ^ u a)) fun _ => none := by
  have unknowns := (hu.const_mul q).cube
  have := hu.two_pow
  have := hu.ptime
  have slots : Listed e fun a => Slot (V (q * u a)) (Fin (N a)) (16 * 2 ^ u a) := by ptime
  have secure := h u _ hu budget slots sizes
  refine ⟨fun a => (F2 × (Option (V (q * u a)) → V (N a))) ×
    (Slot (V (q * u a)) (Fin (N a)) (16 * 2 ^ u a) → V (q * u a) → F2) × (V (q * u a) → F2) ×
    (Slot (V (q * u a)) (Fin (N a)) (16 * 2 ^ u a) → V (u a)), inferInstance, inferInstance, inferInstance,
    fun a ω => (encrypt ω.1.2 (lpn rareBit ω.2), hidden ω.1.1 ω.2.2.1), by ptime,
    by unfold encrypt lpn rareBit hidden; dsimp only; ptime, ?_⟩
  refine Unpredictable.of_secure (fun _ => unif _) fun t =>
    Secure.trans (.of_close (fun a => ?_) ((budget.negligible hT e).mul
      (PTime.fintypeCard (ι := fun a => Option (V (q * u a)) × Fin (N a)) (by ptime)).pbound))
    ((Secure.step (Y := fun _ y => y) secure
      (fun a (ξ : F2 × (Option (V (q * u a)) → F2 → V (N a))) y => ((forge ξ.1 ξ.2 y, ξ.2), ξ.1 + t)) (by ptime)
      (by unfold forge hidden; ptime)).trans (.of_eq fun a => ?_))
  · exact close_forged (sizes a).1 _ t
  · exact law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun y => ((y.2 + t, y.1.2), forge (y.2 + t) y.1.2 y.1.1),
      fun _ => by simp only [forge, add_assoc, CharTwo.add_self_eq_zero, add_zero],
      fun _ => by simp only [forge, add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩)

/-- **LPN gives a hard hint problem,** whose labels are polynomially longer than the secret. -/
theorem exists_hint (pos : 0 < q) :
    ∃ F C₀, 0 < F ∧ ∀ {C T}, C₀ ≤ C → LpnSecure q C T → Regime T →
      ∀ {α : Type} [HasInput α] {e : α → Unif.Tree} {y : α → ℕ},
      LogSize e y → (∀ a, 2 * F ≤ y a) → WithinBudget T (fun a => y a / F) → HasHint e y := by
  have hu : LogSize (fun u : ℕ => enc (2 ^ u)) fun u => u := .of_two_pow PTree.self
  have := hu.two_pow
  have := (hu.const_mul q).cube
  have hI := this.option
  obtain ⟨len, s, code, g, hlen, hs, hcode, circuit, same⟩ := exists_circuit_on_codes (e := fun u : ℕ => enc (2 ^ u))
    (R := fun u => Option (V (q * u)) → Fin (16 * 2 ^ u) → (V (q * u) → F2) × F2)
    (fun _ x v => majority fun l => (x.1 v l).2 + ∑ j, (x.1 v l).1 j * x.2 (some j)) (by ptime) hI
    (by unfold majority; ptime)
  obtain ⟨c, poly⟩ := (hlen.pbound.add hs).add (PTime.fintypeCard hI).pbound
  refine ⟨2 * c + 1, 4 * c + 7, Nat.succ_pos _, fun {C T} many h hT α _ e y hy long budget => ?_⟩
  have hv := hy.div_const (2 * c + 1)
  have two (a) : 2 ≤ y a / (2 * c + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2 (long a)
  have upper (a) := Nat.lt_mul_div_succ (y a) (show 0 < 2 * c + 1 by omega)
  have lower (a) := Nat.div_mul_le_self (y a) (2 * c + 1)
  obtain ⟨u, eu⟩ : ∃ u : α → ℕ, ∀ a, y a / (2 * c + 1) = u a := ⟨_, fun _ => rfl⟩
  simp only [eu] at hv two upper lower budget
  have hp : PTree e fun a => enc (2 ^ u a) := hv.two_pow
  have := hv.two_pow
  have := (hv.const_mul q).cube
  refine (hardOnAverage h hT budget hv hy.two_pow fun a => ⟨two a, ?_⟩).hasHint
    (fun a ρ t => code (u a) fun v l => (ρ.1 ((v, t), l), ρ.2 ((v, t), l))) (circuit.pull u hp)
    (fun a ρ c v t => congrFun (same (u a) _ c) v) (fun a => (poly (u a)).trans ?_) hy.two_pow (hlen.pull u hp)
    (hI.pull u hp) .none (.lam (.fin hy.two_pow.weaken) (hcode.substAlong (f := code)
      (fun q : Σ _ : (Σ _, _), _ => u q.1.1) (hp.pull _ (ptree_ext.pull _ ptree_ext)) (by ptime)))
  · have one : 2 ^ (q * u a) + 1 ≤ 2 ^ (q * u a + 1) := by have := Nat.two_pow_pos (q * u a); omega
    have le : q * u a + 1 + y a + (4 + u a) ≤ q * u a * C := by
      have qu := Nat.le_mul_of_pos_left (u a) pos
      nlinarith [upper a, two a, Nat.mul_le_mul_left (q * u a) many, Nat.mul_le_mul_left c qu,
        Nat.mul_le_mul_left c (two a)]
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos le)
    rw [pow_add, pow_add _ _ (y a), pow_add 2 4]
    simpa using Nat.mul_le_mul_right (16 * 2 ^ u a) (Nat.mul_le_mul_right (2 ^ y a) one)
  · refine (Nat.pow_le_pow_left
      (show _ ≤ 2 ^ (u a + 2) by have := Nat.two_pow_pos (u a); rw [size_enc_nat, pow_add]; omega) c).trans
      ((pow_mul ..).ge.trans (Nat.pow_le_pow_right two_pos ?_))
    nlinarith [lower a, Nat.mul_le_mul_left c (two a)]

end NoAdvice.Lpn
