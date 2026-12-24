import KRW.Certificates.Either
import KRW.Certificates.Tests
import KRW.Inversion.AverageCase

/-!
# A successful attacker is a certificate of unsatisfiability (Sections 12.2 and 12.3)

Attach to a hard instance a proof that it is valid or that `A a` holds. If `A a` fails, the proofs are sound, and the conjecture
will supply a cheap formula that solves the instances. If `A a` holds, the proofs are of no help and there is no such formula.
The argument is made once, for any problem that is hard on average, and serves Sections 12, 13 and 14.
-/

noncomputable section

namespace KRW

open Complexity

namespace EitherProof

variable {α σ : Type} [Bits α] [Bits σ] {M : Measure} {A : α → Prop} {valid : σ → Prop} {c d η η' : ℝ}
  (P : EitherProof M A valid c d η)

/-- A random instance with an honest proof attached, as a function of `a`. -/
def attach (μ : Law σ) : RandomizedMap c α (σ × (Fin P.length → Bool)) :=
  μ.bind fun s => (P.prove s).map fun φ => ⟨fun a => (s, φ.1 a), .prod (.const φ.2.nonneg s) φ.2⟩

theorem accepts_attach {μ : Law σ} {a : α} {x : σ × (Fin P.length → Bool)} (hμ : ∀ s ∈ μ.support, valid s)
    (hx : x ∈ ((P.attach μ).on a).support) : x.1 ∈ μ.support ∧ P.Accepts a x := by
  simp only [RandomizedMap.on, attach, Law.mem_support_map, Law.mem_support_bind] at hx
  obtain ⟨_, ⟨s, hs, φ, hφ, rfl⟩, rfl⟩ := hx
  exact ⟨hs, P.complete s (hμ s hs) φ hφ a⟩

/-- **Lemma 12.8.** If `A a` holds, the proofs could have been made without looking behind the instance, so they do not help to
solve it. -/
theorem attach_indist {μ ν : Law σ} {a : α} {d' : ℝ} (hd : d' ≤ d) (ha : A a) (hμ : ∀ s ∈ μ.support, valid s)
    (hν : ∀ s ∈ ν.support, valid s) (hard : M.Indist (d' + c) η' μ ν) :
    M.Indist d' (η + η' + η) ((P.attach μ).on a) ((P.attach ν).on a) := by
  obtain ⟨S, hS⟩ := P.simulate a ha
  have simulated {μ : Law σ} (h : ∀ s ∈ μ.support, valid s) :
      M.Indist d' η ((P.attach μ).on a) (μ.bind fun s => S.map fun φ => (s, φ.1 s)) :=
    Measure.Indist.bind μ fun s hs => ((hS s (h s hs)).map (φ := fun π => (s, π)) .proj).mono (hd.trans (sub_zero d).ge) le_rfl
  have middle := hard.randomMap S (φ := fun φ s => (s, φ.1 s)) fun φ =>
    .prod ((Measure.Computes.proj .id).mono φ.2.nonneg) φ.2.of_depth
  exact ((simulated hμ).trans (middle.mono (by linarith) le_rfl)).trans (simulated hν).symm

/-- If the instances can be solved cheaply whenever the attached proofs are sound, then a formula that solves them certifies
that `A a` fails. -/
theorem certifiable_not {N k : ℕ} {A : (Fin N → Bool) → Prop} {value : σ → Prop} {d' : ℝ} (P : EitherProof M A valid c d' (1 / 8))
    (hard : M.HardOnAverage (d + c) (1 / 2) valid value)
    (shallow : ∀ accepts : σ × (Fin P.length → Bool) → Prop, M.Decides c accepts → (∀ x, accepts x → valid x.1) →
      M.Decides d fun x => accepts x ∧ value x.1)
    (secure : d ≤ d') (hd : d ≤ k) (hN : N ≤ 2 ^ k) (short : len (σ × (Fin P.length → Bool)) ≤ 2 ^ k) :
    Certifiable (8 * k + 51 + c) fun a => ¬ A a := by
  obtain ⟨μ, support, indist⟩ := hard
  have d0 : 0 ≤ d := (shallow (fun _ => False) (.const ((lg_nonneg _).trans P.short) _) nofun).nonneg
  refine certifiable_of_tests (M := M) (fun b => P.attach (μ b)) d0 hd hN short (fun a ha => ?unsatisfiable)
    fun a ha => ?satisfiable
  case unsatisfiable =>
    refine ⟨_, shallow (P.Accepts a) (P.cheap a) fun x h => (P.sound a x h).resolve_left ha, fun b x mem => ?_⟩
    obtain ⟨hx, accepted⟩ := P.accepts_attach (μ := μ b) (fun s h => (support b s h).1) mem
    exact (and_iff_right accepted).trans (support b x.1 hx).2
  case satisfiable =>
    exact (P.attach_indist secure (not_not.1 ha) (fun s h => (support true s h).1) (fun s h => (support false s h).1) indist).mono
      le_rfl (by norm_num)

end EitherProof

/-- Let `value` be hard on average over the valid inputs. Suppose that nevertheless, whenever a cheap and sound proof of
validity is attached to the input, the total function "the proof is accepted, and the value is 1" has a formula of cost `d`. Then
such formulas certify the negation of any certifiable statement. -/
theorem complementable_of_shallow : ∃ C : ℕ, ∀ (M : Measure) (σ : Type) [Bits σ] [Readable σ] (valid value : σ → Prop) (u : ℕ)
    (ℓ d : ℝ), 1 ≤ ℓ → u ≤ ℓ → lg (len σ) ≤ ℓ → Certifiable ℓ valid → d + C * ℓ ≤ Δ M u →
    M.HardOnAverage (d + C * ℓ) (1 / 2) valid value →
    (∀ (n : ℕ) (accepts : σ × (Fin n → Bool) → Prop), lg (len (σ × (Fin n → Bool))) ≤ C * ℓ → M.Decides (C * ℓ) accepts →
      (∀ x, accepts x → valid x.1) → M.Decides d fun x => accepts x ∧ value x.1) →
    Complementable ℓ (C * (d + ℓ)) := by
  obtain ⟨C, inversion⟩ := invert_indist
  refine ⟨4 * C + 850, fun M σ _ _ valid value u ℓ d one hu hσ certifiable deep hard shallow N A hN hA => ?_⟩
  have hk := Nat.le_ceil ℓ
  obtain ⟨P⟩ := nonempty_eitherProof (η := 1 / 8) (hA.mono hk) (certifiable.mono hk) (by simpa using le_two_pow_ceil hN)
    (le_two_pow_ceil hσ) (le_two_pow_ceil ((lg_two_pow u).trans_le hu))
    ((inversion M u 8 (by norm_num)).mono le_rfl (by norm_num))
  have hc : ℓ ≤ 11 * ⌈ℓ⌉₊ + 65 ∧ 11 * ⌈ℓ⌉₊ + 65 ≤ 87 * ℓ := by
    constructor <;> linarith only [one, hk, Nat.ceil_lt_add_one (zero_le_one.trans one)]
  generalize (11 * ⌈ℓ⌉₊ + 65 : ℝ) = c at P hc
  have loss : 0 ≤ C * (u + lg 8) := by positivity
  have room : c + 1 + C * (u + lg 8) ≤ (4 * C + 850 : ℕ) * ℓ := by
    have three : lg 8 = 3 := by simpa using lg_two_pow 3
    have := mul_le_mul_of_nonneg_left (show u + lg 8 ≤ 4 * ℓ by linarith only [three, hu, one]) (C.cast_nonneg (α := ℝ))
    push_cast
    linarith only [this, hc.2, one]
  have short : lg (len (σ × (Fin P.length → Bool))) ≤ c + 1 := by simpa using lg_add_le (hσ.trans hc.1) P.short
  have solved (accepts) (h : M.Decides c accepts) :=
    shallow P.length accepts (by linarith only [short, room, loss]) (h.mono (by linarith only [room, loss]))
  have d0 : 0 ≤ d := (solved (fun _ => False) (.const ((lg_nonneg _).trans P.short) _) nofun).nonneg
  refine (P.certifiable_not (k := ⌈d + c + 1⌉₊) (hard.mono (by linarith only [room, loss]) le_rfl) solved
    (by linarith only [room, deep]) (le_trans (by linarith only [hc.1, one]) (Nat.le_ceil _))
    (le_two_pow_ceil (by linarith only [hN, hc.1, d0])) (le_two_pow_ceil (by linarith only [short, d0]))).mono ?_
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ d + c + 1 by linarith only [d0, hc.1, one])
  push_cast
  linarith only [ceil, hc.2, one, d0, mul_nonneg C.cast_nonneg (add_nonneg d0 (zero_le_one.trans one))]

end KRW
