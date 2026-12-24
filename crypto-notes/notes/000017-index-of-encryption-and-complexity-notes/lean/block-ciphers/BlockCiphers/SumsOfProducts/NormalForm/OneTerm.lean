import BlockCiphers.SumsOfProducts.NormalForm.FewQuestionsOnWindows
import Foundations.PolyTime.Circuit.Advice
import Foundations.PolyTime.Program.Fold

/-! # A normal form with at most one non-zero term at each input

The statement is `Pke.NfStatement` with one more clause. The bounds are the same, and the proof uses the same lemmas: a
term is a product of tests that compare a guess with the answers to a list of questions, and only the true answers pass. -/

open scoped Classical

noncomputable section

namespace Pke

/-- `NfData.Spec`, and for each input at most one index ν has all its factors equal to 1. -/
def NfData.OneTermSpec {X : Type} [Fintype X] {l s : ℕ} (d : NfData X l s) (r n m ny h S : ℕ) : Prop :=
  ∀ (Y : Type) [Fintype Y], Fintype.card Y ≤ ny → ∀ f : (X → F2) × (Y → F2) → F2, InW f r n m →
    ∃ χ : (Fin h → F2) → Fin l → (Fin s → F2) × (Y → F2) → F2, (∀ ν j, HasProg (χ ν j) S) ∧
      (∀ x y, f (x, y) = ∑ ν, ∏ j, χ ν j (d.window j x, y)) ∧
      ∀ x y ν ν', (∀ j, χ ν j (d.window j x, y) = 1) → (∀ j, χ ν' j (d.window j x, y) = 1) → ν = ν'

/-- `NfStatement` with `OneTermSpec` in place of `Spec`. -/
def OneTermStatement : Prop :=
  ∀ r A : ℕ, ∃ e t₀ : ℕ, 0 < e ∧ ∀ t ≥ t₀, ∀ (X : Type) [Fintype X], t ≤ Fintype.card X → Fintype.card X ≤ t ^ A →
    ∃ s : ℕ, s ^ e * t ≤ Fintype.card X ^ e ∧
      ∃ d : NfData X t s, d.OneTermSpec r (t ^ A) t (t ^ A) (t ^ 2) (2 ^ t ^ 3)

namespace OneTerm

open Pke.Unif Pke.NormalForm Pke.UNormalForm Module

/-- Tests that only the true answers pass give a sum of products with at most one non-zero term. -/
theorem of_tests {Ω β New Lx : Type} [Bits β] [Fintype New] [DecidableEq New] [Fintype Lx] [Nonempty Lx] {h S : ℕ}
    (card : Fintype.card New ≤ h) (v : Lx → Ω → β) (q : Ω → New → F2) (Φ : (New → F2) → F2)
    (ψ : (New → F2) → Lx → β → F2) (prog : ∀ ν l, HasProg (ψ ν l) S)
    (pass : ∀ x ν, ∏ l, ψ ν l (v l x) = if ν = q x then 1 else 0) :
    ∃ χ : (Fin h → F2) → Lx → β → F2, (∀ ν l, HasProg (χ ν l) (S + 1)) ∧
      (∀ x, Φ (q x) = ∑ ν, ∏ l, χ ν l (v l x)) ∧
      ∀ x ν ν', (∀ l, χ ν l (v l x) = 1) → (∀ l, χ ν' l (v l x) = 1) → ν = ν' := by
  classical
  obtain ⟨φ⟩ : Nonempty (New ↪ Fin h) := Function.Embedding.nonempty_of_card_le (by simpa using card)
  let c (ν : Fin h → F2) : F2 := if ν = Function.extend φ (fun i => ν (φ i)) 0 then Φ (fun i => ν (φ i)) else 0
  have back (μ : New → F2) : (fun i => Function.extend φ μ 0 (φ i)) = μ := funext fun i => φ.injective.extend_apply ..
  have pos : Fintype.card Lx ≠ 0 := Fintype.card_ne_zero
  have term (x ν) : ∏ l, ψ (fun i => ν (φ i)) l (v l x) * c ν =
      if ν = Function.extend φ (q x) 0 then Φ (q x) else 0 := by
    have pw : c ν ^ Fintype.card Lx = c ν := by rcases F2.eq_zero_or_one (c ν) with h | h <;> simp [h, pos]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, pw, pass]
    by_cases e : ν = Function.extend φ (q x) 0
    · have e' : (fun i => ν (φ i)) = q x := by rw [e]; exact back _
      have : c ν = Φ (q x) := by
        show (if ν = Function.extend φ (fun i => ν (φ i)) 0 then Φ (fun i => ν (φ i)) else 0) = _
        rw [e', ite_eq_left e]
      rw [ite_eq_left e', ite_eq_left e, this, one_mul]
    · rw [ite_eq_right e]
      by_cases e' : (fun i => ν (φ i)) = q x
      · have : c ν = 0 := by
          show (if ν = Function.extend φ (fun i => ν (φ i)) 0 then Φ (fun i => ν (φ i)) else 0) = _
          rw [e', ite_eq_right e]
        rw [this, mul_zero]
      · rw [ite_eq_right e', zero_mul]
  have only (x ν) (all : ∀ l, ψ (fun i => ν (φ i)) l (v l x) * c ν = 1) : ν = Function.extend φ (q x) 0 := by
    by_contra e
    have := term x ν
    rw [ite_eq_right e, Finset.prod_eq_one fun l _ => all l] at this
    exact one_ne_zero this
  refine ⟨fun ν l y => ψ (fun i => ν (φ i)) l y * c ν,
    fun ν l => (prog _ l).mul (IsAffine.hasProg (by fun_prop)), fun x => ?_,
    fun x ν ν' a b => (only x ν a).trans (only x ν' b).symm⟩
  simp only [term]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

theorem oneTermStatement : OneTermStatement := by
  intro r A
  obtain ⟨H, hH⟩ : ∃ H, H = 4 * (A + 1) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (5 * H + 2) * r := ⟨_, rfl⟩
  obtain ⟨a₀, g, C, Λ, c, w, hw, hg, h⟩ := exists_questions.{0} hH hk (b := 4) (by norm_num)
  obtain ⟨D, A', h⟩ := h (8 * c)
  obtain ⟨t₀, h⟩ := h (2 ^ (8 * c))
  refine ⟨(8 * c + 1) * (2 * (2 * (k + 1))), t₀, by positivity, fun t ht X _ lower upper => ?_⟩
  classical
  let _ := Coded.ofFinite X
  have hX : Listed (fun _ : Unit => Unif.Tree.nil) fun _ => X := .const _
  have hT : PTime (fun _ : Unit => Unif.Tree.nil) fun _ => t := .const _
  obtain ⟨u, l, S, Wn, _, _, _, Win, -, hWin, shape, h⟩ :=
    h (fun _ : Unit => .nil) (fun _ => t) (fun _ => X) hT hX (.const _) fun _ => ⟨ht, lower⟩
  have sc (a) := (shape a).1
  have hrank (V : Submodule F2 (X → F2)) : finrank F2 V ≤ Fintype.card X :=
    V.finrank_le.trans_eq (finrank_fintype_fun_eq_card F2)
  have hall (a) (x) : finrank F2 (Win a x) ^ (8 * c + 1) * u a ≤ Fintype.card X ^ (8 * c + 1) := by
    obtain ⟨-, large, -, hc, hS, -⟩ := shape a
    obtain ⟨l', 𝓖, j, ⟨hl, -, hB, hz⟩, eq⟩ := hWin.exists_family a x
    have : 1 ≤ w ^ a₀ := Nat.one_le_pow _ _ (Nat.zero_lt_of_lt hw)
    exact pow_mul_le_mono (pow_mul_le_of_window hw hg hz hS (hc.trans (by gcongr)) large
      (eq ▸ hB.finrank_window (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.zero_lt_of_lt hw)) j)) (hrank _) (by omega)
  obtain ⟨s, hs, max, d, hd, vw, hvw, reads⟩ := exists_nfData hX hWin.listed hWin.span hT fun a =>
    (shape a).2.2.2.2.2.trans (sc a).windows
  refine ⟨s (), ?_, d (), fun Y _ few f hf => ?_⟩
  · obtain ⟨w, eq⟩ := max ()
    exact eq ▸ pow_mul_le_of_le_pow (hall () w) (sc ()).upper
  let _ := Coded.ofFinite Y
  obtain ⟨e, he⟩ := exists_uW (f := fun _ : Unit => f) fun _ => hf
  have hφ : PTree e fun _ : Unit => Unif.Tree.nil := .const _
  have hX' := hX.pull id hφ
  have hT' := hT.pull id hφ
  obtain ⟨hY, New, _, _, q, hask, Φ, -, hΦ⟩ := h e id hφ _ (fun _ => Y) (fun _ => Unit) (fun _ _ x => x) (fun _ x => x) hX'
    (by ptime) (by ptime) (fun a => ⟨fun _ => ⟨(), rfl⟩, upper, few⟩) _ he
  let _ (a) := Classical.decEq (New a)
  replace hask := hask.mono le_rfl (fun a => (sc _).inputs) (fun a => (sc _).gates _ le_rfl) fun a => (sc _).answers
  have pos : 0 < t := (sc ()).pos.trans_le (sc ()).le
  have : Nonempty (Fin t) := ⟨⟨0, pos⟩⟩
  have hs' := hs.pull id hφ
  have hv := uViews_halves (w := fun a l x => (d a).window l x) hX' hY (.fin hT') (by ptime) 
    (hd.pull _ (PTree.ext_map (e := fun _ : Unit => Unif.Tree.nil) (φ := id) hφ fun _ => Fin t))
  have hvw' := (hvw.pull id hφ).unlam
  obtain ⟨win, Q, hwin, hQ, guess⟩ := hask.exists_tests
  have hN := hask.listed
  have hv' := hv.pull _ (ptree_ext (ι := fun a => New a → F2))
  obtain ⟨ψ, hψ, eq⟩ := hv'.tests (pos := fun p i => vw p.1 (win p.1 i)) (Q := fun p => Q p.1 p.2) (c := fun p => p.2)
    (s := fun _ => t ^ ((k + 1) * H + A' + (A + 1))) (m := fun _ => t ^ 2) (by ptime) (.const _) (by ptime)
    (hQ.mono le_rfl (fun _ => le_rfl) (fun _ => le_rfl) fun p => cellLift_le_viewSpan (reads _ _)
      (w := fun x => (d _).window (vw _ _) x) (cell := fun _ => id) (fun _ => by fun_prop) fun _ _ => rfl) (by ptime)
  obtain ⟨χ, hχ, sum, one⟩ := of_tests (hask.2.1 ()) (S := Fintype.card (New ()) *
      (progSize (len ((Fin (s ()) → F2) × (Y → F2))) D (t ^ 2) (t ^ ((k + 1) * H + A' + (A + 1))) (r + 1) + 1))
    (fun l (z : X ⊕ Y → F2) => ((d ()).window l (halves z).1, (halves z).2)) (fun z i => q () i z) (Φ ())
    (fun ν => ψ ⟨(), ν⟩ fun i => i.elim) (fun ν l => hψ.hasProg ⟨⟨(), ν⟩, fun i => i.elim, l⟩) fun z ν => by
      have a := eq ⟨(), ν⟩ z
      rw [Fintype.sum_unique] at a
      have b := guess () z fun μ => if ν = μ then 1 else 0
      simp only [mul_ite, mul_one, mul_zero] at b
      simp_rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)] at b
      refine Eq.trans ?_ (a.symm.trans b.symm)
      exact Finset.prod_congr rfl fun l _ => congrArg (fun μ => ψ ⟨(), ν⟩ μ l _) (funext fun i => i.elim)
  refine ⟨χ, fun ν j => (hχ ν j).mono (le_trans ?_ ((sc ()).programs (s () + Fintype.card Y) ?_)),
    fun x y => (hΦ () (Sum.elim x y)).trans (sum (Sum.elim x y)), fun x y => one (Sum.elim x y)⟩
  · have := Nat.mul_le_mul_right
      (progSize (s () + Fintype.card Y) D (t ^ 2) (t ^ ((k + 1) * H + A' + (A + 1))) (r + 1) + 1) (hask.2.1 ())
    simp only [len_prod, len_fun, len_F2, mul_one, Fintype.card_fin]
    nlinarith
  · obtain ⟨w, eq⟩ := max ()
    exact (Nat.add_le_add ((eq.trans_le (hrank _)).trans upper) few).trans_eq (two_mul _).symm

end OneTerm

end Pke
