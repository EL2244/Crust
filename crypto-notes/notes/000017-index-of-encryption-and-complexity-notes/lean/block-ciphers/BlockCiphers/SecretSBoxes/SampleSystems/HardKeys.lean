import BlockCiphers.SecretSBoxes.SampleSystems.Minimax
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys

/-! From hardness in the worst case over the key to one hard distribution of keys. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke KeySearch SampleTests Finset Classical Pke.Keys

theorem mx_get {α : Type} (l : List α) (f : α → ℕ) : mx_tot l f = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => exact (sum_eq_zero fun i _ => i.elim0).symm
  | cons a l ih =>
    have e : mx_tot (a :: l) f = f a + mx_tot l f := by simp only [mx_tot, List.map_cons, List.sum_cons]
    rw [e, ih]
    exact (Fin.sum_univ_succ fun i : Fin (l.length + 1) => f ((a :: l).get i)).symm

theorem mx_pr {Ω Y : Type} [Fintype Ω] [Nonempty Ω] [Fintype Y] [Nonempty Y] (P : Ω → Y → Prop) :
    ((unif (Ω × Y)).pr fun p => P p.1 p.2) = ((∑ ω, (univ.filter (P ω)).card : ℕ) : ℝ) / ((Fintype.card Y * Fintype.card Ω : ℕ) : ℝ) := by
  rw [pr_unif_prod, ex_unif, Fintype.expect_eq_sum_div_card, sum_congr rfl fun ω _ => pr_unif Y (P ω), ← sum_div, div_div, Nat.cast_sum, Nat.cast_mul]

theorem mx_abs {Ky Y α : Type} [Fintype Ky] [Finite Y] [Nonempty Y] (k₀ : Ky) (E : α → Ky → Y → Prop) (Good : α → Prop) {z : ℕ}
    (hK : Fintype.card Ky ≤ 2 ^ 2 ^ z) (H : ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (κ : Ω → Ky), ∃ A, Good A ∧ 5 / 8 < (unif (Ω × Y)).pr fun p => E A (κ p.1) p.2) :
    ∃ As : V (z + 11) → α, (∀ v, Good (As v)) ∧ ∀ k, 9 / 16 ≤ (unif (V (z + 11) × Y)).pr fun p => E (As p.1) k p.2 := by
  have := Fintype.ofFinite Y
  have p0 := Nat.two_pow_pos z
  have Q0 : 0 < Fintype.card Y := Fintype.card_pos
  obtain ⟨L, all, hL⟩ : ∃ L : List Ky, (∀ a, a ∈ L) ∧ L.length ≤ 2 ^ (2 * 2 ^ z - 1) :=
    ⟨univ.toList, fun a => mem_toList.2 (mem_univ a), by rw [length_toList, card_univ]; exact pbu _ hK⟩
  obtain ⟨l, len, good, up⟩ := mx_minimax L all k₀ hL (fun A a => (univ.filter (E A a)).card) (Q := Fintype.card Y) (s := 4) Q0 (by decide)
    (fun A a => card_le_univ _) Good fun w hw => by
      have cd : Fintype.card (Σ i : Fin L.length, Fin (w (L.get i))) = mx_tot L w := by
        rw [mx_get, Fintype.card_sigma]; exact sum_congr rfl fun i _ => Fintype.card_fin _
      have : Nonempty (Σ i : Fin L.length, Fin (w (L.get i))) := Fintype.card_pos_iff.1 (cd ▸ hw)
      obtain ⟨A, gA, h⟩ := H (Σ i : Fin L.length, Fin (w (L.get i))) fun ω => L.get ω.1
      refine ⟨A, gA, ?_⟩
      have sm : (∑ ω : Σ i : Fin L.length, Fin (w (L.get i)), (univ.filter (E A (L.get ω.1))).card) =
          mx_tot L fun a => w a * (univ.filter (E A a)).card := by
        rw [mx_get, Fintype.sum_sigma]
        exact sum_congr rfl fun i _ => by
          show (∑ _t : Fin (w (L.get i)), (univ.filter (E A (L.get i))).card) = _
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have pos : (0 : ℝ) < ((Fintype.card Y * mx_tot L w : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos Q0 hw
      have h := h.le
      rw [mx_pr fun ω : Σ i : Fin L.length, Fin (w (L.get i)) => E A (L.get ω.1), sm, cd, div_le_div_iff₀ (by norm_num) pos] at h
      have h2 : 5 * (Fintype.card Y * mx_tot L w) ≤ (mx_tot L fun a => w a * (univ.filter (E A a)).card) * 8 := by exact_mod_cast h
      rw [mul_assoc]
      omega
  have cd : Fintype.card (V (z + 11)) = l.length := by
    have e : 2 * 2 ^ z - 1 + 1 = 2 * 2 ^ z := by omega
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [len, e, pow_add]; omega
  let e : V (z + 11) ≃ Fin l.length := Fintype.equivOfCardEq (by rw [cd, Fintype.card_fin])
  refine ⟨fun v => l.get (e v), fun v => good _ (List.get_mem _ _), fun k => ?_⟩
  have l0 : 0 < l.length := cd ▸ Fintype.card_pos
  have pos : (0 : ℝ) < ((Fintype.card Y * l.length : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos Q0 l0
  have sm := Equiv.sum_comp e fun i => (univ.filter (E (l.get i) k)).card
  have h := up k
  rw [mx_get, mul_assoc] at h
  rw [mx_pr fun v : V (z + 11) => E (l.get (e v)) k, sm, cd, div_le_div_iff₀ (by norm_num) pos]
  have h2 : 9 * (Fintype.card Y * l.length) ≤ (∑ i : Fin l.length, (univ.filter (E (l.get i) k)).card) * 16 := by omega
  exact_mod_cast h2

theorem hardKeysStep : HardKeysStep := ⟨20, fun Ky X T J I _ _ _ _ _ _ u w F K z M s ok hF => by
  by_contra no
  obtain ⟨k₀, h₀⟩ := hF (fun _ => 0) (IsProj.const _).hasCirc
  obtain ⟨j, ⟨b⟩⟩ : ∃ _ : J, Nonempty (Fin u) := by
    by_contra n2
    have c0 : (0 : Sw J u → F2) = F.c k₀ := funext fun ι => (ite_eq_left fun p => by
      have e : ι.2.1 = ι.2.2 := Prod.ext (funext fun t => absurd ⟨ι.1, ⟨t⟩⟩ n2) (funext fun t => absurd ⟨ι.1, ⟨t⟩⟩ n2)
      rw [e]).symm
    have zero : ((unif (Fin (M + (z + 11)) → X)).pr fun _ => False) = 0 := by simp [Law.pr_eq]
    have one := Law.pr_not (unif (Fin (M + (z + 11)) → X)) fun _ => False
    have le := Law.pr_mono (unif (Fin (M + (z + 11)) → X)) (E := fun _ => ¬False) (E' := fun _ => (0 : Sw J u → F2) = F.c k₀) fun _ _ => c0
    have := le.trans_lt h₀
    rw [one, zero] at this
    linarith
  obtain ⟨As, good, hi⟩ := mx_abs k₀ (fun (A : (Fin M → T) → Sw J u → F2) k (x : Fin M → X) => A (fun i => F.txt k (x i)) = F.c k)
    (fun A => HasCirc A s) ok.cK fun Ω _ _ κ => by
      by_contra n2
      exact no ⟨Ω, inferInstance, inferInstance, κ, fun A hA => not_lt.1 fun l => n2 ⟨A, hA, l⟩⟩
  obtain ⟨e⟩ : Nonempty (Fin (z + 11) ⊕ Fin M ↪ Fin (M + (z + 11))) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  have p1 : IsProj fun o : J → (I → V u) × V w => (o j).1 (F.pos j).1 b := by fun_prop
  have c1 := HasCirc.pi_const (δ := fun _ : Fin (z + 11) => F2)
    (f := fun (t : Fin (M + (z + 11)) → T) (r : Fin (z + 11)) => (F.cut (t (e (.inl r))) j).1 (F.pos j).1 b) fun r =>
      p1.comp_circ (ok.circ.comp_proj (IsProj.apply (δ := fun _ : Fin (M + (z + 11)) => T) (e (.inl r))))
  have p2 : IsProj fun (t : Fin (M + (z + 11)) → T) (i : Fin M) => t (e (.inr i)) := by fun_prop
  have c2 := HasCirc.cases c1 fun v => (good v).comp_proj p2
  obtain ⟨k, hk⟩ := hF _ (c2.mono (by
    have c : Fintype.card (V u) ≤ 2 ^ z := by
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]; exact pbp ok.cu
    have c5 : Fintype.card (Sw J u) ≤ 2 ^ (5 * z) := by
      simp only [Fintype.card_prod]
      exact pbu _ (pbm ok.cJ (pbm (pbm c c) (pbm c c)))
    have l1 : len (Sw J u → F2) = Fintype.card (Sw J u) := by rw [len_fun, len_F2, mul_one]
    have l2 : len (Fin (z + 11) → F2) = z + 11 := by rw [len_fun, len_F2, mul_one, Fintype.card_fin]
    have l3 : Fintype.card (Fin (z + 11) → F2) = 2 ^ (z + 11) := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [l1, l2, l3, Fintype.card_fin]
    have p0 := Nat.two_pow_pos z
    have a0 : z + 11 ≤ 2 ^ (4 + z) := pbs 4 (c := 16) (by have := pbl (le_refl z); omega)
    have a1 := pbu (6 * z + 15) (pbm a0 (le_refl (2 ^ z)))
    have a2 := pbu (6 * z + 15) (pbm (le_refl (2 ^ (z + 11))) a0)
    have a3 := pbu (6 * z + 15) (pbm (le_refl (2 ^ (z + 11))) c5)
    have a4 := Nat.mul_le_mul_left s (pbp (show z + 11 ≤ 20 * z + 20 by omega))
    have top : 4 * 2 ^ (6 * z + 15) ≤ 2 ^ (20 * z + 20) := pbu _ (pbs (x := 6 * z + 15) 2 (c := 4) le_rfl)
    have x : 2 ^ (z + 11) * (s + (z + 11) + 2 * Fintype.card (Sw J u)) =
      s * 2 ^ (z + 11) + 2 ^ (z + 11) * (z + 11) + 2 * (2 ^ (z + 11) * Fintype.card (Sw J u)) := by ring
    rw [x, add_mul s 1, one_mul]
    generalize 2 ^ (z + 11) * (z + 11) = y1 at *
    generalize (z + 11) * 2 ^ z = y2 at *
    generalize 2 ^ (z + 11) * Fintype.card (Sw J u) = y3 at *
    generalize s * 2 ^ (z + 11) = y4 at *
    generalize s * 2 ^ (20 * z + 20) = y5 at *
    generalize 2 ^ (20 * z + 20) = y6 at *
    generalize 2 ^ (6 * z + 15) = y7 at *
    omega))
  have u1 : (law fun x => (F.cut (F.txt k x) j).1 (F.pos j).1 b) = unif F2 :=
    (law_comp (ok.uni k j) fun p => p (F.pos j).1 b).trans
      ((law_comp (law_apply (K := fun _ : I => V u) (F.pos j).1) fun v => v b).trans (law_apply (K := fun _ : Fin u => F2) b))
  have u2 := so_pair (law_pi_unif (K := fun _ : Fin (z + 11) => X) (K' := fun _ => F2) fun _ => u1) (law_id (Ω := Fin M → X))
  have h := hi k
  rw [← u2, pr_law, ← law_bijective (Equiv.sumArrowEquivProdArrow (Fin (z + 11)) (Fin M) X).bijective, pr_law,
    ← so_restrict (Ω := X) e.injective, pr_law] at h
  exact absurd hk (not_lt.2 h)⟩

end BlockCiphers.SecretSBoxes
