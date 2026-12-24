import BlockCiphers.SecretSBoxes.Notions
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys

/-! Lemmas on one round function of the Feistel network. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open LargeSBoxes (SBox)
open KeySearch (pbm pbu pbl pbp pbs)

variable {K u m : ℕ}
abbrev sp_D (K u : ℕ) : Type := Option (Fin K) × V u
def sp_rel (w : sp_D K u → F2) (p : Rw K u × V u) : F2 := w (none, p.2) + ∑ j, w (some j, p.1 j)
def sp_f (W : Fin K → Fin K → SBox u) (T : Fin K → SBox u) (x : Rw K u) : Rw K u := fun l => T l (∑ j, W l j (x j))

theorem sp_rel_add (w w' : sp_D K u → F2) (p : Rw K u × V u) : sp_rel (w + w') p = sp_rel w p + sp_rel w' p := by
  unfold sp_rel
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  exact (show ∀ a b c d : F2, a + b + (c + d) = a + c + (b + d) by decide) _ _ _ _

theorem sp_rel_circ : HasCirc (fun p : (Rw K u × V u) × (sp_D K u → F2) => sp_rel p.2 p.1) ((K + 1) * (2 ^ u * (u + 2) + 1)) := by
  have lk (o : Option (Fin K)) (a : (Rw K u × V u) × (sp_D K u → F2) → V u) (ha : IsProj a) :
      HasCirc (fun p : (Rw K u × V u) × (sp_D K u → F2) => p.2 (o, a p)) (2 ^ u * (u + 2)) :=
    (HasCirc.lookup (s := 0) (t := 0) (IsProj.hasCirc (f := fun (p : (Rw K u × V u) × (sp_D K u → F2)) (v : V u) => p.2 (o, v)) (by fun_prop))
      ha.hasCirc).mono (by simp)
  have a := lk none (fun p => p.1.2) (by fun_prop)
  have b := HasCirc.sum Finset.univ fun (j : Fin K) _ => lk (some j) (fun p => p.1.1 j) (by fun_prop)
  rw [len_F2, Finset.card_univ, Fintype.card_fin] at b
  exact (a.op (· + ·) b).mono (by rw [Nat.add_mul K 1]; omega)

theorem sp_wrong {W : Fin K → Fin K → SBox u} {T : Fin K → SBox u} (l : Fin K) (hT : Function.Injective (T l)) {q : Rw K u} {o : V u} (h : o ≠ sp_f W T q l) :
    ∃ w : sp_D K u → F2, (∀ x, sp_rel w (x, sp_f W T x l) = 0) ∧ sp_rel w (q, o) = 1 := by
  choose T' hT' using Finite.injective_iff_surjective.1 hT
  have li (v : V u) : T' (T l v) = v := hT (hT' _)
  have ne : ∃ b, T' o b ≠ (∑ j, W l j (q j)) b := by
    by_contra n
    refine h ((hT' o).symm.trans (congrArg (T l) (funext fun b => ?_)))
    by_contra e
    exact n ⟨b, e⟩
  obtain ⟨b, hb⟩ := ne
  refine ⟨fun d => d.1.elim (T' d.2 b) fun j => W l j d.2 b, fun x => ?_, ?_⟩
  · show T' (T l (∑ j, W l j (x j))) b + ∑ j, W l j (x j) b = 0
    rw [li, Finset.sum_apply]
    exact (show ∀ a : F2, a + a = 0 by decide) _
  · show T' o b + ∑ j, W l j (q j) b = 1
    rw [Finset.sum_apply] at hb
    exact F2.add_eq_one_iff.2 hb

theorem sp_learn (hi : HittingStep) (pk : SelectionStep) (so : LinearSystemStep) (re : RelationStep) : ∃ c, ∀ K u τ : ℕ, 2 ≤ K → u ≤ τ → K ≤ 2 ^ τ → ∃ m ≤ 2 ^ (c * τ + c),
    ∃ Z : (Fin m → Rw K u × Rw K u) × Rw K u → Rw K u, HasCirc Z (2 ^ (c * τ + c)) ∧
    ∀ (W : Fin K → Fin K → SBox u) (T : Fin K → SBox u), (∀ l j, Function.Injective (W l j)) → (∀ l, Function.Injective (T l)) →
      ((unif (Fin m → Rw K u)).pr fun x => ¬∀ q, Z (fun i => (x i, sp_f W T (x i)), q) = sp_f W T q) ≤ 1 / 32 := by
  obtain ⟨c, so⟩ := so
  refine ⟨6 * c + 20, fun K u τ K2 hu hK => ?_⟩
  have eg : (6 * c + 20) * τ + (6 * c + 20) = c * (4 * τ + 5) + c + (20 * τ + 20) + 2 * (c * τ) := by ring
  rw [eg]
  replace re (W : Fin K → SBox u) (t : V u → F2) (s : Fin K → V u → F2) (h1 : ∀ j, Function.Injective (W j))
      (h2 : ∃ x : Rw K u, t (∑ j, W j (x j)) ≠ ∑ j, s j (x j)) :
      1 / ((2 ^ (2 * u) : ℕ) : ℝ) ≤ (unif (Rw K u)).pr fun x => t (∑ j, W j (x j)) ≠ ∑ j, s j (x j) := by
    obtain ⟨n, rfl⟩ : ∃ n, K = n + 2 := ⟨K - 2, by omega⟩
    exact re n u W t s h1 h2
  have p0 := Nat.two_pow_pos τ
  have cV : Fintype.card (V u) = 2 ^ u := by simp
  have lV : len (V u) = u := by simp
  have cD : Fintype.card (sp_D K u) = (K + 1) * 2 ^ u := by rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, cV]
  have k1 : K + 1 ≤ 2 ^ (1 + τ) := pbs 1 (c := 2) (by omega)
  have d1 := pbu (2 * τ + 1) (pbm k1 (pbp hu))
  have d2 := pbu (2 * τ + 1) (pbl (le_refl τ))
  have p1 := Nat.two_pow_pos (2 * τ + 1)
  have d3 : τ + (K + 1) * 2 ^ u + 5 ≤ 2 ^ (3 + (2 * τ + 1)) := pbs 3 (c := 7) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ (2 * u) * (τ + (K + 1) * 2 ^ u + 5) := ⟨_, rfl⟩
  have m0 : m ≤ 2 ^ (4 * τ + 4) := hm ▸ pbu _ (pbm (pbp (show 2 * u ≤ 2 * τ by omega)) d3)
  have p2 := Nat.two_pow_pos (4 * τ + 4)
  have m1 : m + 1 ≤ 2 ^ (1 + (4 * τ + 4)) := pbs 1 (c := 2) (by omega)
  have cR : Fintype.card (Option (Fin m)) = m + 1 := by rw [Fintype.card_option, Fintype.card_fin]
  let α := Option (Fin m) → Rw K u × V u
  let Λ : α × (sp_D K u → F2) → Option (Fin m) → F2 := fun p r => sp_rel p.2 (p.1 r)
  let y : Option (Fin m) → F2 := fun r => r.elim 1 fun _ => 0
  have hΛ := HasCirc.pi_const (δ := fun _ : Option (Fin m) => F2) (f := Λ) fun r =>
    sp_rel_circ.comp_proj (f := fun p : α × (sp_D K u → F2) => (p.1 r, p.2)) (by fun_prop)
  have u2 : u + 2 ≤ 2 ^ (2 + τ) := pbs 2 (c := 3) (by have := pbl hu; omega)
  have u3 : 3 * u + 3 ≤ 2 ^ (3 + τ) := pbs 3 (c := 6) (by have := pbl hu; omega)
  have l1 := pbm (pbp hu) u2
  have l2 : 2 ^ u * (u + 2) + 1 ≤ 2 ^ (1 + (τ + (2 + τ))) := pbs 1 (c := 2) (by have := Nat.two_pow_pos (τ + (2 + τ)); omega)
  rw [cR] at hΛ
  replace hΛ := hΛ.mono (pbu (7 * τ + 9) (pbm m1 (pbm k1 l2)))
  obtain ⟨S, hS, sol⟩ := so α (sp_D K u) (Option (Fin m)) Λ (fun _ => y) _ (4 * τ + 5) (cD ▸ pbu _ d1) (cR ▸ pbu _ m1)
    (fun a w w' => funext fun r => sp_rel_add _ _ _) hΛ (IsProj.const y).hasCirc
  obtain ⟨P, hP, pick⟩ := pk (V u) (V u)
  rw [cV, lV] at hP
  let t : α → F2 := fun a => (if Λ (a, S a) = y then 1 else 0) + 1
  have ht := (HasCirc.eqTest (hS.share hΛ) ((IsProj.const y).hasCirc (s := 0))).op (· + ·) ((IsProj.const (1 : F2)).hasCirc (s := 0))
  rw [len_fun, cR, len_F2] at ht
  let β := (Fin m → Rw K u × Rw K u) × Rw K u
  let π : Fin K → V u → β → α := fun l o b r => r.elim (b.2, o) fun i => ((b.1 i).1, (b.1 i).2 l)
  have hπ (l : Fin K) (o : V u) : IsProj (π l o) := IsProj.pi fun r => by
    cases r with
    | none => show IsProj fun b : β => (b.2, o); fun_prop
    | some i => show IsProj fun b : β => ((b.1 i).1, (b.1 i).2 l); unfold β; fun_prop
  have hZ := HasCirc.pi_const (δ := fun _ : Fin K => V u) (f := fun (b : β) l => P (fun o => t (π l o b), fun o => o)) fun l =>
    hP.comp ((HasCirc.pi_const (δ := fun _ : V u => F2) (f := fun (b : β) o => t (π l o b)) fun o => ht.comp_proj (hπ l o)).prodMk
      ((IsProj.const (fun o : V u => o)).hasCirc (s := 0)))
  rw [cV, Fintype.card_fin] at hZ
  refine ⟨m, pbu _ m0, _, hZ.mono ?_, fun W T hW hT => ?_⟩
  · generalize c * (4 * τ + 5) + c = g
    have s1 : 2 ^ (7 * τ + 9) + 1 ≤ 2 ^ (1 + (7 * τ + 9)) := pbs 1 (c := 2) (by have := Nat.two_pow_pos (7 * τ + 9); omega)
    have s2 := pbu (7 * τ + 10 + g) (pbm s1 (le_refl (2 ^ g)))
    have s3 := pbu (7 * τ + 10 + g) (le_refl (2 ^ (7 * τ + 9)))
    have s4 := pbu (7 * τ + 10 + g) m1
    have s5 : (2 ^ (7 * τ + 9) + 1) * 2 ^ g + 2 ^ (7 * τ + 9) + 0 + 2 * ((m + 1) * 1) + 0 + 1 ≤ 2 ^ (3 + (7 * τ + 10 + g)) := pbs 3 (c := 5) (by omega)
    have s6 := pbu (8 * τ + 13 + g) (pbm (pbp hu) s5)
    have s7 := pbu (8 * τ + 13 + g) (pbm (pbp hu) u3)
    exact pbu _ (pbm hK (pbs 1 (c := 2) (x := 8 * τ + 13 + g) (by omega)))
  · have cW : Fintype.card (Fin K × (sp_D K u → F2)) ≤ 2 ^ (τ + (K + 1) * 2 ^ u) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, cD]
      exact pbm hK (by simp)
    have h := hi (Fin K × (sp_D K u → F2)) (Rw K u) (Fin m) (fun w x => w.2 (none, sp_f W T x w.1) ≠ ∑ j, w.2 (some j, x j)) (2 ^ (2 * u)) _ 5
      (Nat.two_pow_pos _) cW (by rw [Fintype.card_fin, hm]) fun w hw => re (W w.1) (fun v => w.2 (none, T w.1 v)) (fun j v => w.2 (some j, v)) (hW w.1) hw
    refine le_trans (Law.pr_mono _ fun x bad => ?_) (h.trans (by norm_num))
    by_contra good
    refine bad fun q => funext fun l => ?_
    have one : t (π l (sp_f W T q l) (fun i => (x i, sp_f W T (x i)), q)) = 1 := by
      refine (congrArg (· + 1) (ite_eq_right fun e => good ⟨(l, S _), ⟨q, F2.add_eq_one_iff.1 (congrFun e none)⟩, fun i n => ?_⟩)).trans (zero_add _)
      exact absurd ((congrFun e (some i)).symm.trans (F2.add_eq_one_iff.2 n)) (show ¬(0 : F2) = 1 by decide)
    obtain ⟨o, ho, e⟩ := pick (fun o => t (π l o (fun i => (x i, sp_f W T (x i)), q))) (fun o => o) ⟨_, one⟩
    refine e.trans ?_
    by_contra ne
    obtain ⟨w, w0, w1⟩ := sp_wrong l (hT l) ne
    have sv := sol (π l o (fun i => (x i, sp_f W T (x i)), q)) w (funext fun r => by
      cases r with
      | none => exact w1
      | some i => exact w0 (x i))
    exact absurd (ho.symm.trans (congrArg (· + 1) (ite_eq_left sv))) (by decide)

end BlockCiphers.SecretSBoxes
