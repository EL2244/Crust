import BlockCiphers.SecretSBoxes.Notions
import ThreeXors.ThreeObjects.InvertingToDistinguishing.SortingByTags

/-! Sorting the samples by their type and by the words at its two positions. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke KeySearch Classical
open SampleTests (so_pair so_restrict)
open CellTable (sel sel_none sel_some)
open AnyPredicate (so_G so_sel so_circ so_bad)

theorem ds_good {Tg Z : Type} {G N : ℕ} (z₀ : Z) (Λ : Fin G × Fin N → Tg) (h : ¬∃ r : Tg × Fin G, ∀ b, Λ (r.2, b) ≠ r.1) :
    ∃ S : Tg × Fin G → Fin N, (∀ r, Λ (r.2, S r) = r.1) ∧ ∀ (A : Fin G × Fin N → Z) (y : Fin G × Fin N → F2),
      so_G z₀ (fun c => (Λ c, A c), y) = (fun r => A (r.2, S r), fun r => y (r.2, S r)) := by
  have ex (r : Tg × Fin G) : ∃ s, sel (fun b => Λ (r.2, b)) r.1 N = some s := by
    cases e : sel (fun b => Λ (r.2, b)) r.1 N with
    | none => exact absurd ⟨r, fun b => sel_none e b b.2⟩ h
    | some s => exact ⟨s, rfl⟩
  choose S hS using ex
  refine ⟨S, fun r => sel_some (L := fun b => Λ (r.2, b)) (hS r), fun A y => ?_⟩
  have p (r : Tg × Fin G) : so_sel z₀ (fun c => (Λ c, A c), y) r = (A (r.2, S r), y (r.2, S r)) := by
    show (sel (fun b => Λ (r.2, b)) r.1 N).elim _ _ = _
    rw [hS]; rfl
  unfold so_G
  simp only [p]

theorem ds_sort {Tg Z Y Ω K Ex : Type} {G : ℕ} [Fintype Tg] [Nonempty Tg] [Bits Tg] [Faithful Tg] [Finite Z] [Nonempty Z] [Bits Z] [Bits Y] [Nonempty Y]
    [Finite Ω] [Nonempty Ω] [Bits K] [Bits Ex] (κ : Ω → K) (ex : Ω → Ex) (ℓ : Ω → Fin G → Tg → Z → Y) {n B s : ℕ} {δ : ℝ} (hn : Fintype.card Tg = n)
    (h : ∀ A : ((Fin G × Fin (n * B) → Tg × Z) × (Fin G × Fin (n * B) → Y)) × Ex → K,
      HasCirc A (s + n * G * (n * B * (2 * len Tg + 3 * (len (Z × Y) + 1)))) →
      ((unif (Ω × (Fin G × Fin (n * B) → Tg × Z))).pr fun ω => A ((ω.2, fun c => ℓ ω.1 c.1 (ω.2 c).1 (ω.2 c).2), ex ω.1) = κ ω.1) ≤ δ)
    (A : ((Tg × Fin G → Z) × (Tg × Fin G → Y)) × Ex → K) (hC : HasCirc A s) :
    ((unif (Ω × (Tg × Fin G → Z))).pr fun ω => A ((ω.2, fun r => ℓ ω.1 r.2 r.1 (ω.2 r)), ex ω.1) = κ ω.1) ≤ δ + (n * G : ℕ) * (1 / 2) ^ B := by
  obtain ⟨z₀⟩ : Nonempty (Z × Y) := inferInstance
  have c := so_circ (Tg := Tg) (G := G) (N := n * B) z₀
  rw [hn] at c
  have p1 : IsProj fun x : ((Fin G × Fin (n * B) → Tg × Z) × (Fin G × Fin (n * B) → Y)) × Ex =>
      ((fun c => ((x.1.1 c).1, (x.1.1 c).2, x.1.2 c), fun _ => 0) : (Fin G × Fin (n * B) → Tg × Z × Y) × (Fin G × Fin (n * B) → F2)) :=
    IsProj.prodMk (by fun_prop) (IsProj.const _)
  have p2 : IsProj fun x : (Tg × Fin G → Z × Y) × (Tg × Fin G → F2) =>
      ((fun r => (x.1 r).1, fun r => (x.1 r).2) : (Tg × Fin G → Z) × (Tg × Fin G → Y)) := by fun_prop
  have w := h _ (hC.comp ((p2.comp_circ (c.comp_proj p1)).prodMk (IsProj.hasCirc (s := 0) IsProj.id.snd)))
  let E : (Fin G × Fin (n * B) → Tg) × Ω × (Fin G × Fin (n * B) → Z) ≃ Ω × (Fin G × Fin (n * B) → Tg × Z) :=
    ⟨fun p => (p.2.1, fun c => (p.1 c, p.2.2 c)), fun w => (fun c => (w.2 c).1, w.1, fun c => (w.2 c).2), fun _ => rfl, fun _ => rfl⟩
  rw [← law_bijective E.bijective, pr_law, pr_unif_prod] at w
  refine le_trans ?_ (add_le_add w (so_bad (G := G) (B := B) hn))
  rw [Law.pr_eq _ fun Λ : Fin G × Fin (n * B) → Tg => ∃ r : Tg × Fin G, ∀ b, Λ (r.2, b) ≠ r.1, ← Law.ex_add]
  refine Law.const_le_ex _ fun Λ => ?_
  by_cases g : ∃ r : Tg × Fin G, ∀ b, Λ (r.2, b) ≠ r.1
  · rw [ite_eq_left g]
    exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_left (Law.pr_nonneg _ _))
  · rw [ite_eq_right g, add_zero]
    obtain ⟨S, h0, hS⟩ := ds_good z₀ Λ g
    have inj : Function.Injective fun r : Tg × Fin G => ((r.2, S r) : Fin G × Fin (n * B)) := fun r r' e =>
      Prod.ext ((h0 r).symm.trans ((congrArg Λ e).trans (h0 r'))) (congrArg Prod.fst e)
    have un := so_pair (law_id (Ω := Ω)) (so_restrict (Ω := Z) inj)
    rw [← un, pr_law]
    refine Law.pr_mono _ fun ω hl => ?_
    have e := hS (fun c => (ω.2 c, ℓ ω.1 c.1 (Λ c) (ω.2 c))) fun _ => 0
    show A ((fun r => ((so_G z₀ (fun c => (Λ c, ω.2 c, ℓ ω.1 c.1 (Λ c) (ω.2 c)), fun _ => 0)).1 r).1,
      fun r => ((so_G z₀ (fun c => (Λ c, ω.2 c, ℓ ω.1 c.1 (Λ c) (ω.2 c)), fun _ => 0)).1 r).2), ex ω.1) = κ ω.1
    rw [e]
    simp only [h0]
    exact hl

section
variable {I : Type} {u : ℕ}
def dsSp (π : I × I) (r : E2 u) (p : I → V u) : E2 u × (I → V u) := ((p π.1, p π.2), pt π r p)
theorem ds_back (π : I × I) (r : E2 u) (p : I → V u) : pt π (dsSp π r p).1 (dsSp π r p).2 = p := by
  funext i
  unfold dsSp pt
  by_cases a : i = π.1
  · rw [ite_eq_left a, a]
  · by_cases b : i = π.2
    · rw [ite_eq_right a, ite_eq_left b, b]
    · simp only [ite_eq_right a, ite_eq_right b]
theorem ds_two {π : I × I} (ne : π.1 ≠ π.2) (r : E2 u) (p : I → V u) : (pt π r p π.1, pt π r p π.2) = r := by
  unfold pt
  rw [ite_eq_left rfl, ite_eq_right ne.symm, ite_eq_left rfl]
theorem ds_law [Fintype I] {π : I × I} (ne : π.1 ≠ π.2) : (law fun q : (I → V u) × E2 u => dsSp π q.2 q.1) = unif _ :=
  law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun q => (pt π q.1 q.2, (q.2 π.1, q.2 π.2)),
    fun q => Prod.ext (ds_back π q.2 q.1) (ds_two ne q.2 q.1), fun q => Prod.ext (ds_two ne q.1 q.2) (ds_back π q.1 q.2)⟩)
theorem ds_proj [Fintype I] (π : I × I) (r : E2 u) : IsProj (dsSp π r) :=
  IsProj.prodMk (by fun_prop) (IsProj.pi fun i => IsProj.ite _ (IsProj.const _) (IsProj.ite _ (IsProj.const _) (IsProj.apply i)))
end

theorem ds_coin {Ky X T J I Ω C : Type} [Fintype Ky] [Finite X] [Nonempty X] [Bits T] [Fintype J] [Fintype I] [Finite Ω] [Nonempty Ω] [Fintype C] {u w : ℕ}
    (F : SampleSystem Ky X T J I u w) (κ : Ω → Ky) {K z M m s : ℕ} (ok : F.Valid K z) (vw : C → J) (hM : Fintype.card C + m ≤ M)
    (H : F.BitsAreHidden κ M (s + Fintype.card C * 2 ^ z)) (A : ((C → E2 u × (I → V u)) × (C → V w)) × (Fin m → T) → Sw J u → F2) (hA : HasCirc A s) :
    ((unif ((Ω × (Fin m → X)) × (C → E2 u × (I → V u)))).pr fun ω =>
      A ((ω.2, fun c => F.at (κ ω.1.1) (vw c) (ω.2 c).1 (ω.2 c).2), fun i => F.txt (κ ω.1.1) (ω.1.2 i)) = F.c (κ ω.1.1)) ≤ 5 / 8 := by
  obtain ⟨e⟩ : Nonempty (C ⊕ Fin m ↪ Fin M) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hM)
  have l1 := so_pair (law_id (Ω := C → E2 u)) (so_pair (law_id (Ω := Ω)) (so_restrict (Ω := X) e.injective))
  let E : (C → E2 u) × Ω × (C ⊕ Fin m → X) ≃ (Ω × (Fin m → X)) × (C → X) × (C → E2 u) :=
    ⟨fun p => ((p.2.1, fun i => p.2.2 (.inr i)), fun c => p.2.2 (.inl c), p.1), fun q => (q.2.2, q.1.1, Sum.elim q.2.1 q.1.2),
      fun p => Prod.ext rfl (Prod.ext rfl (funext fun i => by cases i <;> rfl)), fun _ => rfl⟩
  have l3 := law_pair_unif (law_id (Ω := Ω × (Fin m → X)))
    (Y := fun ξ (q : (C → X) × (C → E2 u)) c => dsSp (F.pos (vw c)) (q.2 c) (F.cut (F.txt (κ ξ.1) (q.1 c)) (vw c)).1) fun ξ =>
    law_pi_pair_unif (X := fun c (q : X × E2 u) => dsSp (F.pos (vw c)) q.2 (F.cut (F.txt (κ ξ.1) q.1) (vw c)).1) fun c =>
      (law_comp (so_pair (ok.uni (κ ξ.1) (vw c)) (law_id (Ω := E2 u))) fun q => dsSp (F.pos (vw c)) q.2 q.1).trans (ds_law (ok.ne _))
  rw [← l3, pr_law, ← law_bijective E.bijective, pr_law, ← l1, pr_law, pr_unif_prod]
  refine Law.ex_le_const _ fun ρ => ?_
  have c1 := HasCirc.pi_const (δ := fun _ : C => (I → V u) × V w) (f := fun (t : Fin M → T) c => F.cut (t (e (.inl c))) (vw c)) fun c =>
    (IsProj.apply (δ := fun _ : J => (I → V u) × V w) (vw c)).comp_circ (ok.circ.comp_proj (IsProj.apply (δ := fun _ : Fin M => T) _))
  have p1 : IsProj fun y : C → (I → V u) × V w =>
      ((fun c => dsSp (F.pos (vw c)) (ρ c) (y c).1, fun c => (y c).2) : (C → E2 u × (I → V u)) × (C → V w)) :=
    IsProj.prodMk (IsProj.pi (δ := fun _ : C => E2 u × (I → V u)) fun c =>
      (ds_proj _ _).comp (f := fun y : C → (I → V u) × V w => (y c).1) (by fun_prop)) (by fun_prop)
  have p2 : IsProj fun (t : Fin M → T) (i : Fin m) => t (e (.inr i)) := by fun_prop
  refine le_trans (Law.pr_mono _ fun ω hω => ?_) (H _ (hA.comp ((p1.comp_circ c1).prodMk (p2.hasCirc (s := 0)))))
  have v : (fun c => (F.cut (F.txt (κ ω.1) (ω.2 (e (.inl c)))) (vw c)).2) = fun c => F.at (κ ω.1) (vw c)
      (dsSp (F.pos (vw c)) (ρ c) (F.cut (F.txt (κ ω.1) (ω.2 (e (.inl c)))) (vw c)).1).1
      (dsSp (F.pos (vw c)) (ρ c) (F.cut (F.txt (κ ω.1) (ω.2 (e (.inl c)))) (vw c)).1).2 :=
    funext fun c => (ok.val _ _ _).trans (congrArg _ (ds_back _ _ _).symm)
  show A ((_, fun c => (F.cut (F.txt (κ ω.1) (ω.2 (e (.inl c)))) (vw c)).2), _) = _
  rw [v]
  exact hω

theorem sortSamplesStep : SortSamplesStep := ⟨10, fun Ky X T J I Ω _ _ _ _ _ _ _ _ u w F κ K z M G m s τ ok hz hG hm hM H A hA => by
  have lt : τ < 2 ^ τ := Nat.lt_two_pow_self
  have hu := ok.cu.trans hz
  have cd : Fintype.card (V u) = 2 ^ u := by simp
  have cE : Fintype.card (E2 u) = 2 ^ u * 2 ^ u := by rw [Fintype.card_prod, cd]
  have n1 : len (V u) = u := by simp
  have n2 : len (V w) = w := by simp
  obtain ⟨g, q, hg⟩ : ∃ g, ∃ _ : J × Fin G ≃ Fin g, g ≤ 2 ^ (τ + τ) := ⟨_, Fintype.equivFin _, by
    rw [Fintype.card_prod, Fintype.card_fin]; exact pbm (pbu τ ok.cJ) hG⟩
  have a1 := pbm (pbp hu) (pbp hu)
  have a2 : 4 * τ + 5 ≤ 2 ^ (4 + τ) := pbs 4 (c := 16) (by omega)
  have a3 := pbm a1 a2
  have a4 := pbm a1 hg
  have a5 : 2 * len (E2 u) + 3 * (len ((I → V u) × V w) + 1) ≤ 2 ^ (4 + (τ + τ)) := by
    have x1 := pbm (pbu τ ok.cI) (pbl hu)
    have x2 := pbu (τ + τ) ok.cw
    have x3 := pbu (τ + τ) (pbl hu)
    have x4 := Nat.two_pow_pos (τ + τ)
    rw [len_prod, len_prod, len_fun (α := V u), n1, n2]
    exact pbs 4 (c := 16) (by omega)
  have a6 := pbu (10 * τ + 9) (pbm a4 (pbm a3 a5))
  have a7 : Fintype.card (Fin g × Fin (2 ^ u * 2 ^ u * (4 * τ + 5))) ≤ 2 ^ (5 * τ + 4) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact pbu _ (pbm hg a3)
  have a8 := pbu (10 * τ + 9) (pbm a7 (pbp hz))
  have a9 := pbu (10 * τ + 9) a7
  have a10 := pbu (10 * τ + 9) hm
  have a11 : 2 ^ (10 * τ + 10) = 2 ^ (10 * τ + 9) * 2 := pow_succ 2 (10 * τ + 9)
  let ι (r : J × E2 u × Fin G) : E2 u × Fin g := (r.2.1, q (r.1, r.2.2))
  have inj : Function.Injective ι := fun r r' e =>
    have x := q.injective (congrArg Prod.snd e)
    Prod.ext (Prod.mk.inj x).1 (Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj x).2)
  have pj : IsProj fun x : ((E2 u × Fin g → I → V u) × (E2 u × Fin g → V w)) × (Fin m → T) =>
      (((fun r => x.1.1 (ι r), fun r => x.1.2 (ι r)), x.2) : ((J × E2 u × Fin G → I → V u) × (J × E2 u × Fin G → V w)) × (Fin m → T)) := by fun_prop
  have h2 := ds_coin (m := m) (M := M) (s := s + 2 ^ u * 2 ^ u * g * (2 ^ u * 2 ^ u * (4 * τ + 5) * (2 * len (E2 u) + 3 * (len ((I → V u) × V w) + 1))))
    F κ ok (fun c : Fin g × Fin (2 ^ u * 2 ^ u * (4 * τ + 5)) => (q.symm c.1).1) (by omega) fun A hA => H A (hA.mono (by omega))
  have h3 := ds_sort (B := 4 * τ + 5) (fun ω : Ω × (Fin m → X) => F.c (κ ω.1)) (fun ω i => F.txt (κ ω.1) (ω.2 i))
    (fun ω (a : Fin g) e p => F.at (κ ω.1) (q.symm a).1 e p) cE
    h2 _ (hA.comp_proj pj)
  have sm : ((2 ^ u * 2 ^ u * g : ℕ) : ℝ) * (1 / 2) ^ (4 * τ + 5) ≤ 1 / 32 := by
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have x := pbu (4 * τ + 5) (pbm a4 (show 32 ≤ 2 ^ 5 by decide))
    exact_mod_cast (show 2 ^ u * 2 ^ u * g * 32 ≤ 1 * 2 ^ (4 * τ + 5) by omega)
  let E : (Ω × (Fin m → X)) × (J × E2 u × Fin G → I → V u) ≃ Ω × (J × E2 u × Fin G → I → V u) × (Fin m → X) :=
    ⟨fun p => (p.1.1, p.2, p.1.2), fun p => ((p.1, p.2.2), p.2.1), fun _ => rfl, fun _ => rfl⟩
  rw [← law_bijective E.bijective, pr_law, ← so_pair (law_id (Ω := Ω × (Fin m → X))) (so_restrict (Ω := I → V u) inj), pr_law]
  refine le_trans (Law.pr_mono _ fun ω hω => ?_) (h3.trans (by linarith))
  show A ((_, fun r => F.at (κ ω.1.1) (q.symm (q (r.1, r.2.2))).1 r.2.1 (ω.2 (ι r))), _) = _
  simp only [Equiv.symm_apply_apply]
  exact hω⟩

end BlockCiphers.SecretSBoxes
