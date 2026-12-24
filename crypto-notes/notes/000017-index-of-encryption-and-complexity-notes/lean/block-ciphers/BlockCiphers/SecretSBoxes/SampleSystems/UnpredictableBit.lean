import BlockCiphers.SecretSBoxes.SampleSystems.Sorting

/-! If the hidden bits are hard to find, then some bit of the values is somewhat hard to predict. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke KeySearch Classical
open SampleTests (so_pair so_restrict)

theorem du_law {I N : Type} [Fintype I] [Finite N] {u : ℕ} {π : I × I} (ne : π.1 ≠ π.2) (t : N) :
    (law fun q : (N → I → V u) × E2 u => pt π q.2 (q.1 t)) = unif _ :=
  (law_comp ((law_comp (so_pair (law_apply (K := fun _ : N => I → V u) t) (law_id (Ω := E2 u))) fun q => dsSp π q.2 q.1).trans (ds_law ne)) Prod.snd).trans
    (law_snd fun a => a)

theorem du_fin {α : Type} {μ : Law α} {G B B' : α → Prop} (g : μ.pr G ≤ 5 / 8) (b : μ.pr B ≤ 1 / 16) (b' : μ.pr B' ≤ 1 / 2 ^ 4)
    (h : ∀ a, ¬(B a ∨ B' a) → G a) : False := by
  have x := μ.pr_or_le B B'
  have y := μ.pr_mono h
  rw [Law.pr_not] at y
  have z : (1 : ℝ) / 2 ^ 4 = 1 / 16 := by norm_num
  linarith

theorem unpredictableBitStep (hi : HittingStep) : UnpredictableBitStep := ⟨9, fun Ky X T J I Ω _ _ _ _ _ _ _ _ u w F κ K z M l s τ ok hz hM hl H => by
  by_contra no
  have ex (j : J) (b : Fin w) : ∃ P : ((Fin M → I → V u) × V M) × (I → V u) → F2, HasCirc P s ∧
      ((unif (Ω × (Fin M → I → V u) × (I → V u))).pr fun ω =>
        P ((ω.2.1, fun i => F.ψ (κ ω.1) j (ω.2.1 i) b), ω.2.2) ≠ F.ψ (κ ω.1) j ω.2.2 b) < 1 / (l : ℝ) := by
    by_contra n
    exact no ⟨j, b, fun P hP => not_lt.1 fun lt => n ⟨P, hP, lt⟩⟩
  choose P hP er using ex
  have lt : z < 2 ^ z := Nat.lt_two_pow_self
  have cd : Fintype.card (V u) = 2 ^ u := by simp
  have cE : Fintype.card (E2 u) ≤ 2 ^ (z + z) := by rw [Fintype.card_prod, cd]; exact pbm (pbp ok.cu) (pbp ok.cu)
  have cS : Fintype.card (Sw J u) ≤ 2 ^ (5 * z) := by
    rw [Fintype.card_prod, Fintype.card_prod (E2 u)]; exact pbu _ (pbm ok.cJ (pbm cE cE))
  obtain ⟨n, n1, n2⟩ : ∃ n, 2 ^ z * (5 * z + 4) ≤ n ∧ n ≤ 2 ^ (z + (4 + z)) := ⟨_, le_rfl, pbm le_rfl (pbs 4 (c := 16) (by omega))⟩
  let pd (a : Fin n → I → V u) (j : J) (e : E2 u) (y : Fin M → J → (I → V u) × V w) (q : Fin n × Fin w) : F2 :=
    P j q.2 ((fun i => (y i j).1, fun i => (y i j).2 q.2), pt (F.pos j) e (a q.1))
  let C (a : Fin n → I → V u) (y : Fin M → J → (I → V u) × V w) (ι : Sw J u) : F2 :=
    (if pd a ι.1 ι.2.1 y = pd a ι.1 ι.2.2 y then 1 else 0) + 1
  have cq : Fintype.card (Fin n × Fin w) = n * w := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have c1 (a : Fin n → I → V u) (j : J) (e : E2 u) : HasCirc (pd a j e) (n * w * s) := by
    rw [← cq]
    exact HasCirc.pi_const (δ := fun _ : Fin n × Fin w => F2) fun q => (hP j q.2).comp_proj (IsProj.prodMk (by fun_prop) (IsProj.const _))
  have c2 (a : Fin n → I → V u) := HasCirc.pi_const (δ := fun _ : Sw J u => F2) (f := C a) fun ι =>
    (HasCirc.eqTest (c1 a ι.1 ι.2.1) (c1 a ι.1 ι.2.2)).op (· + ·) (IsProj.hasCirc (s := 0) (IsProj.const 1))
  have c3 := HasCirc.pi_const (δ := fun _ : Fin M => J → (I → V u) × V w) (f := fun (t : Fin M → T) i => F.cut (t i)) fun i =>
    ok.circ.comp_proj (IsProj.apply (δ := fun _ : Fin M => T) i)
  rw [len_fun, cq, len_F2] at c2
  rw [Fintype.card_fin] at c3
  have nw := pbm n2 ok.cw
  have sz : Fintype.card (Sw J u) * (n * w * s + n * w * s + 2 * (n * w * 1) + 0 + 1) + M * 2 ^ z ≤ (s + 1) * 2 ^ (9 * τ + 9) := by
    have x0 := Nat.two_pow_pos (z + (4 + z) + z)
    have x1 : 2 * (n * w) + 1 ≤ 2 ^ (2 + (z + (4 + z) + z)) := pbs 2 (c := 4) (by omega)
    have x2 := pbu (9 * τ + 8) (pbm cS x1)
    have x3 := pbu (9 * τ + 8) (pbm hM (pbp hz))
    have x4 : (s + 1) * (2 * (n * w) + 1) = n * w * s + n * w * s + 2 * (n * w * 1) + 0 + 1 + s := by ring
    have x5 := Nat.mul_le_mul_left (Fintype.card (Sw J u)) ((Nat.le_add_right _ s).trans x4.ge)
    have x6 := Nat.mul_le_mul_left (s + 1) x2
    have x7 : 2 ^ (9 * τ + 8) ≤ (s + 1) * 2 ^ (9 * τ + 8) := Nat.le_mul_of_pos_left _ (by omega)
    have x8 : (s + 1) * 2 ^ (9 * τ + 9) = (s + 1) * 2 ^ (9 * τ + 8) * 2 := by ring
    rw [Nat.mul_left_comm] at x6
    omega
  have g0 : ((unif ((Ω × (Fin M → X)) × (Fin n → I → V u))).pr fun ω =>
      C ω.2 (fun i => F.cut (F.txt (κ ω.1.1) (ω.1.2 i))) = F.c (κ ω.1.1)) ≤ 5 / 8 := by
    rw [← law_id (Ω := (Ω × (Fin M → X)) × (Fin n → I → V u)), law_prod', Law.pr_bind]
    exact Law.ex_le_const _ fun a => H _ (((c2 a).comp c3).mono sz)
  have g2 : ((unif ((Ω × (Fin M → X)) × (Fin n → I → V u))).pr fun ω => ∃ ι : Sw J u,
      (∃ p, F.at (κ ω.1.1) ι.1 ι.2.1 p ≠ F.at (κ ω.1.1) ι.1 ι.2.2 p) ∧
      ∀ t, ¬F.at (κ ω.1.1) ι.1 ι.2.1 (ω.2 t) ≠ F.at (κ ω.1.1) ι.1 ι.2.2 (ω.2 t)) ≤ 1 / 2 ^ 4 := by
    rw [pr_unif_prod]
    exact Law.ex_le_const _ fun ξ => hi (Sw J u) (I → V u) (Fin n) (fun ι p => F.at (κ ξ.1) ι.1 ι.2.1 p ≠ F.at (κ ξ.1) ι.1 ι.2.2 p)
      (2 ^ z) (5 * z) 4 (by omega) cS (by rw [Fintype.card_fin]; exact n1) fun ι ⟨p, hp⟩ => ok.gap _ ι (ite_eq_right fun h => hp (h p))
  have g1 := Law.pr_exists_le_card_mul_const (unif ((Ω × (Fin M → X)) × (Fin n → I → V u))) (p := Fintype.card (E2 u) * (1 / (l : ℝ)))
    (E := fun (q : J × Fin n × Fin w) ω => ∃ e : E2 u, pd ω.2 q.1 e (fun i => F.cut (F.txt (κ ω.1.1) (ω.1.2 i))) q.2 ≠
      F.at (κ ω.1.1) q.1 e (ω.2 q.2.1) q.2.2) fun q => by
    refine (pr_exists_le_card_mul fun v : ((Ω × (Fin M → X)) × (Fin n → I → V u)) × E2 u =>
      pd v.1.2 q.1 v.2 (fun i => F.cut (F.txt (κ v.1.1.1) (v.1.1.2 i))) q.2 ≠ F.at (κ v.1.1.1) q.1 v.2 (v.1.2 q.2.1) q.2.2).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have e := (er q.1 q.2.2).le
    let E : ((Ω × (Fin M → X)) × (Fin n → I → V u)) × E2 u ≃ Ω × (Fin M → X) × (Fin n → I → V u) × E2 u :=
      ⟨fun p => (p.1.1.1, p.1.1.2, p.1.2, p.2), fun p => (((p.1, p.2.1), p.2.2.1), p.2.2.2), fun _ => rfl, fun _ => rfl⟩
    rw [← law_pair_unif (law_id (Ω := Ω)) fun ω => so_pair (law_pi_unif (K := fun _ : Fin M => X) fun _ => ok.uni (κ ω) q.1)
      (du_law (N := Fin n) (ok.ne q.1) q.2.1), pr_law, ← law_bijective E.bijective, pr_law] at e
    refine le_trans (Law.pr_mono _ fun v hv => ?_) e
    have x : (fun i => (F.cut (F.txt (κ v.1.1.1) (v.1.1.2 i)) q.1).2 q.2.2) =
        fun i => F.ψ (κ v.1.1.1) q.1 (F.cut (F.txt (κ v.1.1.1) (v.1.1.2 i)) q.1).1 q.2.2 := funext fun i => congrFun (ok.val _ _ _) _
    have hv' : P q.1 q.2.2 ((_, fun i => (F.cut (F.txt (κ v.1.1.1) (v.1.1.2 i)) q.1).2 q.2.2), _) ≠ _ := hv
    rw [x] at hv'
    exact hv'
  have l0 : 0 < l := (Nat.two_pow_pos _).trans_le hl
  have sm : (Fintype.card (J × Fin n × Fin w) : ℝ) * (Fintype.card (E2 u) * (1 / (l : ℝ))) ≤ 1 / 16 := by
    rw [← mul_assoc, ← Nat.cast_mul, mul_one_div, div_le_div_iff₀ (by exact_mod_cast l0) (by norm_num), Fintype.card_prod J, cq]
    have x := pbu (9 * z + 9) (pbm (pbm (pbm ok.cJ nw) cE) (show 16 ≤ 2 ^ 4 by decide))
    exact_mod_cast (show Fintype.card J * (n * w) * Fintype.card (E2 u) * 16 ≤ 1 * l by omega)
  refine du_fin g0 (g1.trans sm) g2 fun ω g => ?_
  have a1 (j : J) (e : E2 u) : pd ω.2 j e (fun i => F.cut (F.txt (κ ω.1.1) (ω.1.2 i))) = fun q => F.at (κ ω.1.1) j e (ω.2 q.1) q.2 :=
    funext fun q => by_contra fun n => g (.inl ⟨(j, q), e, n⟩)
  funext ι
  show (if pd ω.2 ι.1 ι.2.1 _ = pd ω.2 ι.1 ι.2.2 _ then 1 else 0) + 1 = @ite F2 _ (_) 0 1
  rw [a1, a1]
  by_cases h : ∀ p, F.at (κ ω.1.1) ι.1 ι.2.1 p = F.at (κ ω.1.1) ι.1 ι.2.2 p
  · rw [ite_eq_left h, ite_eq_left (funext fun q => congrFun (h _) _)]
    decide
  · rw [ite_eq_right h, ite_eq_right fun f => g (.inr ⟨ι, not_forall.1 h, fun t n => n (funext fun b => congrFun f (t, b))⟩)]
    decide⟩

end BlockCiphers.SecretSBoxes
