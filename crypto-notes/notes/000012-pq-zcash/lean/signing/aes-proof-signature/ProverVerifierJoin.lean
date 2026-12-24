import AdaptiveUniformity
/-! The honest prover and the round-by-round sound verifier are one protocol: on a tape whose symbols satisfy the relation, the verifier accepts the transcript made of that prover's messages, for all coins with Γ Hankel, the last coin good and eqv ρ j0 ≠ 0. -/
open Finset Polynomial
namespace AesProofSig

abbrev Any := Σ M : Type, M
def mc {M C : Type} (m : M) (c : C) : Any × Any := (⟨M, m⟩, ⟨C, c⟩)
/-- The transcript, a list of (message, coin), leads to a win. -/
inductive Acc : Proto → List (Any × Any) → Prop
  | done {w : Prop} : w → Acc (.done w) []
  | round {M C : Type} [Fintype C] {next : M → C → Proto} {m c tl} :
      Acc (next m c) tl → Acc (.round M C next) (mc m c :: tl)

lemma Acc.cast {p p' tl} (h : Acc p tl) (e : p = p') : Acc p' tl := e ▸ h

section stages
variable {L : Type} [Field L] [Fintype L] {Φ Ψ T U W : Type} [AddCommGroup Φ] [Module L Φ] [AddCommGroup Ψ] [Module L Ψ]
  [Fintype T] [DecidableEq T] [Fintype U] [Fintype W]
lemma fold_sum {m} (c : Fin (m + 1) → L) (A : Cube (m + 1) → Φ) :
    ∑ b, eqv (Fin.tail c) b • fold (c 0) A b = ∑ b, eqv c b • A b := by
  simp only [sum_cube, eqv_f, eqv_t, fold, smul_add, smul_smul, mul_comm]
lemma zc_acc (k : (T → Ψ) → (T → Φ) → (T → Φ) → L → Φ → Proto) (tl) : ∀ (m : ℕ) (τ c : Fin m → L) (g : Fin m → L × L) A B C ζ s pw,
    Acc (k (fun t => ∑ b, eqv c b • A t b) (fun t => ∑ b, eqv c b • B t b) (fun t => ∑ b, eqv c b • C t b)
      (s + ∑ i, ((c i - τ i) * (g i).1 + (c i ^ 2 - τ i) * (g i).2))
      (pw + ∑ i, ((c i - τ i) • (ζ i).1 + (c i ^ 2 - τ i) • (ζ i).2))) tl →
    Acc (zc k m τ A B C ζ s pw) (List.ofFn (fun i => mc (g i) (c i)) ++ tl)
  | 0, _, _, _, _, _, _, _, _, _, h => by
    simp only [sum_cube0, eqv0, one_smul, Finset.univ_eq_empty, sum_empty, add_zero] at h; exact h
  | m + 1, τ, c, g, A, B, C, ζ, s, pw, h => by
    rw [List.ofFn_succ]
    refine .round (zc_acc k tl m _ (Fin.tail c) (Fin.tail g) _ _ _ _ _ _ ?_)
    simp only [fold_sum]
    simp only [Fin.sum_univ_succ, ← add_assoc] at h; exact h
lemma desc_acc (k : (U → ℕ → L) → L → Proto) (tl) : ∀ (n : ℕ) ψ (δ o : Fin n → L) c y,
    Acc (k (dC n ψ δ c) (dY n ψ δ o y)) tl → Acc (desc k n ψ c y) (List.ofFn (fun i => mc (o i) (δ i)) ++ tl)
  | 0, _, _, _, _, _, h => h
  | n + 1, ψ, δ, o, c, y, h => by
    rw [List.ofFn_succ]; exact .round (desc_acc k tl n _ (Fin.tail δ) (Fin.tail o) _ _ h)
lemma joint_acc (k : (U → ℕ → L) → L → Proto) (tl) (g : T → U → ℕ → L) (ε θ : T → L) :
    ∀ (n : ℕ) ψ (δ o : Fin (n + 1) → L) c y,
    Acc (k (dC (n + 1) ψ δ c + ∑ t, θ t • g t) (dY (n + 1) ψ δ o y + ∑ t, θ t * ε t)) tl →
    Acc (desc (joint k (ψ ^ 2 ^ n) g ε) n ψ c y) (List.ofFn (fun i : Fin n => mc (o i.castSucc) (δ i.castSucc)) ++
      mc (o (Fin.last n)) (δ (Fin.last n), θ) :: tl)
  | 0, _, _, _, _, _, h => by rw [pow_zero, pow_one]; exact .round h
  | n + 1, ψ, δ, o, c, y, h => by
    rw [List.ofFn_succ, pow_succ' 2 n, pow_mul]
    exact .round (joint_acc k tl g ε θ n _ (Fin.tail δ) (Fin.tail o) _ _ h)
lemma cs_acc (tl) : ∀ (κ : ℕ) k (ρ : Fin κ → L) (g : Fin κ → L × L) (a : W → Cube κ → L) y,
    Acc (k (fun w => mle ρ (a w)) ρ (last κ ρ y g)) tl → Acc (cs κ k a y) (List.ofFn (fun i => mc (g i) (ρ i)) ++ tl)
  | 0, k, ρ, _, _, _, h => by
    simp only [mle, sum_cube0, eqv0, one_mul, Subsingleton.elim ρ default] at h; exact h
  | κ + 1, k, ρ, g, a, y, h => by
    rw [List.ofFn_succ]
    refine .round (cs_acc tl κ _ (Fin.tail ρ) (Fin.tail g) _ _ ?_)
    simp only [← mle_tail, Fin.cons_self_tail]; exact h
lemma dC_re {U' : Type} [Fintype U'] (σ : U' → U) : ∀ (n : ℕ) (ψ : L ≃+* L) δ (c : U → ℕ → L),
    dC n ψ δ (c ∘ σ) = dC n ψ δ c ∘ σ
  | 0, _, _, _ => rfl
  | n + 1, ψ, δ, c => dC_re σ n _ _ (evn c + δ 0 • odd ψ c)
/-- Renumber the cells of a form. -/
def re {U' : Type} (σ : U' → U) : Form L U →ₗ[L] Form L U' := (LinearMap.funLeft L _ σ).prodMap LinearMap.id
end stages

variable {S L P ι X Rw Y Dd Sp : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Rw] [DecidableEq Rw] [Fintype Y] [Fintype Dd]
  [DecidableEq Dd] [Fintype Sp] {n κ a m q n1 n2 η l : ℕ}
namespace Lay
variable (z : Lay S L ι X Rw Y Dd Sp κ a m q (n1 + 1) n2) (e : Fin n ≃ Rw ⊕ Bool × Dd)
def rw (w : Fin n ⊕ Y) : Rows Rw Y Dd := Sum.elim (fun w => com (e w)) (fun y => .inl (.inr y)) w
def σ (u : (Fin n ⊕ Y) × Cube κ) : Rows Rw Y Dd × Cube κ := (rw e u.1, u.2)
/-- The verifier's public data for a layout, rows numbered by e. -/
noncomputable def toPub (x : P → S) (d : ℕ) (cf : Cube κ → ℕ → L) : Pub S L P ι X Y n κ a m q where
  x := x
  hp := z.hp
  φ := z.φ
  n1 := n1
  n2 := n2
  d := d
  cf := cf
  pubv := z.pubv
  A t b h := re (σ e) (z.A t b h)
  B t b h := re (σ e) (z.B t b h)
  C t b h := re (σ e) (z.C t b h)
  Lin i := re (σ e) (z.Lin i)
  ζq i := re (σ e) (pad (z.kq i))
  ζ i := (re (σ e) (pad (z.kz i).1), re (σ e) (pad (z.kz i).2))
  pa t := re (σ e) (pad (z.ka t))
  Pi := re (σ e) z.Pi
/-- The polynomial with the given coefficients in the basis (N, N'). -/
noncomputable def poly {R : Type} [Field R] (N : Fin l ⊕ Cube κ → R[X]) (c : Fin l ⊕ Cube κ → R) : R[X] := ∑ i, c i • N i
lemma sum_rows (f : Rows Rw Y Dd → L) : ∑ w, f w = ∑ w, f (com w) + ∑ y, f (.inl (.inr y)) := by
  simp only [Fintype.sum_sum_type, com, Sum.map_inl, Sum.map_inr, id]; ring
lemma sy_com (T w j) : z.sy T (com w, j) = algebraMap S L (z.top T w j) := by rcases w with w | w <;> rfl

/-- The top coefficients of V from what is sent: the one at j0 is solved from the check (*). -/
noncomputable def topV (k : Coins S L P X Rw Dd κ a m (n1 + 1) n2 η l) (j0) (s : Sent S L Rw Dd κ a m q (n1 + 1) n2 η l j0)
    (j : Cube κ) : L :=
  if h : j = j0 then (last κ k.ρ (z.Y0 k s.1 s.2.1 s.2.2.1 s.2.2.2.1.1) s.2.2.2.1.2.1 -
      ∑ r, mle k.ρ (z.g k s.2.1 (.inl (.inr r))) * ∑ j, eqv k.ρ j * z.pubv r j -
      ∑ j : {j // j ≠ j0}, eqv k.ρ j * s.2.2.2.1.2.2 j) / eqv k.ρ j0 else s.2.2.2.1.2.2 ⟨j, h⟩
/-- The values of the rows of M at opened position i from what is sent, solved from the check on V. -/
noncomputable def colM (k : Coins S L P X Rw Dd κ a m (n1 + 1) n2 η l) (x : P → S) (N : Fin l ⊕ Cube κ → S[X]) (j0)
    (s : Sent S L Rw Dd κ a m q (n1 + 1) n2 η l j0) (i : Fin l) : Dd → S :=
  z.Wb.repr ((poly (fun i => (N i).map (algebraMap S L)) (Sum.elim s.2.2.2.2.2.1 (z.topV k j0 s))).eval
      (algebraMap S L (x (k.J i))) -
    ∑ w : Rw ⊕ Dd, mle k.ρ (z.g k s.2.1 (com (w.map id (true, ·)))) * algebraMap S L (s.2.2.2.2.1 w i))

/-- JOIN. For every tape and all coins (Gamma Hankel, the last coin cJ good and naming the positions k.J), if the symbols satisfy the relation, the round-by-round
sound verifier, on the table of the tape's rows and masks, accepts the messages in the honest prover's view;
all that it reads (R, V, and the rows and masks at J) is sent or is a named function of what is sent. -/
theorem join (x : P → S) (d : ℕ) (cf : Cube κ → ℕ → L) (N : Fin l ⊕ Cube κ → S[X]) (hd : ∀ i, (N i).natDegree ≤ d)
    (hcf : ∀ i j, (z.toPub e x d cf).rd ((N i).map (algebraMap S L)) j = if i = .inr j then 1 else 0)
    (inj : Function.Injective z.hp) (hq : Fintype.card ι = q + 1)
    (k : Coins S L P X Rw Dd κ a m (n1 + 1) n2 η l) (G : Fin (η + n - 1) → S)
    (hG : ∀ i w, k.Γ i (e w) = G ⟨i + w, by omega⟩) (j0) (h0 : eqv k.ρ j0 ≠ 0)
    {Cj : Type} [Fintype Cj] (J : Cj → Finset P) (good : Cj → Prop) (cJ : Cj) (hg : good cJ) (_hJ : J cJ = univ.map k.J)
    (T : Tape S L Rw Dd Sp κ a m q (n1 + 1) n2 η l)
    (gates : ∀ t b h, z.ew (z.sy T.1.1.1) (z.A t b h) * z.ev (z.sy T.1.1.1) (z.B t b h) = z.ev (z.sy T.1.1.1) (z.C t b h))
    (lins : ∀ x, z.ew (z.sy T.1.1.1) (z.Lin x) = 0) :
    let s := (regroup (z.view k x (fun i => N (.inl i)) (fun j => N (.inr j)) j0 T)).1
    let col := fun p w => (poly N (Sum.elim (z.low T.1.1.2 T.1.2 (e w)) (z.top T.1.1.1 (e w)))).eval (x p)
    (∀ w i, col (k.J i) (e.symm (w.map id (true, ·))) = s.2.2.2.2.1 w i) ∧
    (∀ c i, col (k.J i) (e.symm (.inr (false, c))) = z.colM k x N j0 s i c) ∧
    (∀ t i, (poly N (T.2 t)).eval (x (k.J i)) = (poly N (s.2.2.2.2.2.2 t)).eval (x (k.J i)) - hank G (col (k.J i)) t) ∧
    ∃ (R : {R : Fin η → S[X] // ∀ i, (R i).natDegree ≤ d})
      (V : {V : L[X] // V.natDegree ≤ d ∧ ∑ j, eqv k.ρ j * (z.toPub e x d cf).rd V j =
        last κ k.ρ (z.Y0 k s.1 s.2.1 s.2.2.1 s.2.2.2.1.1) s.2.2.2.1.2.1 -
        ∑ r, mle k.ρ (z.g k s.2.1 (rw e (.inr r))) * ∑ j, eqv k.ρ j * z.pubv r j}),
      (∀ i, R.1 i = poly N (s.2.2.2.2.2.2 i)) ∧
      V.1 = poly (fun i => (N i).map (algebraMap S L)) (Sum.elim s.2.2.2.2.2.1 (z.topV k j0 s)) ∧
      Acc ((z.toPub e x d cf).proto J good univ col
          (fun p i => (poly N (T.2 i)).eval (x p)) fun _ _ => True)
        (mc () G :: mc R (k.τ1, k.τ2) :: mc s.1.1 k.r :: (List.ofFn (fun i => mc (s.1.2 i) (k.c i)) ++
          mc s.2.2.2.1.1 k.χ :: mc s.2.1 () ::
          (List.ofFn (fun i : Fin n1 => mc (s.2.2.1.1 i.castSucc) (k.δ1 i.castSucc)) ++
          mc (s.2.2.1.1 (Fin.last n1)) (k.δ1 (Fin.last n1), Sum.elim k.θ k.θ') ::
          (List.ofFn (fun i => mc (s.2.2.1.2 i) (k.δ2 i)) ++
          (List.ofFn (fun i => mc (s.2.2.2.1.2.1 i) (k.ρ i)) ++ [mc V cJ]))))) := by
  intro s col
  have pd : ∀ {R : Type} [Field R] (N : Fin l ⊕ Cube κ → R[X]) c, (∀ i, (N i).natDegree ≤ d) → (poly N c).natDegree ≤ d :=
    fun N c h => natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_smul_le _ _).trans (h i)
  have op : ∀ w i, col (k.J i) (e.symm (Sum.map id (true, ·) w)) = s.2.2.2.2.1 w i := fun w i => by
    simp only [col, Equiv.apply_symm_apply, poly, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [eval_add, add_comm (eval _ _), ← eval_add]; rcases w with w | w <;> rfl
  set v := z.sy T.1.1.1
  set ε := z.eps k v
  set g := z.g k ε
  let Vt : Cube κ → L := fun j => ∑ w, mle k.ρ (g (com w)) * v (com w, j)
  let V := poly (fun i => (N i).map (algebraMap S L)) (Sum.elim s.2.2.2.2.2.1 Vt)
  have rdV : ∀ j, (z.toPub e x d cf).rd V j = Vt j := fun j => by
    have : (z.toPub e x d cf).rd V j = ∑ i, Sum.elim s.2.2.2.2.2.1 Vt i *
        (z.toPub e x d cf).rd ((N i).map (algebraMap S L)) j := by
      simp only [Pub.rd, V, poly, finsetSum_coeff, coeff_smul, smul_eq_mul, mul_sum]
      rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    simp [this, hcf]
  have st := z.star k inj hq v gates lins
  have hV : ∑ j, eqv k.ρ j * Vt j = last κ k.ρ (z.Y0 k (z.mbar k v) ε (z.o k v) (z.c' k v)) (tr κ k.ρ g fun w j => v (w, j)) -
      ∑ r, mle k.ρ (g (rw e (.inr r))) * ∑ j, eqv k.ρ j * z.pubv r j := by
    rw [st, sum_rows]
    simp only [Vt, mul_sum]
    rw [sum_comm, eq_sub_iff_add_eq]
    congr 1
    · exact sum_congr rfl fun w _ => by rw [mle.eq_1 k.ρ fun j => v (com w, j), mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    · exact sum_congr rfl fun w _ => by rw [mle.eq_1 k.ρ fun j => v (.inl (.inr w), j), mul_sum]; rfl
  have hT : z.topV k j0 s = Vt := funext fun j => by
    unfold topV
    split_ifs with h
    · rw [h, div_eq_iff h0, sub_eq_iff_eq_add, mul_comm]
      exact hV.symm.trans (Fintype.sum_eq_add_sum_subtype_ne _ j0)
    · rfl
  have eR : ∀ p i, (poly N (s.2.2.2.2.2.2 i)).eval (x p) = (poly N (T.2 i)).eval (x p) + hank G (col p) i := fun p i => by
    rw [hank, sum_congr rfl fun j _ => congrArg (· * col p j) (hG i j).symm]
    rw [e.sum_comp fun w => k.Γ i w * (poly N (Sum.elim (z.low T.1.1.2 T.1.2 w) (z.top T.1.1.1 w))).eval (x p)]
    show (poly N fun j => ∑ w, _ * _ + T.2 i j).eval _ = _
    simp only [poly, eval_finsetSum, eval_smul, smul_eq_mul, add_mul, sum_add_distrib, sum_mul, mul_sum, mul_assoc]
    rw [add_comm, sum_comm]
  have eV : ∀ p, V.eval (algebraMap S L (x p)) = ∑ w, mle k.ρ (g (com (e w))) * algebraMap S L (col p w) := fun p => by
    rw [e.sum_comp fun w => mle k.ρ (g (com w)) * algebraMap S L
      ((poly N (Sum.elim (z.low T.1.1.2 T.1.2 w) (z.top T.1.1.1 w))).eval (x p))]
    simp only [V, poly, eval_finsetSum, eval_smul, smul_eq_mul, eval_map_algebraMap, aeval_algebraMap_apply,
      coe_aeval_eq_eval, map_sum, map_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [← mul_assoc, ← sum_mul]
    congr 1
    rcases i with i | j
    · rfl
    · simp only [Sum.elim_inr, Vt, v, sy_com]
  refine ⟨op, fun c i => ?_, fun t i => by rw [eR, add_sub_cancel_right], ?_⟩
  · have m1 : ∀ d, mle k.ρ (g (.inr (false, d))) = z.Wb d := fun d => by
      have := mle_one κ k.ρ
      rw [show g = _ from z.g_eq k ε]; simp only [mle, wtsD, Pi.one_apply, mul_one] at this ⊢
      simp [← sum_mul, this]
    have : V.eval (algebraMap S L (x (k.J i))) - ∑ w : Rw ⊕ Dd, mle k.ρ (g (com (w.map id (true, ·)))) *
        algebraMap S L (s.2.2.2.2.1 w i) = ∑ c, col (k.J i) (e.symm (.inr (false, c))) • z.Wb c := by
      rw [eV, ← e.symm.sum_comp]
      simp only [← op, Equiv.apply_symm_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, com,
        Sum.map_inl, Sum.map_inr, id, m1, Algebra.smul_def, mul_comm (z.Wb _)]
      ring
    rw [colM, hT]
    exact (congrFun (z.Wb.repr_sum_self _) c).symm.trans (congrArg (fun y => z.Wb.repr y c) this.symm)
  have fin : Acc ((z.toPub e x d cf).fin J good col
      (pass x univ col (fun p i => (poly N (T.2 i)).eval (x p)) G fun i => poly N (s.2.2.2.2.2.2 i)) True
      (fun w => mle k.ρ (g (rw e w))) k.ρ (last κ k.ρ (z.Y0 k (z.mbar k v) ε (z.o k v) (z.c' k v))
        (tr κ k.ρ g fun w j => v (w, j)))) [mc (⟨V, pd _ _ fun i => natDegree_map_le.trans (hd i), by
          simp only [rdV, hV]⟩ :
        {V : L[X] // V.natDegree ≤ d ∧ ∑ j, eqv k.ρ j * (z.toPub e x d cf).rd V j =
          last κ k.ρ (z.Y0 k (z.mbar k v) ε (z.o k v) (z.c' k v)) (tr κ k.ρ g fun w j => v (w, j)) -
          ∑ r, mle k.ρ (g (rw e (.inr r))) * ∑ j, eqv k.ρ j * z.pubv r j}) cJ] :=
    .round (.done ⟨hg, fun p _ => ⟨(@mem_filter _ _ (_) _ _).2 ⟨mem_univ _, eR p⟩, eV p⟩, trivial⟩)
  let pl : (Rw → Cube κ → L) →ₗ[L] Form L (Rows Rw Y Dd × Cube κ) := (LinearMap.inl L _ L).comp (pad0.comp ex0)
  have hp : ∀ w, pad w = pl w := fun _ => rfl
  have hf : re (σ e) (z.f0 k ε) = re (σ e) (z.f0 k ε) := rfl
  conv at hf => rhs; simp only [f0, fd, atr, kpw, hp, map_add, map_sub, map_sum, map_smul]
  have hG' : ∀ t, re (σ e) (z.G k t) = re (σ e) (z.G k t) := fun t => rfl
  conv at hG' => intro t; rhs; simp only [Lay.G, fd, atr, hp, map_add, map_sum, map_smul]
  refine ⟨⟨fun i => poly N (s.2.2.2.2.2.2 i), fun i => pd _ _ hd⟩, _, fun _ => rfl, ?_,
    .round (.round (.round (zc_acc _ _ _ _ _ _ _ _ _ _ _ _ (.round (.round (joint_acc _ _ _ _ _ _ _ _ _ _ _
      (desc_acc _ _ _ _ _ _ _ _ (cs_acc _ _ _ _ _ _ _ (fin.cast (congrArg₂
        (fun a y => (z.toPub e x d cf).fin _ _ col _ True a k.ρ (last κ k.ρ y _)) ?_ ?_))))))))))⟩
  · rw [hT]
  all_goals simp only [toPub, atr, hp, show s.2.1 = ε from rfl, ← hf, ← hG', ← pow_mul, ← pow_succ, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  · funext w
    refine congrArg (mle k.ρ) (funext fun j => ?_)
    show (dC n2 _ k.δ2 (z.f1 k ε) ∘ σ e) (w, j) 0 = _
    rw [← dC_re]
    refine congrArg (fun c => dC n2 _ k.δ2 c (w, j) 0) (funext fun u => ?_)
    simp only [f1, Function.comp_apply, Pi.add_apply, Finset.sum_apply]
    exact congrArg (· + _) (congrFun (dC_re (σ e) _ _ _ _) u).symm
  · rfl
end Lay
end AesProofSig
#print axioms AesProofSig.Lay.join
