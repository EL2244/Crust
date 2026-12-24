import SimulationRank
open Finset Polynomial
namespace AesProofSig

/-- f sends uniform inputs to uniform outputs. -/
def Unif {C D : Type*} [Fintype C] [Fintype D] (f : C → D) : Prop := ∀ y, pr (fun c => f c = y) = 1 / Fintype.card D

section unif
variable {A B X Y : Type*} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
/-- Triangular composition. -/
theorem Unif.tri {f : A → X} {g : A → B → Y} (hf : Unif f) (hg : ∀ a, Unif (g a)) :
    Unif fun p : A × B => (f p.1, g p.1 p.2) := fun y => by
  classical
  rw [pr_prod fun a b => (f a, g a b) = y]
  have : ∀ a, pr (fun b => (f a, g a b) = y) = (if f a = y.1 then 1 else 0) * (1 / Fintype.card Y) := fun a => by
    split_ifs with h
    · rw [one_mul, ← hg a y.2]; congr 1; funext b; simp [Prod.ext_iff, h]
    · rw [zero_mul]; exact pr_false fun b e => h (congrArg Prod.fst e)
  have h1 := hf y.1
  rw [pr_eq_sum] at h1
  simp only [this, ← sum_mul, Fintype.card_prod]
  rw [mul_div_right_comm]
  convert congrArg (· * (1 / (Fintype.card Y : ℚ))) h1 using 1
  push_cast; rw [one_div_mul_one_div]
theorem Unif.bij {f : A → X} (hf : Function.Bijective f) : Unif f := fun y => by
  classical
  have := pr_equiv (Equiv.ofBijective f hf) (fun x => x = y)
  rw [show (fun c => f c = y) = fun c => Equiv.ofBijective f hf c = y from rfl, this, pr_eq_sum]; simp
theorem Unif.aff [AddCommGroup A] [AddCommGroup X] (f : A →+ X) (hf : Function.Surjective f) (x : X) :
    Unif fun a => x + f a := fun y => by
  rw [← pr_surj f hf (y - x)]; congr 1; funext a; exact propext eq_sub_iff_add_eq'.symm
theorem Unif.pad [AddCommGroup A] (x : A) : Unif fun a => x + a := Unif.bij (Equiv.addLeft x).bijective

/-- Adaptivity: if the view is uniform under every fixed coin vector, and the real run is a fixed point
(it is the view under the coins that it determines), then the real run is uniform. -/
theorem Unif.adaptive {K : Type*} [Nonempty A] (view : K → A → X) (coins : X → K) (run : A → X)
    (h : ∀ k, Unif (view k)) (fix : ∀ t, view (coins (run t)) t = run t) : Unif run := by
  have le : ∀ y ∈ univ, pr (fun t => run t = y) ≤ 1 / Fintype.card X := fun y _ =>
    (pr_mono fun t e => by rw [← e]; exact fix t).trans (h (coins y) y).le
  have : Nonempty X := ⟨run (Classical.arbitrary A)⟩
  have hc : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact fun y => (sum_eq_sum_iff_of_le le).1 (by rw [pr_total]; simp [hc]) y (mem_univ y)

/-- If (view, extra coefficients) is uniform and view and column together fix the extra coefficients, then given the view
the column takes each value with at most 1/|extra coefficients|. -/
theorem cond_bound {Z : Type*} (V : A → X) (s : A → Y) (col : A → Z) (h : Unif fun t => (V t, s t))
    (det : ∀ t t', V t = V t' → col t = col t' → s t = s t') (v : X) (c : Z) :
    pr (fun t => V t = v ∧ col t = c) ≤ 1 / Fintype.card X / Fintype.card Y := by
  by_cases e : ∃ t, V t = v ∧ col t = c
  · obtain ⟨t0, h1, h2⟩ := e
    refine (pr_mono fun t ht => ?_).trans ((h (v, s t0)).le.trans ?_)
    · exact Prod.ext ht.1 (det _ _ (ht.1.trans h1.symm) (ht.2.trans h2.symm))
    · rw [Fintype.card_prod, div_div]; push_cast; rfl
  · rw [pr_false fun t ht => e ⟨t, ht⟩]; positivity
end unif

variable {L : Type} [Field L] [Fintype L]
section back
variable {W : Type} [Fintype W]
lemma tr_comm : ∀ (κ : ℕ) (ρ : Fin κ → L) (a t : W → Cube κ → L), tr κ ρ a t = tr κ ρ t a
  | 0, _, _, _ => rfl
  | κ + 1, ρ, a, t => by simp only [tr, hon, tr_comm κ _ (fun w => fold (ρ 0) (a w)), mul_comm]
lemma tr_smul : ∀ (κ : ℕ) (ρ : Fin κ → L) (c : L) (a t : W → Cube κ → L), tr κ ρ a (c • t) = tr κ ρ (c • a) t
  | 0, _, _, _, _ => rfl
  | κ + 1, ρ, c, a, t => by
    have f : ∀ s : W → Cube (κ + 1) → L, (fun w => fold (ρ 0) ((c • s) w)) = c • fun w => fold (ρ 0) (s w) :=
      fun s => by funext w j; simp only [fold, Pi.smul_apply, smul_eq_mul]; ring
    simp only [tr, f, tr_smul κ]
    congr 1
    simp only [hon, Pi.smul_apply, smul_eq_mul]
    congr 1 <;> exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma tr_sum : ∀ (κ : ℕ) (ρ : Fin κ → L) (a t : W → Cube κ → L),
    tr κ ρ a t = ∑ w, tr κ ρ (fun _ : Unit => a w) (fun _ => t w)
  | 0, _, _, _ => Subsingleton.elim _ _
  | κ + 1, ρ, a, t => by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [tr, Fin.cons_zero, Finset.sum_apply, hon, Fintype.sum_unique]
      ext <;> simp [Prod.fst_sum, Prod.snd_sum]
    · simp only [tr, Fin.cons_succ, Finset.sum_apply]
      rw [tr_sum κ, Finset.sum_apply]
lemma tr_zero (κ) (ρ : Fin κ → L) (a : W → Cube κ → L) : tr κ ρ a 0 = 0 := by
  have := tr_add κ ρ a 0 0; simpa using this
lemma mle_one : ∀ (κ : ℕ) (ρ : Fin κ → L), mle ρ 1 = 1
  | 0, ρ => by simp only [mle, sum_cube0, eqv0, one_mul, Pi.one_apply]
  | κ + 1, ρ => by
    rw [mle_tail, ← mle_one κ (Fin.tail ρ)]; congr 1; funext j; simp [fold]
lemma mle_alw : ∀ (κ : ℕ) (γ ρ : Fin κ → L), mle ρ (alw γ ρ) = 0
  | 0, γ, ρ => by simp [mle, alw]
  | κ + 1, γ, ρ => by rw [mle_tail, alw_fold, mle_alw κ]

variable {κ : ℕ}
/-- What the prover shows of a table t under weights a: the claim value, the column messages, and the
symbols of V except the one at j0, which the verifier derives. -/
def shown (ρ : Fin κ → L) (j0 : Cube κ) (a : W → Cube κ → L) :
    (W → Cube κ → L) →+ L × (Fin κ → L × L) × ({j // j ≠ j0} → L) :=
  AddMonoidHom.mk' (fun t => (ip a t, tr κ ρ a t, fun j => ∑ w, mle ρ (a w) * t w j)) fun s t => by
    simp only [ip_add, tr_add, Prod.mk_add_mk, Pi.add_apply, mul_add, sum_add_distrib]; rfl
/-- Weights and symbols with two more rows: pi under alpha, and M under 1. -/
def wts (γ : Fin κ → L) (a : W → Cube κ → L) : W ⊕ Bool → Cube κ → L :=
  Sum.elim a fun b => if b then alw γ 0 else 1
def tab (t : W → Cube κ → L) (p : (Cube κ → L) × (Cube κ → L)) : W ⊕ Bool → Cube κ → L :=
  Sum.elim t fun b => if b then p.1 else p.2

/-- For any coins with eq(rho, j0) nonzero and every gamma i nonzero, any weights a and any other symbols t (wires, pads, extra coefficients),
uniform (pi, M) make all that `shown` gives uniform. -/
theorem shown_unif (γ ρ : Fin κ → L) (hγ : ∀ i, γ i ≠ 0) (j0 : Cube κ) (h0 : eqv ρ j0 ≠ 0)
    (a t : W → Cube κ → L) : Unif fun p => shown ρ j0 (wts γ a) (tab t p) := by
  let e : (Cube κ → L) × (Cube κ → L) →+ (W ⊕ Bool → Cube κ → L) := AddMonoidHom.mk' (tab 0) fun p q => by
    funext w; rcases w with w | _ | _ <;> simp [tab]
  have sp : (fun p => shown ρ j0 (wts γ a) (tab t p)) =
      fun p => shown ρ j0 (wts γ a) (tab t 0) + ((shown ρ j0 (wts γ a)).comp e) p := by
    funext p
    rw [AddMonoidHom.comp_apply, ← map_add]; congr 1
    funext w; rcases w with w | _ | _ <;> simp [tab, e]
  rw [sp]
  refine Unif.aff _ ?_ _
  rintro ⟨y, g, v⟩
  obtain ⟨V, hV, hv⟩ : ∃ V : Cube κ → L, mle ρ V = last κ ρ y g ∧ ∀ j : {j // j ≠ j0}, V j = v j := by
    let V0 : Cube κ → L := fun j => if h : j = j0 then 0 else v ⟨j, h⟩
    refine ⟨V0 + Pi.single j0 ((last κ ρ y g - mle ρ V0) / eqv ρ j0), ?_, fun j => by simp [V0, j.2]⟩
    simp only [mle, Pi.add_apply, mul_add, sum_add_distrib, Pi.single_apply, mul_ite, mul_zero, sum_ite_eq',
      mem_univ, if_true]
    field_simp; ring
  obtain ⟨π, p1, p2⟩ := col_rank κ γ ρ hγ (y - ip (fun _ : Unit => 1) fun _ => V)
    (g - tr κ ρ (fun _ : Unit => 1) fun _ => V) (by rw [last_sub, last_tr]; simp [mle_one, hV])
  set c := -∑ i, γ i * ρ i
  have ha : alw γ ρ = alw γ 0 + c • (1 : Cube κ → L) := by
    funext j; simp [alw, c, mul_sub, sum_sub_distrib, sub_eq_add_neg, mul_add, sum_add_distrib]
  have hm : mle ρ (alw γ 0) = -c := by
    have := mle_alw κ γ ρ
    have o := mle_one κ ρ
    simp only [ha, mle, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_add, sum_add_distrib,
      mul_one, ← sum_mul] at this o ⊢
    rw [o] at this; linear_combination this
  refine ⟨(π, V + c • π), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · simp only [ha, ip, Fintype.sum_unique, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, add_mul,
      sum_add_distrib, mul_one, one_mul] at p1
    simp [shown, e, ip, wts, tab, sum_add_distrib]
    linear_combination p1
  · have q1 := tr_add κ ρ (fun _ : Unit => (1 : Cube κ → L)) (fun _ => V) (c • fun _ => π)
    have q2 := tr_add κ ρ (fun _ : Unit => π) (fun _ => alw γ 0) (c • fun _ => 1)
    rw [tr_smul] at q1
    rw [tr_comm, tr_comm κ ρ (fun _ => π), tr_comm κ ρ (fun _ => π)] at q2
    rw [ha] at p2
    have z : ∀ w, tr κ ρ (fun _ : Unit => a w) (fun _ => 0) = 0 := fun w => tr_zero κ ρ _
    show tr κ ρ (wts γ a) (tab 0 (π, V + c • π)) = g
    rw [tr_sum]
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, wts, tab, Sum.elim_inl, Sum.elim_inr, if_true,
      Pi.zero_apply, z, sum_const_zero, zero_add, Bool.false_eq_true, if_false]
    erw [q1, eq_add_of_sub_eq p2.symm, q2]; abel
  · funext j
    simp [shown, e, wts, tab, hm, mle_one, hv]
end back

section rows
variable {S P : Type} [Field S] [Fintype S] [DecidableEq P] (x : P → S)
/-- Opened values: l uniform low coefficients, in any basis N of the degrees below l, make the values
at l distinct points uniform. -/
theorem open_bij (hx : Function.Injective x) {l : ℕ} (J : Fin l ↪ P) (N : Fin l → S[X])
    (hN : LinearIndependent S N) (hd : ∀ i, (N i).natDegree < l) (hi : S[X]) :
    Function.Bijective fun u : Fin l → S => fun i => (hi + ∑ k, u k • N k).eval (x (J i)) := by
  classical
  refine Finite.injective_iff_bijective.1 fun u u' h => ?_
  have z : ∑ k, (u k - u' k) • N k = 0 := by
    by_contra ne
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp at ne
    have := few_roots _ ne (l - 1) (natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (natDegree_smul_le _ _).trans (by have := hd k; omega)) (univ.image fun i => x (J i)) fun r hr => by
        obtain ⟨i, _, rfl⟩ := mem_image.1 hr
        have := congrFun h i
        simp only [eval_add, add_right_inj] at this
        simp only [sub_smul, sum_sub_distrib, eval_sub, this, sub_self]
    erw [card_image_of_injective _ (hx.comp J.injective)] at this
    simp at this; omega
  exact funext fun k => sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hN _ z k)

/-- Extra coefficient: two rows that differ only in degrees up to l (the low part and the extra coefficient in column 0) and
agree on J and at one more position are equal; so the value at an unopened position fixes the extra coefficient. -/
theorem extra_symbol_fixed (hx : Function.Injective x) {l : ℕ} (J : Fin l ↪ P) (p : P) (hp : ∀ i, J i ≠ p)
    (F F' : S[X]) (hd : (F - F').natDegree ≤ l) (hJ : ∀ i, F.eval (x (J i)) = F'.eval (x (J i)))
    (h : F.eval (x p) = F'.eval (x p)) : F = F' := by
  classical
  by_contra ne
  have := few_roots _ (sub_ne_zero.2 ne) l hd ((insert p (univ.map J)).image x) fun r hr => by
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
    rcases mem_insert.1 hq with rfl | hq
    · simp [h]
    · obtain ⟨i, _, rfl⟩ := mem_map.1 hq; simp [hJ]
  rw [card_image_of_injective _ hx, card_insert_of_notMem (by simpa using hp)] at this
  simp at this
end rows
end AesProofSig
#print axioms AesProofSig.shown_unif
#print axioms AesProofSig.Unif.adaptive
#print axioms AesProofSig.open_bij
#print axioms AesProofSig.extra_symbol_fixed
#print axioms AesProofSig.cond_bound
