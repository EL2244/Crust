import TerminalLayersClosed
import JohnsonCounting
/-! A Johnson level with point pins and folds of any arity. -/
open Polynomial Finset Classical
set_option linter.unusedSectionVars false
namespace SampledLists.TerminalLayers
open Pt PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false)
variable {K I ι Pn : Type} [Field K] [Fintype K] [Fintype I] [Fintype ι] [Fintype Pn]
local notation "q" => (Fintype.card K : ℚ)
lemma qpos : 0 < q := by exact_mod_cast Fintype.card_pos
lemma Pr_card {p : K → Prop} {D : ℕ} (h : #{z | p z} ≤ D) : Pr p ≤ D / q := by
  unfold Pr; gcongr
lemma mark {Ω β : Type} [Fintype Ω] (J : Finset β) (E : β → Ω → Prop) {b c : ℚ} (hc : 0 < c) (h : ∀ j ∈ J, Pr (E j) ≤ b) :
    Pr (fun ω => c ≤ #{j ∈ J | E j ω}) ≤ #J * b / c :=
  (markov J (fun _ => 1) (by simp) E hc _ fun ω e => by simpa using e).trans (by gcongr; simpa using sum_le_card_nsmul _ _ _ h)
def fld {V : Type} [AddCommGroup V] [Module K V] {a l} (z : K) (f : Grid (a :: l) → V) (c : Grid l) : V := ∑ u : Fin (a + 1), z ^ u.1 • f (u, c)
abbrev Orc (ι K : Type) (l) := ι → Option (Grid l → K)
variable (gen : ι → I → K) {a : ℕ} {l : List ℕ}
/-- columns that the array f fits -/
noncomputable def ag (u : Orc ι K l) (f : Grid l → I → K) : Finset ι := {x | u x = some fun c => gen x ⬝ᵥ f c}
lemma dot_fld (y : I → K) (z : K) (f : Grid (a :: l) → I → K) (c) : y ⬝ᵥ fld z f c = fld z (fun c => y ⬝ᵥ f c) c := by simp [fld, dotProduct_sum]
lemma ag_one {u : Orc ι K (a :: l)} {f x} (n : x ∉ ag gen u f) : Pr (fun z : K => x ∈ ag gen (fun x => (u x).map (fld z)) (fld z f)) ≤ a / q := by
  simp only [ag, mem_filter, mem_univ, true_and, dot_fld] at n ⊢
  cases e : u x with
  | none => rw [Pr_false (by simp)]; positivity
  | some s =>
    obtain ⟨c, h⟩ := Function.ne_iff.1 fun y => n (e.trans (congrArg some y))
    exact (Pr_mono fun z y => congrFun (Option.some.inj y) c.2).trans (Pr_powers (a := fun u => s (u, c.2)) fun y => h (congrFun y c.1))
/-- the pin (y; η) of an array -/
def pn (η : ℕ → K) (y : I → K) (f : Grid l → I → K) : K := ∑ c, wt l (fun d u => η d ^ u) c * y ⬝ᵥ f c
lemma pn_sum {J} [Fintype J] (η y) (w : J → K) (f : J → Grid l → I → K) : pn η y (fun c => ∑ j, w j • f j c) = ∑ j, w j * pn η y (f j) := by
  simp only [pn, dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_sum, mul_left_comm (w _)]; exact sum_comm
lemma pn_cons (η y) (f : Grid (a :: l) → I → K) : pn η y f = ∑ u : Fin (a + 1), η 0 ^ u.1 * pn (fun d => η (d + 1)) y fun c => f (u, c) := by
  simp only [pn, sum_cons, wt, mul_sum, mul_assoc]; exact sum_comm
variable (a0 D : ℕ) (y : Pn → I → K) (η : Pn → ℕ → K) (u : Orc ι K (a :: l)) (α : Pn → ℕ → K)
def Surv (z : K) (m : Grid l → I → K) : Prop := a0 ≤ #(ag gen (fun x => (u x).map (fld z)) m) ∧
  ∀ p, pn (fun d => η p (d + 1)) (y p) m = ∑ j : Fin (a + 1), z ^ j.1 * α p j
def Curve (f : Grid (a :: l) → I → K) : Prop := #{z | ∃ m, Surv gen a0 y η u α z m ∧ m ≠ fld z f} ≤ D
noncomputable def cv : Grid (a :: l) → I → K := epsilon (Curve gen a0 D y η u α)
def Unl (θ : ℚ) : ℕ → (l : List ℕ) → (Pn → ℕ → K) → Orc ι K l → Prop
  | _, [], _, _ => True
  | 0, _ :: _, η, u => ∀ α, ∃ f, Curve gen a0 D y η u α f
  | j + 1, _ :: l, η, u => Pr (fun z : K => ¬ Unl θ j l (fun p d => η p (d + 1)) fun x => (u x).map (fld z)) ≤ θ
section
variable {gen a0 D} {k L : ℕ} (hd : ∀ g ≠ 0, #{x | gen x ⬝ᵥ g = 0} < k)
  (hj : (Fintype.card ι : ℤ) * (a0 - (k - 1 : ℕ)) < (L + 1) * (a0 ^ 2 - Fintype.card ι * (k - 1 : ℕ)))
include hd hj
lemma jlist (u : Orc ι K l) : #{f | a0 ≤ #(ag gen u f)} ≤ L := by
  by_contra x
  obtain ⟨P, s, e⟩ := exists_subset_card_eq (not_le.mp x)
  have : Nonempty P := by rw [nonempty_coe_sort, ← card_pos]; omega
  have := LeafProofGame.johnson (Λ := P) (fun f => ag gen u f) a0 (k - 1) (fun f => (mem_filter.1 (s f.2)).2) fun f g n => by
    obtain ⟨c, h⟩ := Function.ne_iff.1 fun x => n (Subtype.ext x)
    refine Nat.le_sub_one_of_lt (lt_of_le_of_lt (card_le_card fun x m => ?_) (hd _ (sub_ne_zero.2 h)))
    simp only [ag, mem_inter, mem_filter, mem_univ, true_and] at m ⊢
    rw [dotProduct_sub, sub_eq_zero]; exact congrFun (Option.some.inj (m.1.symm.trans m.2)) c
  rw [Fintype.card_coe, e] at this; push_cast at this hj; linarith
variable {H : Type} [Fintype H] (y : H → Pn → I → K) {κ : ℚ} (k0 : 0 ≤ κ)
include k0
lemma good_pr (η : H → Pn → ℕ → K) (hD : a < D) (kill : ∀ f : Grid l → I → K, f ≠ 0 → Pr (fun h => ∀ p, pn (fun d => η h p (d + 1)) (y h p) f = 0) ≤ κ) :
    Pr (fun h => ¬ ∀ α, ∃ f, Curve gen a0 D (y h) (η h) u α f) ≤ (q * L / (D - a : ℕ)) ^ (a + 2) * κ := by
  let P : Finset (K × (Grid l → I → K)) := {s | a0 ≤ #(ag gen (fun x => (u x).map (fld s.1)) s.2)}
  have cP : #P ≤ L * Fintype.card K := (card_le_mul_card_image (f := Prod.fst) P L fun z _ => le_trans
    (card_le_card_of_injOn Prod.snd (fun s m => by
      obtain ⟨n, rfl⟩ := mem_filter.1 (mem_coe.1 m); exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 n).2⟩))
      fun s m t n e => Prod.ext ((mem_filter.1 m).2.trans (mem_filter.1 n).2.symm) e) (jlist hd hj fun x => (u x).map (fld z))).trans (by gcongr; exact card_le_univ _)
  let cur := fun (t : Fin (a + 1) → K × (Grid l → I → K)) (z : K) c => ∑ j, (Lagrange.basis univ (fun j => (t j).1) j).eval z • (t j).2 c
  have D0 : (0 : ℚ) < (D - a : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hD
  refine le_trans (Pr_mono fun h n => ?_) ((mark (Fintype.piFinset (fun _ => P) ×ˢ P) (fun t h => t.2.2 ≠ cur t.1 t.2.1 ∧
    ∀ p, pn (fun d => η h p (d + 1)) (y h p) (t.2.2 - cur t.1 t.2.1) = 0) (c := (D - a : ℕ) ^ (a + 2)) (b := κ) (by positivity) fun t _ => ?_).trans ?_)
  · simp only [Curve, not_forall, not_exists, not_le] at n
    obtain ⟨α, n⟩ := n
    set S := Surv gen a0 (y h) (η h) u α
    let Z : Finset K := {z | ∃ m, S z m}
    choose m hm using fun z : Z => (mem_filter.1 z.2).2
    have cZ : D < #Z := (n 0).trans_le (card_le_card fun z e => by
      obtain ⟨_, e, -⟩ := (mem_filter.1 e).2; exact mem_filter.2 ⟨mem_univ _, _, e⟩)
    let T := fun (e : Fin (a + 1) ↪ Z) j => ((e j).1, m (e j))
    have key : ∀ e, D - a ≤ #{s ∈ P | s.2 ≠ cur (T e) s.1 ∧ ∀ p, pn (fun d => η h p (d + 1)) (y h p) (s.2 - cur (T e) s.1) = 0} := fun e => by
      have inj : Set.InjOn (fun j => (T e j).1) (univ : Finset (Fin (a + 1))) := fun i _ j _ x => e.injective (Subtype.ext x)
      have dg : ∀ j, (Lagrange.basis univ (fun j => (T e j).1) j).natDegree < a + 1 := fun j => by
        rw [Lagrange.natDegree_basis inj (mem_univ _)]; simp
      refine le_trans (by omega) ((n fun c => ∑ j, (Lagrange.basis univ (fun j => (T e j).1) j).coeff c.1 • (T e j).2 c.2).le.trans
        ((card_le_card fun z x => ?_).trans (card_image_le (f := Prod.fst))))
      obtain ⟨g, s, x⟩ := (mem_filter.1 x).2
      refine mem_image.2 ⟨(z, g), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, s.1⟩, fun w => x (w.trans (funext fun c => ?_)), fun p => ?_⟩, rfl⟩
      · simp only [cur, fld, eval_eq_sum_range' (dg _), Finset.sum_range, sum_smul, smul_sum, smul_smul, mul_comm (z ^ _)]; exact sum_comm
      · have : pn (fun d => η h p (d + 1)) (y h p) (g - cur (T e) z) = pn (fun d => η h p (d + 1)) (y h p) g - pn (fun d => η h p (d + 1)) (y h p) (cur (T e) z) := by
          simp [pn, mul_sub]
        have i := congrArg (eval z) (Lagrange.eq_interpolate (f := ∑ j : Fin (a + 1), monomial j (α p j)) inj
          ((degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (by simp)).2 fun j _ => (degree_monomial_le _ _).trans_lt (by simpa using mod_cast j.2))))
        rw [this, s.2, pn_sum, sub_eq_zero]
        simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, eval_monomial] at i
        refine (sum_congr rfl fun _ _ => mul_comm ..).trans (i.trans (sum_congr rfl fun j _ => ?_))
        rw [(hm (e j)).2 p, mul_comm]; simp only [mul_comm (α p _)]; rfl
    rw [card_filter, sum_product]
    norm_cast
    calc _ ≤ #(univ.image T) • (D - a) := by
          rw [card_image_of_injective _ fun e e' x => Function.Embedding.ext fun j => Subtype.ext (congrArg Prod.fst (congrFun x j)),
            card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, pow_succ, smul_eq_mul]
          exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_sub_le_descFactorial _ _))
      _ ≤ _ := (card_nsmul_le_sum _ _ _ fun t x => by
          obtain ⟨e, -, rfl⟩ := mem_image.1 x; exact (key e).trans_eq (card_filter ..)).trans (sum_le_sum_of_subset fun t x => by
          obtain ⟨e, -, rfl⟩ := mem_image.1 x; exact Fintype.mem_piFinset.2 fun j => mem_filter.2 ⟨mem_univ _, (hm _).1⟩)
  · by_cases e : t.2.2 = cur t.1 t.2.1
    · rw [Pr_false fun _ x => x.1 e]; exact k0
    · exact (Pr_mono fun _ x => x.2).trans (kill _ (sub_ne_zero.2 e))
  · rw [card_product, Fintype.card_piFinset_const, div_pow, div_mul_eq_mul_div, ← pow_succ]
    have : (#P : ℚ) ≤ q * L := by rw [mul_comm]; exact_mod_cast cP
    push_cast; gcongr
lemma unl_pr {θ : ℚ} (t0 : 0 < θ) : ∀ j l (η : H → Pn → ℕ → K) (u : Orc ι K l), (∀ a ∈ l, a < D) →
    (∀ f : Grid (l.drop (j + 1)) → I → K, f ≠ 0 → Pr (fun h => ∀ p, pn (fun d => η h p (d + 1 + j)) (y h p) f = 0) ≤ κ) →
    Pr (fun h => ¬ Unl gen a0 D (y h) θ j l (η h) u) ≤ (q * L / (D - l.getD j 0 : ℕ)) ^ (l.getD j 0 + 2) * κ / θ ^ j
  | _, [], _, _, _, _ => by rw [Pr_false (by simp [Unl])]; positivity
  | 0, a :: l, η, u, h, x => by rw [pow_zero, div_one]; exact good_pr u hd hj y k0 η (h a (by simp)) x
  | j + 1, a :: l, η, u, h, x => by
    have := qpos (K := K)
    refine le_trans (Pr_mono fun h n => ?_) ((mark univ (fun (z : K) h => ¬ Unl gen a0 D (y h) θ j l (fun p d => η h p (d + 1)) fun x => (u x).map (fld z))
      (c := θ * q) (by positivity) fun z _ => unl_pr t0 j l (fun h p d => η h p (d + 1)) _ (fun b e => h b (by simp [e])) x).trans_eq ?_)
    · have n := (not_le.1 n).le
      unfold Pr at n
      rw [le_div_iff₀ this] at n; convert n
    · rw [card_univ, List.getD_cons_succ, pow_succ θ]; field_simp
end
def prv (z v : K) (c : Fin (2 * a) → K) : K := z ^ a * v + ∑ j : Fin (2 * a), z ^ (if j.1 < a then j.1 else j.1 + 1) * c j
def fla (z : K) (A : Grid (a :: l) → I → K) (c : Grid l) : I → K := ∑ u : Fin (a + 1), z ^ (a - u.1) • A (u, c)
lemma prv_pr {A f : Grid (a :: l) → I → K} {v} (n : ∑ c, A c ⬝ᵥ f c ≠ v) (m : Fin (2 * a) → K) : Pr (fun z => ∑ c, fla z A c ⬝ᵥ fld z f c = prv z v m) ≤ (2 * a : ℕ) / q := by
  refine le_trans (Pr_mono fun z e => ?_) (Pr_poly (g := ∑ c, ∑ i : Fin (a + 1), ∑ j : Fin (a + 1), monomial (i + (a - j)) (A (j, c) ⬝ᵥ f (i, c)) -
    (monomial a v + ∑ j : Fin (2 * a), monomial (if j.1 < a then j.1 else j.1 + 1) (m j))) (fun z => n ?_) ((natDegree_sub_le _ _).trans (max_le
    (natDegree_sum_le_of_forall_le _ _ fun _ _ => natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_sum_le_of_forall_le _ _ fun _ _ =>
      (natDegree_monomial_le _).trans (by omega)) ((natDegree_add_le _ _).trans (max_le ((natDegree_monomial_le _).trans (by omega))
      (natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans (by split <;> omega)))))))
  · simp only [fla, fld, prv, dotProduct_sum, sum_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_sum] at e
    simp only [eval_sub, eval_add, eval_finsetSum, eval_monomial, sub_eq_zero]
    refine Eq.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring) (e.trans (by simp only [mul_comm]))
  · have := congrArg (coeff · a) (sub_eq_zero.1 z)
    simp only [coeff_add, finsetSum_coeff, coeff_monomial, ite_true] at this
    rw [sum_eq_zero (s := (univ : Finset (Fin (2 * a)))) fun j _ => ite_eq_right (by split <;> omega), add_zero] at this
    rw [← this, sum_cons]
    refine sum_congr rfl fun o _ => sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i (fun j _ n => ite_eq_right (by omega)) (by simp), ite_eq_left (by omega)]
variable (d : ℕ)
lemma fold_step {f} (C : Curve gen a0 D y η u α f) (hd : 0 < d) (A v) (m : Fin (2 * a) → K) : Pr (fun z => ¬ ∀ g, Surv gen a0 y η u α z g → ∑ c, fla z A c ⬝ᵥ g c = prv z v m →
    g = fld z f ∧ ∑ c, A c ⬝ᵥ f c = v ∧ (∀ p, ∀ j : Fin (a + 1), pn (fun d => η p (d + 1)) (y p) (fun c => f (j, c)) = α p j) ∧
      #(ag gen (fun x => (u x).map (fld z)) g) ≤ #(ag gen u f) + d) ≤ (a * (Fintype.card ι / d + 2) + D) / q := by
  have b1 := Pr_card (p := fun z => ∃ m, Surv gen a0 y η u α z m ∧ m ≠ fld z f) (D := D) (by unfold Curve at C; convert C)
  have := qpos (K := K)
  by_cases fit : ∀ p, ∀ j : Fin (a + 1), pn (fun d => η p (d + 1)) (y p) (fun c => f (j, c)) = α p j
  · have b3 := mark (ag gen u f)ᶜ _ (c := d) (by positivity) fun x hx => ag_one gen (mem_compl.mp hx)
    have b4 : Pr (fun z => ∑ c, A c ⬝ᵥ f c ≠ v ∧ ∑ c, fla z A c ⬝ᵥ fld z f c = prv z v m) ≤ (2 * a : ℕ) / q := by
      by_cases e : ∑ c, A c ⬝ᵥ f c = v
      · rw [Pr_false fun _ x => x.1 e]; positivity
      · exact (Pr_mono fun _ x => x.2).trans (prv_pr e m)
    refine le_trans (Pr_mono fun z n => ?_) ((Pr_or (Pr_or b3 b1) b4).trans ?_)
    · by_contra x; simp only [not_or, not_exists, not_and, not_not, not_le] at x
      refine n fun g s e => ?_
      obtain rfl := x.1.2 g s
      refine ⟨rfl, by_contra fun y => x.2 y e, fit, (card_le_card fun y m => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_left (Nat.cast_lt.1 x.1.1).le _))⟩
      by_cases w : y ∈ ag gen u f <;> simp [w, m]
    · have : (#(ag gen u f)ᶜ : ℚ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ _
      refine le_trans (b := Fintype.card ι * (a / q) / d + D / q + (2 * a : ℕ) / q) (by gcongr) (le_of_eq ?_)
      push_cast; ring
  · push Not at fit
    obtain ⟨p, j, n⟩ := fit
    refine le_trans (Pr_mono fun z e => ?_) ((Pr_or b1 (Pr_powers (a := fun j : Fin (a + 1) => pn (fun d => η p (d + 1)) (y p) fun c => f (j, c))
      (b := fun j => α p j) fun e => n (congrFun e j))).trans ?_)
    · by_contra x; simp only [not_or, not_exists, not_and, not_not] at x
      refine e fun g s _ => ?_
      obtain rfl := x.1 g s
      exact absurd ((pn_sum ..).symm.trans (s.2 p)) x.2
    · rw [← add_div, add_comm]; gcongr
      have : (0 : ℚ) ≤ a * (Fintype.card ι / d + 1) := by positivity
      simp only [Nat.add_sub_cancel]; linarith
variable (ι) in
/-- the fold step.  nk reads the pin parts off the message; returns fold weights, A, v, al -/
noncomputable def folds : (l : List ℕ) → (ℕ → ℚ) → (Pn → ℕ → K) → ((Pn → ℕ → K) → Pn → ℕ → K) → (Grid l → I → K) → K →
    Pt ((Grid l → K) × (I → K) × K × (Pn → K))
  | [], _, _, nk, A, v => ret (fun _ => 1, A (), v, fun p => nk 0 p 0)
  | a :: l, θ, η, nk, A, v => round ((a * (Fintype.card ι / d + 2) + D) / q + ∑ j ∈ range l.length, θ (j + 1)) ((Fin (2 * a) → K) × (Pn → ℕ → K)) K
      inferInstance fun m z => (folds l (fun j => θ (j + 1)) (fun p d => η p (d + 1)) (fun β p j => if j = 0 then
        ∑ i : Fin (a + 1), z ^ i.1 * nk m.2 p i - ∑ i : Fin (l.headD 0), η p 1 ^ (i.1 + 1) * β p (i + 1) else β p j) (fla z A) (prv z v m.1)).bind
      fun o => ret (fun c => z ^ c.1.1 * o.1 c.2, o.2)
def Fit : (l : List ℕ) → (Pn → ℕ → K) → Orc ι K l → ((Pn → ℕ → K) → Pn → ℕ → K) → (Grid l → I → K) → Prop
  | [], _, _, nk, f => ∀ p, y p ⬝ᵥ f () = nk 0 p 0
  | a :: _, η, u, nk, f => ∃ β, f = cv gen a0 D y η u (nk β) ∧ ∀ p, ∀ j : Fin (a + 1), pn (fun d => η p (d + 1)) (y p) (fun c => f (j, c)) = nk β p j
/-- columns whose fold is the word of g -/
noncomputable def agf (u : Orc ι K l) (w : Grid l → K) (g : I → K) : Finset ι := {x | (u x).map (fun s => ∑ c, w c * s c) = some (gen x ⬝ᵥ g)}
theorem folds_ok (hd : 0 < d) : ∀ l θ η nk A v (u : Orc ι K l), (∀ j < l.length, Unl gen a0 D y (θ j) j l η u) →
    Holds (fun o => ∀ g, a0 + l.length * d ≤ #(agf gen u o.1 g) → (∀ p, y p ⬝ᵥ g = o.2.2.2 p) → o.2.1 ⬝ᵥ g = o.2.2.1 →
      ∃ f, ∑ c, o.1 c • f c = g ∧ ∑ c, A c ⬝ᵥ f c = v ∧ Fit gen a0 D y l η u nk f ∧ #(agf gen u o.1 g) ≤ #(ag gen u f) + l.length * d) (folds ι D d l θ η nk A v)
  | [], _, _, _, _, _, u, _ => .ret fun g _ b c => ⟨fun _ => g, by rw [sum_nil, one_smul], by rwa [sum_nil], b, (card_le_card fun x m => by
      simp only [agf, ag, mem_filter, mem_univ, true_and, sum_nil, one_mul, Option.map_eq_some_iff] at m ⊢
      obtain ⟨s, e, m⟩ := m; exact e.trans (congrArg some (funext fun _ => m))).trans (Nat.le_add_right ..)⟩
  | a :: l, θ, η, nk, A, v, u, h => by
    refine .round _ (fun m => Pr_or (fold_step gen a0 D y η u (nk m.2) d (epsilon_spec (h 0 (by simp) _)) hd A v m.1)
      (union (range l.length) _ _ (fun j e => h (j + 1) (by simpa using e)) _ fun _ => id)) fun m z n => ?_
    simp only [not_or, not_not, not_exists, not_and] at n
    refine (folds_ok hd l _ _ _ _ _ _ fun j e => n.2 j (mem_range.2 e)).bind fun o ih => .ret fun g a1 a2 a3 => ?_
    have e : agf gen u (fun c => z ^ c.1.1 * o.1 c.2) g = agf gen (fun x => (u x).map (fld z)) o.1 g := by
      simp only [agf, Option.map_map, Function.comp_def, fld, sum_cons, smul_eq_mul, mul_sum, mul_assoc, mul_left_comm]
    dsimp only at a1 ⊢
    rw [e, List.length_cons, add_mul, one_mul] at a1 ⊢
    obtain ⟨f, b1, b2, b3, b4⟩ := ih g (by omega) a2 a3
    refine (n.1 f ⟨by omega, fun p => ?_⟩ b2).elim fun c1 ⟨c2, c3, c4⟩ => ?_
    swap
    · exact ⟨_, by rw [fold_cons (fun j : Fin (a + 1) => z ^ j.1), ← b1, c1]; rfl, c2, ⟨m.2, rfl, c3⟩, by omega⟩
    cases l with
    | nil => simpa [pn, sum_nil, wt] using b3 p
    | cons b l =>
      obtain ⟨β, -, b3⟩ := b3
      rw [pn_cons]; simp only [b3]; rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero, one_mul, ite_true, Fin.val_succ, Nat.succ_ne_zero, ite_false]
      exact sub_add_cancel ..
end SampledLists.TerminalLayers
#print axioms SampledLists.TerminalLayers.unl_pr
#print axioms SampledLists.TerminalLayers.folds_ok
