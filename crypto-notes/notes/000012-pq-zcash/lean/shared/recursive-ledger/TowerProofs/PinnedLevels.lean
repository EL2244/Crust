import TowerProofs.IopToolkit
import JohnsonCounting
/-! Pinned levels, combinatorial part: lists, lines, luck, one fold, in the index order of the code. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
variable {K : Type} [Field K] [Fintype K]
def Sup (N : ℕ) (f : ℕ → K) : Prop := ∀ i, N ≤ i → f i = 0
/-- a linear code of length n and dimension k, by its generator table -/
structure Code (K : Type) where
  (n k : ℕ)
  gen : ℕ → ℕ → K
abbrev Orc (K : Type) := ℕ → Option (ℕ → K)
def ofold (r : K) (u : Orc K) : Orc K := fun x => (u x).map (fold r)
def ofolds (rs : List K) (u : Orc K) : Orc K := fun x => (u x).map (folds rs)
theorem ofolds_snoc (rs r) (u : Orc K) : ofolds (rs ++ [r]) u = ofold r (ofolds rs u) := by
  funext x; simp only [ofolds, ofold]; cases u x <;> simp
theorem ofolds_nil (u : Orc K) : ofolds [] u = u := by funext x; simp only [ofolds]; cases u x <;> simp
def quad (v c0 c1 r : K) : K := c0 + r * (v - 2 * c0 - c1 + r * c1)
theorem quad_pr {t : K → K} (d : Deg 2 t) {v} (n : v ≠ t 0 + t 1) (c0 c1) : (pr fun r => quad v c0 c1 r = t r) ≤ 2 / Fintype.card K := by
  have := ((Deg.const c0).add (Deg.id.mul (Deg.lin (v - 2 * c0 - c1) c1))).pr d fun e => n (by
    rw [← congrFun e 0, ← congrFun e 1]; ring)
  simpa [quad] using this
theorem ip_deg (n) (A f : ℕ → K) : Deg 2 fun z => ip n (fold z A) (fold z f) := Deg.sum _ fun i _ => (fold_deg A i).mul (fold_deg f i)
theorem ip_succ (n) (A f : ℕ → K) : ip (n + 1) A f = ip n (fold 0 A) (fold 0 f) + ip n (fold 1 A) (fold 1 f) := by
  simp [ip, sum_pow, sum_add_distrib]
theorem Sup.fold {N} {f : ℕ → K} (h : Sup (2 * N) f) (r) : Sup N (fold r f) := fun i hi => by
  simp [TowerProofs.fold, h (2 * i) (by omega), h (2 * i + 1) (by omega)]
theorem card_dep {α β : Type} (A : Finset α) (B : Finset β) (p : α → Prop) (r : α → β → Prop) {a b : ℕ} (ha : a ≤ #{x ∈ A | p x})
    (hb : ∀ x ∈ A, p x → b ≤ #{y ∈ B | r x y}) : a * b ≤ #{t ∈ A ×ˢ B | p t.1 ∧ r t.1 t.2} := by
  rw [card_filter, sum_product]
  calc _ ≤ ∑ x ∈ A, if p x then b else 0 := by rw [← sum_filter, sum_const, smul_eq_mul]; gcongr
    _ ≤ _ := sum_le_sum fun x hx => by
      split_ifs with h
      · simpa [h] using hb x hx h
      · exact Nat.zero_le _
namespace Code
variable (c : Code K)
def enc (x : ℕ) (g : ℕ → K) : K := ∑ I ∈ range c.k, g I * c.gen x I
def Dist : Prop := ∀ g, (∃ I < c.k, g I ≠ 0) → #{x : Fin c.n | c.enc x g = 0} < c.k
/-- column x of the array of 2^h rows: row ρ holds the entries ρ + 2^h I -/
def col (h : ℕ) (f : ℕ → K) (x ρ : ℕ) : K := c.enc x fun I => f (ρ + 2 ^ h * I)
noncomputable def ag (h : ℕ) (u : Orc K) (f : ℕ → K) : Finset (Fin c.n) := {x | ∃ s, u x = some s ∧ ∀ ρ < 2 ^ h, c.col h f x ρ = s ρ}
theorem mem_ag {h u f x} : x ∈ c.ag h u f ↔ ∃ s, u x = some s ∧ ∀ ρ < 2 ^ h, c.col h f x ρ = s ρ := by simp [ag]
theorem col_fold (h r f x) : c.col h (fold r f) x = fold r (c.col (h + 1) f x) := by
  funext ρ; simp only [col, enc, fold, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun I _ => ?_
  rw [show 2 * (ρ + 2 ^ h * I) + 1 = 2 * ρ + 1 + 2 ^ (h + 1) * I by ring, show 2 * (ρ + 2 ^ h * I) = 2 * ρ + 2 ^ (h + 1) * I by ring]; ring
theorem ag_fold (h r u f) : c.ag (h + 1) u f ⊆ c.ag h (ofold r u) (fold r f) := by
  intro x; simp only [ag, mem_filter, mem_univ, true_and]
  rintro ⟨s, e, a⟩
  refine ⟨fold r s, by simp [ofold, e], fun ρ l => ?_⟩
  rw [col_fold]; simp only [fold]; rw [a _ (by rw [pow_succ]; omega), a _ (by rw [pow_succ]; omega)]
theorem ag_one {h u f x} (n : x ∉ c.ag (h + 1) u f) : (pr fun z => x ∈ c.ag h (ofold z u) (fold z f)) ≤ 1 / Fintype.card K := by
  simp only [mem_ag, ofold] at n ⊢
  cases e : u x with
  | none => rw [pr_false (by simp)]; positivity
  | some s =>
    refine le_trans (pr_mono fun z => ?_) (fold_nz (N := 2 ^ h) (f := fun ρ => c.col (h + 1) f x ρ - s ρ) ?_)
    · rintro ⟨_, ⟨⟩, a⟩ ⟨i, hi, b⟩
      have := a i hi; rw [col_fold] at this; simp only [fold] at this b; exact b (by linear_combination this)
    · by_contra y; push Not at y
      exact n ⟨s, e, fun ρ l => sub_eq_zero.mp (y ρ (by rwa [pow_succ'] at l))⟩
variable {c}
theorem ag_inter (d : c.Dist) {h u f g} (hf : Sup (2 ^ h * c.k) f) (hg : Sup (2 ^ h * c.k) g) (n : f ≠ g) : #(c.ag h u f ∩ c.ag h u g) < c.k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp n
  have l : i < 2 ^ h * c.k := by by_contra x; exact hi (by rw [hf i (by omega), hg i (by omega)])
  refine lt_of_le_of_lt (card_le_card fun x => ?_) (d (fun I => f (i % 2 ^ h + 2 ^ h * I) - g (i % 2 ^ h + 2 ^ h * I))
    ⟨i / 2 ^ h, Nat.div_lt_of_lt_mul l, by rw [Nat.mod_add_div]; exact sub_ne_zero.mpr hi⟩)
  simp only [ag, mem_inter, mem_filter, mem_univ, true_and]
  rintro ⟨⟨s, e, a⟩, s', e', b⟩
  cases e.symm.trans e'
  have := (a _ (Nat.mod_lt i (by positivity))).trans (b _ (Nat.mod_lt i (by positivity))).symm
  simp only [col, enc] at this ⊢
  simp only [sub_mul, sum_sub_distrib, this, sub_self]
/-- the list bound -/
theorem list (d : c.Dist) {a L : ℕ} (j : (c.n : ℤ) * (a - (c.k - 1 : ℕ)) < (L + 1) * (a ^ 2 - c.n * (c.k - 1 : ℕ))) (h u) :
    ∃ P : Finset (ℕ → K), #P ≤ L ∧ ∀ f, f ∈ P ↔ Sup (2 ^ h * c.k) f ∧ a ≤ #(c.ag h u f) := by
  have key : ∀ P : Finset (ℕ → K), (∀ f ∈ P, Sup (2 ^ h * c.k) f ∧ a ≤ #(c.ag h u f)) → #P ≠ L + 1 := by
    intro P hP e
    have : Nonempty P := by rw [nonempty_coe_sort, ← card_pos]; omega
    have := LeafProofGame.johnson (Λ := P) (fun f => c.ag h u f) a (c.k - 1) (fun f => (hP _ f.2).2) fun f g n =>
      Nat.le_sub_one_of_lt (by convert ag_inter d (hP _ f.2).1 (hP _ g.2).1 fun x => n (Subtype.ext x))
    rw [Fintype.card_coe, e, Fintype.card_fin] at this; push_cast at this j; linarith
  have fin : {f | Sup (2 ^ h * c.k) f ∧ a ≤ #(c.ag h u f)}.Finite := by
    by_contra x; obtain ⟨P, s, e⟩ := Set.Infinite.exists_subset_card_eq x (L + 1); exact key P (fun f m => s m) e
  refine ⟨fin.toFinset, ?_, by simp⟩
  by_contra x; obtain ⟨P, s, e⟩ := exists_subset_card_eq (not_le.mp x); exact key P (fun f m => by simpa using s m) e
end Code
variable (c : Code K) (a0 D G np h : ℕ) (pt : ℕ → List K) (u : Orc K) (α δ : ℕ → K)
def Surv (z : K) (m : ℕ → K) : Prop := Sup (2 ^ h * c.k) m ∧ a0 ≤ #(c.ag h (ofold z u) m) ∧ ∀ p < np, mle (pt p) m = α p + z * δ p
def IsLine (l : ℕ → K) : Prop := Sup (2 ^ (h + 1) * c.k) l ∧ (#{z | ∃ m, Surv c a0 np h pt u α δ z m ∧ m ≠ fold z l} ≤ D ∨ #{z | ∃ m, Surv c a0 np h pt u α δ z m} ≤ G)
def Good : Prop := ∀ α δ, ∃ l, IsLine c a0 D G np h pt u α δ l
def Unl (θ : ℝ) : ℕ → Orc K → Prop
  | 0, u => Good c a0 D G np h pt u
  | j + 1, u => (pr fun z => ¬ Unl θ j (ofold z u)) ≤ θ
def thru (s t : K × (ℕ → K)) : ℕ → K := fun i => s.2 (i / 2) + ((i % 2 : ℕ) - s.1) / (t.1 - s.1) * (t.2 (i / 2) - s.2 (i / 2))
theorem fold_thru (s t : K × (ℕ → K)) (z) : fold z (thru s t) = fun i => (1 - (z - s.1) / (t.1 - s.1)) * s.2 i + (z - s.1) / (t.1 - s.1) * t.2 i := by
  funext i; have a : (2 * i + 1) / 2 = i := by omega
  simp [fold, thru, a]; ring
variable {c a0 D G np h pt u α δ}
theorem good_pr {H : Type} [Fintype H] (d : c.Dist) {L : ℕ} (j : (c.n : ℤ) * (a0 - (c.k - 1 : ℕ)) < (L + 1) * (a0 ^ 2 - c.n * (c.k - 1 : ℕ)))
    (hD : 0 < D) (pt : H → ℕ → List K) {κ : ℝ} (k0 : 0 ≤ κ)
    (kill : ∀ f, Sup (2 ^ h * c.k) f → f ≠ 0 → (pr fun η => ∀ p < np, mle (pt η p) f = 0) ≤ κ) (u) :
    (pr fun η => ¬ Good c a0 D G np h (pt η) u) ≤ (Fintype.card K * L / D) ^ 3 * κ := by
  choose Q hQ mQ using fun z => Code.list d j h (ofold z u)
  let P : Finset (K × (ℕ → K)) := univ.biUnion fun z => (Q z).image (z, ·)
  have mP : ∀ s, s ∈ P ↔ s.2 ∈ Q s.1 := by
    rintro ⟨z, m⟩; simp only [P, mem_biUnion, mem_univ, true_and, mem_image]
    exact ⟨by rintro ⟨_, _, a, ⟨⟩⟩; exact a, fun a => ⟨_, _, a, rfl⟩⟩
  have cP : #P ≤ Fintype.card K * L := card_biUnion_le_card_mul _ _ _ fun z _ => card_image_le.trans (hQ z)
  have st : ∀ s ∈ P, ∀ t ∈ P, Sup (2 ^ (h + 1) * c.k) (thru s t) := fun s a t b i hi => by
    have : 2 ^ h * c.k ≤ i / 2 := by rw [pow_succ', mul_assoc] at hi; omega
    simp [thru, ((mQ _ _).mp ((mP _).mp a)).1 _ this, ((mQ _ _).mp ((mP _).mp b)).1 _ this]
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  refine le_trans (pr_mono fun η n => ?_) ((markov_card ((P ×ˢ P) ×ˢ P) (fun η t => t.2.2 ≠ fold t.2.1 (thru t.1.1 t.1.2) ∧
    ∀ p < np, mle (pt η p) (t.2.2 - fold t.2.1 (thru t.1.1 t.1.2)) = 0) (t := D ^ 3) (b := κ) (by positivity) ?_).trans ?_)
  · simp only [Good, not_forall, not_exists] at n
    obtain ⟨α, δ, n⟩ := n
    have key : ∀ l, Sup (2 ^ (h + 1) * c.k) l → ∀ z0, D ≤ #{s ∈ P | Surv c a0 np h (pt η) u α δ s.1 s.2 ∧ s.2 ≠ fold s.1 l ∧ s.1 ≠ z0} := by
      intro l hl z0
      have h1 := not_le.mp fun x => n l ⟨hl, .inl x⟩
      refine le_trans (Nat.le_sub_one_of_lt h1) (pred_card_le_card_erase (a := z0) |>.trans ((card_le_card fun z => ?_).trans (card_image_le (f := Prod.fst))))
      simp only [mem_erase, mem_filter, mem_univ, true_and, mem_image]
      rintro ⟨a, m, s, b⟩
      exact ⟨(z, m), ⟨(mP _).mpr ((mQ _ _).mpr ⟨s.1, s.2.1⟩), s, b, a⟩, rfl⟩
    have z : Sup (2 ^ (h + 1) * c.k) (0 : ℕ → K) := fun _ _ => rfl
    have := card_dep (P ×ˢ P) P _ _ (by convert card_dep P P _ _ (by convert key 0 z 0) fun s _ _ => by convert key 0 z s.1)
      fun t m _ => by convert key (thru t.1 t.2) (st _ (mem_product.mp m).1 _ (mem_product.mp m).2) 0
    have e : (D : ℝ) ^ 3 = (D * D * D : ℕ) := by push_cast; ring
    rw [e]; refine Nat.cast_le.mpr (this.trans (card_le_card fun t => ?_))
    simp only [mem_filter]
    rintro ⟨m, ⟨⟨s1, -⟩, s2, -, n2⟩, s3, n3, -⟩
    refine ⟨m, n3, fun p hp => ?_⟩
    have := mle_lin (pt η p) t.2.2 (fold t.2.1 (thru t.1.1 t.1.2)) 1 (-1)
    rw [show t.2.2 - fold t.2.1 (thru t.1.1 t.1.2) = fun i => 1 * t.2.2 i + -1 * fold t.2.1 (thru t.1.1 t.1.2) i by funext i; simp; ring,
      this, fold_thru, mle_lin, s1.2.2 p hp, s2.2.2 p hp, s3.2.2 p hp]
    have := sub_ne_zero.mpr n2
    field_simp; ring
  · intro t m
    simp only [mem_product] at m
    by_cases e : t.2.2 = fold t.2.1 (thru t.1.1 t.1.2)
    · rw [pr_false fun _ x => x.1 e]; exact k0
    refine (pr_mono fun _ x => x.2).trans (kill _ (fun i hi => ?_) (sub_ne_zero.mpr e))
    have := st _ m.1.1 _ m.1.2; rw [pow_succ', mul_assoc] at this
    simp [((mQ _ _).mp ((mP _).mp m.2)).1 i hi, this.fold _ i hi]
  · rw [card_product, card_product, div_pow, div_mul_eq_mul_div]
    have : (#P : ℝ) ≤ Fintype.card K * L := by exact_mod_cast cP
    gcongr; push_cast
    calc _ = (#P : ℝ) ^ 3 := by ring
      _ ≤ _ := by gcongr
theorem unl_pr {H : Type} [Fintype H] {pt : H → ℕ → List K} {b θ : ℝ} (t0 : 0 < θ) (g : ∀ u, (pr fun η => ¬ Good c a0 D G np h (pt η) u) ≤ b) :
    ∀ j u, (pr fun η => ¬ Unl c a0 D G np h (pt η) θ j u) ≤ b / θ ^ j
  | 0, u => by simpa [Unl] using g u
  | j + 1, u => by
    have := markov (fun η z => ¬ Unl c a0 D G np h (pt η) θ j (ofold z u)) t0 fun z => unl_pr t0 g j _
    rw [pow_succ, ← div_div]; simpa only [Unl, not_le] using this
/-- one fold -/
theorem fold_step {l} (L : IsLine c a0 D G np h pt u α δ l) (d m : ℕ) (hG : (G : ℝ) ≤ c.n / (d + 1) + D + 2) (A : ℕ → K) (v c0 c1 : K) :
    (pr fun z => ¬ ∀ g, Surv c a0 np h pt u α δ z g → ip m (fold z A) g = quad v c0 c1 z →
      g = fold z l ∧ ip (m + 1) A l = v ∧ (∀ p < np, ∀ e, mle (e :: pt p) l = α p + e * δ p) ∧
        #(c.ag h (ofold z u) g) ≤ #(c.ag (h + 1) u l) + d) ≤ (c.n / (d + 1) + D + 2) / Fintype.card K := by
  have q : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  obtain ⟨-, L2 | L2⟩ := L
  swap
  · refine (pr_mono fun z n => ?_).trans (pr_card ((Nat.cast_le.mpr L2).trans hG))
    by_contra x; exact n fun g s => absurd ⟨g, s⟩ x
  have b1 : (pr fun z => ∃ m, Surv c a0 np h pt u α δ z m ∧ m ≠ fold z l) ≤ D / Fintype.card K := pr_card (Nat.cast_le.mpr L2)
  by_cases fit : ∀ p < np, ∀ e, mle (e :: pt p) l = α p + e * δ p
  · have b3 := markov_card (c.ag (h + 1) u l)ᶜ (fun z x => x ∈ c.ag h (ofold z u) (fold z l)) (t := d + 1) (by positivity)
      fun x hx => c.ag_one (mem_compl.mp hx)
    have b4 : (pr fun z => v ≠ ip (m + 1) A l ∧ quad v c0 c1 z = ip m (fold z A) (fold z l)) ≤ 2 / Fintype.card K := by
      by_cases e : v = ip (m + 1) A l
      · rw [pr_false fun _ x => x.1 e]; positivity
      · exact (pr_mono fun _ x => x.2).trans (quad_pr (ip_deg m A l) (by rwa [← ip_succ]) c0 c1)
    refine le_trans (pr_or fun z n => ?_) ((add_le_add ((pr_or fun _ x => x).trans (add_le_add b3 b1)) b4).trans ?_)
    · by_contra x; simp only [not_or, not_exists, not_and, not_not, not_le] at x
      refine n fun g s e => ?_
      obtain rfl := x.1.2 g s
      refine ⟨rfl, by by_contra y; exact x.2 (Ne.symm y) e.symm, fit, ?_⟩
      have := x.1.1
      norm_cast at this
      refine (card_le_card fun y m => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_left (Nat.lt_succ_iff.mp this) _))
      by_cases w : y ∈ c.ag (h + 1) u l <;> simp [w, m]
    · have : (#(c.ag (h + 1) u l)ᶜ : ℝ) ≤ c.n := by exact_mod_cast (card_le_univ _).trans (by simp)
      rw [add_div, add_div, mul_one_div, div_right_comm]; gcongr
  · push Not at fit
    obtain ⟨p, hp, e, n⟩ := fit
    have d1 : Deg 1 fun z => mle (pt p) (fold z l) := by
      simp only [mle_eq, ip]; exact Deg.sum _ fun i _ => (fold_deg l i).cmul _
    have b2 := d1.pr (Deg.lin (α p) (δ p)) fun x => n (congrFun x e)
    refine le_trans (pr_or fun z n => ?_) ((add_le_add b1 b2).trans ?_)
    · by_contra x; simp only [not_or, not_exists, not_and, not_not] at x
      refine n fun g s _ => ?_
      obtain rfl := x.1 g s
      exact absurd (s.2.2 p hp) x.2
    · rw [← add_div]; refine div_le_div_of_nonneg_right ?_ q.le
      have : (0 : ℝ) ≤ c.n / (d + 1) := by positivity
      push_cast; linarith
end TowerProofs
