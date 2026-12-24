import Mathlib
/-! Counting forms of Lemmas 2 and 3 (masked shares reveal only the defect), and algebraic identities for the split. -/
open Finset Function
namespace ShareCounting
section Tri
variable {r : ℕ} {C Y : Fin r → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Fintype (C i)]
  [∀ i, AddCommGroup (Y i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
/-- Output i is a surjective affine map of mask block i, which no earlier output uses. The map and offset
may depend on the earlier masks in any way. The order is that of the mask blocks, which need not be the order of sending. -/
def Tri (out : (∀ i, C i) → ∀ i, Y i) : Prop :=
  (∀ c i a j, j < i → out (update c i a) j = out c j) ∧
  ∀ c i, ∃ φ : C i →+ Y i, Surjective φ ∧ ∃ o, ∀ a, out (update c i a) i = φ a + o

theorem fibre {A B} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B] [DecidableEq B]
    (φ : A →+ B) (h : Surjective φ) (o y : B) : #{a | φ a + o = y} * Fintype.card B = Fintype.card A := by
  have := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := φ) (by simp)
  rw [card_univ] at this
  rw [this, mul_comm, ← card_univ, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun b _ => ?_
  simp only [← eq_sub_iff_add_eq]
  exact AddMonoidHom.card_fiber_eq_of_mem_range φ (h _) (h _)

def pre (out : (∀ i, C i) → ∀ i, Y i) (y : ∀ i, Y i) (k : ℕ) : Finset (∀ i, C i) :=
  {c | ∀ i : Fin r, i.val < k → out c i = y i}

theorem step (out : (∀ i, C i) → ∀ i, Y i) (h : Tri out) (y) (k : Fin r) :
    #(pre out y (k+1)) * Fintype.card (Y k) = #(pre out y k) := by
  have d : #(pre out y (k+1) ×ˢ (univ : Finset (C k)))
      = #{p ∈ pre out y k ×ˢ (univ : Finset (C k)) | out (update p.1 k p.2) k = y k} := by
    refine card_nbij' (fun p => (update p.1 k p.2, p.1 k)) (fun p => (update p.1 k p.2, p.1 k)) ?_ ?_ ?_ ?_
    · rintro ⟨c, a⟩ hp
      have hp : ∀ i : Fin r, i.val < k + 1 → out c i = y i := by simpa [pre] using hp
      simp only [pre, coe_filter, mem_product, mem_filter, mem_univ, true_and, and_true, Set.mem_ofPred_eq,
        update_idem, update_eq_self]
      exact ⟨fun i hi => (h.1 c k a i hi).trans (hp i (by omega)), hp k (by omega)⟩
    · rintro ⟨c, a⟩ hp
      have hp : (∀ i : Fin r, i.val < k → out c i = y i) ∧ out (update c k a) k = y k := by
        simpa [pre] using hp
      simp only [pre, mem_coe, mem_product, mem_filter, mem_univ, true_and, and_true]
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact (h.1 c k a i hi).trans (hp.1 i hi)
      · obtain rfl : i = k := Fin.ext hi
        exact hp.2
    · rintro ⟨c, a⟩ _; simp
    · rintro ⟨c, a⟩ _; simp
  rw [card_product, card_univ, card_filter, sum_product] at d
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := C k))
  rw [mul_right_comm, d, sum_mul, ← smul_eq_mul (#(pre out y k)), ← sum_const]
  refine sum_congr rfl fun c _ => ?_
  obtain ⟨φ, s, o, e⟩ := h.2 c k
  simp only [e]; rw [← card_filter]; exact fibre φ s o _

/-- Every prefix of masked outputs is uniform, whatever the witness (out, out' = two witnesses). -/
theorem uniform (out out' : (∀ i, C i) → ∀ i, Y i) (h : Tri out) (h' : Tri out') (y y') (k : ℕ) (hk : k ≤ r) :
    #(pre out y k) = #(pre out' y' k) := by
  induction k with
  | zero => simp [pre]
  | succ k ih =>
    apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := Y ⟨k, hk⟩))
    exact (step out h y ⟨k, hk⟩).trans ((ih (by omega)).trans (step out' h' y' ⟨k, hk⟩).symm)

/-- One element: e = dl - rest(out) by the recursion on shares, and dl = Λ(out, open); equal open gives an equal distribution of any
function G of (masked outputs, e): accept, stop and abort decisions are such G. -/
theorem one_element {K O V : Type*} [AddCommGroup K] [DecidableEq V]
    (out out' : (∀ i, C i) → ∀ i, Y i) (h : Tri out) (h' : Tri out')
    (e e' dl dl' : (∀ i, C i) → K) (rest : (∀ i, Y i) → K) (Λ : (∀ i, Y i) → O → K) (op : O)
    (hC : ∀ c, dl c = e c + rest (out c)) (hC' : ∀ c, dl' c = e' c + rest (out' c))
    (hL : ∀ c, dl c = Λ (out c) op) (hL' : ∀ c, dl' c = Λ (out' c) op)
    (G : (∀ i, Y i) → K → V) (v : V) :
    #{c | G (out c) (e c) = v} = #{c | G (out' c) (e' c) = v} := by
  have a : ∀ c, e c = Λ (out c) op - rest (out c) := fun c => by rw [← hL, hC]; abel
  have a' : ∀ c, e' c = Λ (out' c) op - rest (out' c) := fun c => by rw [← hL', hC']; abel
  have k : ∀ o : (∀ i, C i) → ∀ i, Y i, #{c | G (o c) (Λ (o c) op - rest (o c)) = v}
      = ∑ y ∈ {y | G y (Λ y op - rest y) = v}, #(pre o y r) := fun o => by
    rw [card_eq_sum_card_fiberwise (f := o) (t := ({y | G y (Λ y op - rest y) = v} : Finset _))
      (fun c hc => by simpa using hc)]
    refine sum_congr rfl fun y hy => congrArg _ (Finset.ext fun c => ?_)
    simp only [pre, mem_filter, mem_univ, true_and] at hy ⊢
    exact ⟨fun x i _ => congrFun x.2 i, fun x => have x : o c = y := funext fun i => x i i.2; ⟨x ▸ hy, x⟩⟩
  simp only [a, a', k]
  exact sum_congr rfl fun y _ => uniform out out' h h' y y r le_rfl
end Tri

/-- The verifier's claim c follows a linear recursion on the messages g and on public terms q. Each holder runs it on its shares
alone (cs j), and p runs it on the public terms alone. Then the two sides of the final equation differ by the sum of the holders'
defects plus the public value p r, for all challenges al. -/
theorem defects {K J : Type*} [CommRing K] [Fintype J] (al g q c p : ℕ → K) (gs cs : J → ℕ → K) (fA : K)
    (fs : J → K) (r : ℕ) (h0 : c 0 = ∑ j, cs j 0 + p 0) (hg : ∀ i, g i = ∑ j, gs j i) (hf : fA = ∑ j, fs j)
    (hc : ∀ i, c (i+1) = al i * c i + g i + q i) (hs : ∀ j i, cs j (i+1) = al i * cs j i + gs j i)
    (hp : ∀ i, p (i+1) = al i * p i + q i) : c r - fA = ∑ j, (cs j r - fs j) + p r := by
  have : ∀ i, c i = ∑ j, cs j i + p i := fun i => by
    induction i with
    | zero => exact h0
    | succ i ih => simp only [hc, hs, hp, ih, hg, sum_add_distrib, ← mul_sum]; ring
  rw [sum_sub_distrib, this, hf]; ring

/-- The first two identities of Lemma 6(f), which split one claim into a claim for each half. Characteristic 2. -/
theorem partition {K : Type*} [CommRing K] (h2 : (2 : K) = 0) (c D r x : K) :
    (1+r)*(c + r*D) + r*(c + (1+r)*D) = c ∧ (1+x)*(c + r*D) + x*(c + (1+r)*D) = c + (r+x)*D :=
  ⟨by linear_combination (r*c + r*(1+r)*D) * h2, by linear_combination (x*c + x*r*D) * h2⟩
end ShareCounting
#print axioms ShareCounting.uniform
#print axioms ShareCounting.one_element
#print axioms ShareCounting.defects
#print axioms ShareCounting.partition
