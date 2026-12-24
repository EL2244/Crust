import Vrf.Lattice.Proof.Correct.Body
/-! Reading is injective. -/
namespace Vrf.Lattice.Coding
open Common (Bytes)
variable {α β : Type}

/-- The result and the integer that is left fix the integer that was read. -/
def Inj (a : StateM ℕ α) : Prop := ∀ M M', a M = a M' → M = M'
/-- Each result meets `p`. -/
def Gives (a : StateM ℕ α) (p : α → Prop) : Prop := ∀ M, p (a M).1
theorem Inj.pure (x : α) : Inj (pure x) := fun _ _ h => congrArg Prod.snd h
theorem Inj.bind {a : StateM ℕ α} {f : α → StateM ℕ β} {p : α → Prop} (ha : Inj a) (hp : Gives a p) (hf : ∀ x, Inj (f x))
    (hr : ∀ x x' M M', p x → p x' → (f x M).1 = (f x' M').1 → x = x') : Inj (a >>= f) := fun M M' h => by
  change f (a M).1 (a M).2 = f (a M').1 (a M').2 at h
  have e := hr _ _ _ _ (hp M) (hp M') (congrArg Prod.fst h)
  rw [← e] at h
  exact ha _ _ (Prod.ext e (hf _ _ _ h))
theorem Inj.map {a : StateM ℕ α} {f : α → β} {p : α → Prop} (ha : Inj a) (hp : Gives a p)
    (hr : ∀ x x', p x → p x' → f x = f x' → x = x') : Inj (a >>= fun x => Pure.pure (f x)) :=
  ha.bind hp (fun _ => .pure _) fun x x' _ _ => hr x x'
theorem Inj.inOrder {n : ℕ} {f : Fin n → StateM ℕ α} (h : ∀ i, Inj (f i)) : Inj (inOrder n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih =>
    exact (h 0).bind (p := fun _ => True) (fun _ => trivial)
      (fun a => (ih fun i => h i.succ).map (p := fun _ => True) (fun _ => trivial) fun _ _ _ _ e => (Fin.cons_injective2 e).2)
      fun _ _ _ _ _ _ e => congrFun e 0
theorem Gives.inOrder {n : ℕ} {f : Fin n → StateM ℕ α} {p : Fin n → α → Prop} (h : ∀ i, Gives (f i) (p i)) :
    Gives (inOrder n f) fun v => ∀ i, p i (v i) := by
  induction n with
  | zero => exact fun _ i => i.elim0
  | succ n ih => exact fun M i => Fin.cases (h 0 M) (fun i => ih (p := fun i => p i.succ) (fun i => h i.succ) _ i) i

theorem inj_hinted (δ : ℕ) {ℓ n : ℕ} (d : Fin (ℓ + 1)) (W : ℤ) (u : Vec n) : Inj (hinted δ d W u) :=
  .inOrder fun i => .inOrder fun k => by
    dsimp only
    split_ifs with h
    · refine Inj.map (read_injective (hint_sum h)) (p := fun _ => True) (fun _ => trivial) fun x x' _ _ e => ?_
      unfold way at e; split_ifs at e <;> omega
    · exact .pure _
theorem gives_hinted (δ : ℕ) {ℓ n : ℕ} (d : Fin (ℓ + 1)) (W : ℤ) (u : Vec n) :
    Gives (hinted δ d W u) fun v => ∀ i k, v i k = u i k / W ∨ v i k = u i k / W + way W (u i k) :=
  Gives.inOrder (α := Fin 256 → ℤ) (p := fun i v => ∀ k, v k = u i k / W ∨ v k = u i k / W + way W (u i k)) fun i =>
    Gives.inOrder (p := fun k v => v = u i k / W ∨ v = u i k / W + way W (u i k)) fun k M => by
      dsimp only
      split_ifs with h
      · have := hint_read_lt h M
        show u i k / W + way W (u i k) * (((hintTable _).read M).1 : ℕ) = _ ∨ u i k / W + way W (u i k) * (((hintTable _).read M).1 : ℕ) = _
        generalize ((hintTable _).read M).1 = s at this
        interval_cases s <;> simp
      · exact .inl (by show _ + _ * ((0 : ℕ) : ℤ) = _; simp)

theorem low_digits {A y y' u u' : ℤ} (h : 0 ≤ y ∧ y < A) (h' : 0 ≤ y' ∧ y' < A) (e : y + A * u = y' + A * u') : y = y' := by
  have := congrArg (· % A) e
  simpa [Int.emod_eq_of_lt, h, h'] using this
theorem inj_digits (M : Masked) (hB : 0 < M.logB) (δ : ℕ) {n : ℕ} (φ : Blocks M.ℓ n) : Inj (M.digits (hinted δ) φ) := by
  have B2 : (2 : ℤ) ≤ M.B := by exact_mod_cast Nat.le_self_pow hB.ne' 2
  have key (e : ℕ) (he : e ≤ M.ℓ) : let a : StateM ℕ (Vec n) := ((List.finRange M.ℓ).take e).foldlM (init := (0 : Vec n)) fun y d => do
        let u ← hinted δ d.castSucc (M.q / M.B : ℕ) fun i => .of fun k => (φ d i k - (M.q / M.B ^ (d.val + 1) : ℕ) * y i k) % M.q
        Pure.pure fun i => .of fun k => y i k + M.B ^ d.val * (u i k % M.B)
      Inj a ∧ Gives a fun y => ∀ i k, 0 ≤ y i k ∧ y i k < M.B ^ e := by
    induction e with
    | zero => exact ⟨.pure _, fun _ _ _ => ⟨le_rfl, one_pos⟩⟩
    | succ e ih =>
      have he' : e < M.ℓ := he
      obtain ⟨i1, i2⟩ := ih he'.le
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa), Option.toList_some, List.foldlM_append]
      simp only [List.foldlM_cons, List.foldlM_nil, bind_pure, List.getElem_finRange, Fin.cast_mk]
      refine ⟨i1.bind i2 (fun y => (inj_hinted _ _ _ _).map (gives_hinted _ _ _ _) fun u u' h h' e => ?_) fun y y' _ _ h h' e => ?_,
        fun N i k => ?_⟩
      · funext i k
        have e := congrFun (congrFun e i) k
        have e : u i k % M.B = u' i k % M.B := mul_left_cancel₀ (by positivity) (add_left_cancel e)
        have : |u' i k - u i k| < M.B := by
          have := h i k; have := h' i k; rw [abs_lt]; unfold way at *; split_ifs at * <;> omega
        exact (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (Int.ModEq.dvd e) this)).symm
      · funext i k; exact low_digits (h i k) (h' i k) (congrFun (congrFun e i) k)
      · have h (y u : ℤ) (h : 0 ≤ y ∧ y < M.B ^ e) : 0 ≤ y + M.B ^ e * (u % M.B) ∧ y + M.B ^ e * (u % M.B) < M.B ^ (e + 1) := by
          have := Int.emod_nonneg u (b := M.B) (by omega); have := Int.emod_lt_of_pos u (b := M.B) (by omega)
          rw [pow_succ]; constructor <;> nlinarith
        exact h _ _ (i2 N i k)
  obtain ⟨i1, i2⟩ := key M.ℓ le_rfl
  rw [List.take_of_length_le (by simp)] at i1 i2
  refine i1.bind i2 (fun y => (inj_hinted _ _ _ _).map (p := fun _ => True) (fun _ => trivial) fun u u' _ _ e => ?_) fun y y' _ _ h h' e => ?_
  · funext i k; exact mul_left_cancel₀ (by positivity) (sub_right_injective (congrFun (congrFun e i) k))
  · funext i k
    have l (u u' : ℤ) (e : y i k - M.B ^ M.ℓ * u = y' i k - M.B ^ M.ℓ * u') : y i k = y' i k :=
      low_digits (u := -u) (u' := -u') (h i k) (h' i k) (by linarith)
    exact l _ _ (congrFun (congrFun e i) k)

theorem inj_shift {f : Table} (hf : f.sum = 2 ^ 16) (C : ℤ) : Inj ((fun s : ℕ => (s : ℤ) - C) <$> f.read) :=
  Inj.map (f := fun s : ℕ => (s : ℤ) - C) (read_injective hf) (p := fun _ => True) (fun _ => trivial) fun _ _ _ _ e => by omega
end Vrf.Lattice.Coding
