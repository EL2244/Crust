import Vrf.Lattice.Proof.Correct.Plan
/-! A relation between a run with state, a list and a value that is closed under `pure` and `bind` passes through Stretch. -/
namespace Vrf.Lattice.Coding
variable {σ Γ : Type}

structure Closed (T : {α : Type} → StateM σ α → List Γ → α → Prop) : Prop where
  pure : ∀ {α : Type} (x : α), T (pure x) [] x
  bind : ∀ {α β : Type} {a : StateM σ α} {f : α → StateM σ β} {L L' x y}, T a L x → T (f x) L' y → T (a >>= f) (L ++ L') y
/-- The lists `L 0, L 1, …` in a row. -/
def join {n : ℕ} (L : Fin n → List Γ) : List Γ := (List.ofFn L).flatten
theorem mem_join {n : ℕ} {L : Fin n → List Γ} {a} : a ∈ join L ↔ ∃ i, a ∈ L i := by simp [join, List.mem_flatten, List.mem_ofFn]
theorem sum_join {n : ℕ} (L : Fin n → List Γ) (f : Γ → ℝ) : ((join L).map f).sum = ∑ i, ((L i).map f).sum := by
  induction n with
  | zero => simp [join]
  | succ n ih => simpa [join, List.ofFn_succ, Fin.sum_univ_succ] using ih fun i => L i.succ
/-- The result of call number `d` of Cut, with masks. -/
def floors (M : Masked) {n : ℕ} (m : Blocks (M.ℓ + 1) n) (φ : Blocks M.ℓ n) (d : Fin (M.ℓ + 1)) : Vec n :=
  fun i => .of fun k => (M.argument m φ d i k - m d i k) / M.width d
def result (M : Masked) {n : ℕ} (m : Blocks (M.ℓ + 1) n) (φ : Blocks M.ℓ n) : Vec n :=
  fun i => .of fun k => M.running m φ M.ℓ i k - M.B ^ M.ℓ * floors M m φ (Fin.last _) i k

namespace Closed
variable {T : {α : Type} → StateM σ α → List Γ → α → Prop} (h : Closed T)
include h
theorem map {α β : Type} {a : StateM σ α} (f : α → β) {L x} (ha : T a L x) : T (f <$> a) L (f x) := by
  simpa using h.bind (f := fun x => Pure.pure (f x)) ha (h.pure _)
theorem inOrder {α : Type} {n : ℕ} {f : Fin n → StateM σ α} {L x} (hf : ∀ i, T (f i) (L i) (x i)) : T (inOrder n f) (join L) x := by
  induction n with
  | zero => rw [Subsingleton.elim x Fin.elim0]; exact h.pure _
  | succ n ih =>
    have := h.bind (f := fun a => do let v ← Lattice.inOrder n fun i => f i.succ; Pure.pure (Fin.cons a v : Fin (n + 1) → α)) (hf 0)
      (h.bind (f := fun v => Pure.pure (Fin.cons (x 0) v : Fin (n + 1) → α)) (ih fun i => hf i.succ) (h.pure _))
    rw [List.append_nil, show (Fin.cons (x 0) fun i => x i.succ : Fin (n + 1) → α) = x from Fin.cons_self_tail x] at this
    simpa only [join, List.ofFn_succ, List.flatten_cons, Lattice.inOrder] using this
theorem eachCoef {n : ℕ} {f : Fin n → Fin 256 → StateM σ ℤ} {L : Fin n → Fin 256 → List Γ} {x : Vec n} (hf : ∀ i k, T (f i k) (L i k) (x i k)) :
    T (eachCoef n f) (join fun i => join (L i)) x := h.inOrder (α := Fin 256 → ℤ) fun i => h.inOrder (hf i)
theorem digits (M : Masked) {n : ℕ} (m : Blocks (M.ℓ + 1) n) (φ : Blocks M.ℓ n) {cut : Cut σ M.ℓ n} {L}
    (hc : ∀ d, T (cut d (M.width d) (M.argument m φ d)) (L d) (floors M m φ d)) : T (M.digits cut φ) (join L) (result M m φ) := by
  have key (e : ℕ) (he : e ≤ M.ℓ) : T (((List.finRange M.ℓ).take e).foldlM (init := (0 : Vec n)) fun y d => do
      let u ← cut d.castSucc (M.q / M.B : ℕ) fun i => .of fun k => (φ d i k - (M.q / M.B ^ (d.val + 1) : ℕ) * y i k) % M.q
      Pure.pure fun i => .of fun k => y i k + M.B ^ d.val * (u i k % M.B)) ((List.ofFn L).take e).flatten (M.running m φ e) := by
    induction e with
    | zero => exact h.pure _
    | succ e ih =>
      have he' : e < M.ℓ := he
      rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem (by simpa), List.getElem?_eq_getElem (by simp; omega),
        Option.toList_some, Option.toList_some, List.foldlM_append, List.flatten_append, List.getElem_ofFn]
      refine h.bind (ih he'.le) ?_
      have := h.map (fun (u : Vec n) i => Digest.Poly.of fun k => M.running m φ e i k + M.B ^ e * (u i k % M.B)) (hc ⟨e, by omega⟩)
      simpa [Masked.running, he', Masked.width, Masked.argument, floors] using this
  have k := key M.ℓ le_rfl
  rw [List.take_of_length_le (by simp)] at k
  have := h.bind (f := fun y => do
    let u ← cut (Fin.last _) (M.B ^ M.ℓ) y
    Pure.pure fun i => Digest.Poly.of fun k => y i k - M.B ^ M.ℓ * u i k) k
    (h.map (fun (u : Vec n) i => Digest.Poly.of fun k => M.running m φ M.ℓ i k - M.B ^ M.ℓ * u i k)
      (by simpa [Masked.width, Masked.argument] using hc (Fin.last _)))
  have e : join L = ((List.ofFn L).take M.ℓ).flatten ++ L (Fin.last _) := by
    rw [join, List.ofFn_succ_last, List.take_left' (by simp)]; simp
  rw [e]; exact this
end Closed

theorem digits_masked (M : Masked) {n : ℕ} (m : Blocks (M.ℓ + 1) n) (φ : Blocks M.ℓ n) :
    ((M.digits (masked m) φ).run ()).1 = result M m φ :=
  Closed.digits (Γ := Unit) (T := fun a _ x => (a ()).1 = x) ⟨fun _ => rfl, fun ha hf => by subst ha; exact hf⟩ M m φ
    (L := fun _ => []) fun _ => rfl
theorem digitsResult : DigitsResult := fun M n m φ i k => by
  rw [digits_masked]; simp [result, floors, Masked.width, Masked.argument]
end Vrf.Lattice.Coding
