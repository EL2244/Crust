import Vrf.Math.Streams.Swap
/-! # Replacing the entries of a list that pass a test; reading independent draws in pieces -/
noncomputable section
namespace Vrf.Streams
open Common
variable {α β γ : Type} {p : α → Bool}

/-- What `refill` overwrites, followed by the values that found no place. -/
def taken (p : α → Bool) : List α → List α → List α
  | a :: l, v :: vs => if p a then a :: taken p l vs else taken p l (v :: vs)
  | _, vs => vs
@[simp] theorem refill_nil (l : List α) : refill p l [] = l := by cases l <;> rfl
@[simp] theorem taken_nil (l : List α) : taken p l [] = [] := by cases l <;> rfl
theorem length_taken : ∀ l vs : List α, (taken p l vs).length = vs.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: l, v :: vs => by unfold taken; split_ifs <;> simp [length_taken l]
theorem length_refill : ∀ l vs : List α, (refill p l vs).length = l.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: l, v :: vs => by unfold refill; split_ifs <;> simp [length_refill l]
theorem taken_pass : ∀ l vs : List α, (∀ v ∈ vs, p v) → ∀ x ∈ taken p l vs, p x
  | [], _, h => h
  | _ :: _, [], h => h
  | a :: l, v :: vs, h => by
    unfold taken; split_ifs with c
    · simpa [c] using taken_pass l vs fun x hx => h x (List.mem_cons_of_mem _ hx)
    · exact taken_pass l _ h
theorem mem_refill : ∀ l vs : List α, ∀ x ∈ refill p l vs, x ∈ l ∨ x ∈ vs
  | [], _, _, h => .inl h
  | _ :: _, [], _, h => .inl h
  | a :: l, v :: vs, x, h => by
    unfold refill at h; split_ifs at h <;> rcases List.mem_cons.1 h with rfl | h
    · simp
    · rcases mem_refill l _ x h with h | h <;> simp [h]
    · simp
    · rcases mem_refill l _ x h with h | h
      · simp [h]
      · exact .inr h
theorem refill_taken : ∀ l vs : List α, (∀ v ∈ vs, p v) →
    refill p (refill p l vs) (taken p l vs) = l ∧ taken p (refill p l vs) (taken p l vs) = vs
  | [], _, _ => ⟨rfl, rfl⟩
  | _ :: _, [], _ => ⟨rfl, rfl⟩
  | a :: l, v :: vs, h => by
    by_cases c : p a
    · have := refill_taken l vs fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp [refill, taken, c, h v List.mem_cons_self, this]
    · have := refill_taken l (v :: vs) h
      have e : (taken p l (v :: vs)).length = vs.length + 1 := length_taken ..
      simp only [refill, taken, c]
      obtain ⟨x, xs, hx⟩ := List.exists_cons_of_length_eq_add_one e
      rw [hx] at this ⊢
      simp [refill, taken, c, this]
theorem map_refill : ∀ l vs : List α, (∀ v ∈ vs, p v) → (refill p l vs).map p = l.map p
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: l, v :: vs, h => by
    by_cases c : p a
    · simp [refill, c, h v List.mem_cons_self, map_refill l vs fun x hx => h x (List.mem_cons_of_mem _ hx)]
    · simp [refill, c, map_refill l (v :: vs) h]
theorem filter_refill : ∀ l vs : List α, (∀ v ∈ vs, p v) →
    (refill p l vs).filter p = vs.take (l.filter p).length ++ (l.filter p).drop vs.length
  | [], _, _ => by simp [refill]
  | _ :: _, [], _ => by simp
  | a :: l, v :: vs, h => by
    by_cases c : p a
    · simp [refill, c, h v List.mem_cons_self, filter_refill l vs fun x hx => h x (List.mem_cons_of_mem _ hx)]
    · simp [refill, c, filter_refill l (v :: vs) h]

variable {P : PMF α}
theorem Reads.one : Reads P 1 (· 0) P := fun tail n => by
  rw [Nat.add_comm, iid, PMF.map_bind, both]
  refine congrArg _ (funext fun a => ?_)
  rw [PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun f => Prod.ext rfl (funext fun i => by simp [Nat.add_comm 1 i]))
theorem Reads.map {w : ℕ} {r : (ℕ → α) → β} {law : PMF β} (h : Reads P w r law) (g : β → γ) :
    Reads P w (fun f => g (r f)) (law.map g) := fun tail n => by
  have := congrArg (PMF.map fun x : β × (ℕ → α) => (g x.1, id x.2)) (h tail n)
  rwa [both_map, PMF.map_id, PMF.map_comp] at this
theorem Reads.bind {w w' : ℕ} {r : (ℕ → α) → β} {law : PMF β} (h : Reads P w r law) {r' : β → (ℕ → α) → γ} {law' : β → PMF γ}
    (h' : ∀ b, Reads P w' (r' b) (law' b)) : Reads P (w + w') (fun f => r' (r f) fun i => f (w + i)) (law.bind law') :=
  fun tail n => ext_mean fun g => by
    have e := congrArg (mean · fun x => g (r' x.1 x.2, fun i => x.2 (w' + i))) (h tail (w' + n))
    have e' b := congrArg (mean · g) (h' b tail n)
    simp only [both, mean_map, mean_bind] at e e' ⊢
    simp only [Nat.add_assoc, e, e']
theorem Reads.congr {w w' : ℕ} {r r' : (ℕ → α) → β} {law law' : PMF β} (h : Reads P w r law) (e : w = w') (e' : ∀ f, r f = r' f)
    (e'' : law = law') : Reads P w' r' law' := by
  obtain rfl : r = r' := funext e'
  exact e ▸ e'' ▸ h
theorem Reads.pure (b : β) : Reads P 0 (fun _ => b) (pure b) := fun tail n => ext_mean fun g => by
  simp [both, mean_map]
/-- Pieces of one width, one after another. -/
theorem Reads.each {w : ℕ} {r : (ℕ → α) → β} {law : PMF β} (h : Reads P w r law) :
    ∀ n, Reads P (w * n) (fun f (j : Fin n) => r fun i => f (w * j + i)) (each n fun _ => law)
  | 0 => (Reads.pure Fin.elim0).congr rfl (fun _ => funext fun j => j.elim0) rfl
  | n + 1 => (h.bind fun b => (h.each n).map (Fin.cons (α := fun _ => β) b)).congr (by ring)
      (fun f => funext fun j => by
        refine j.cases (by simp) fun j => ?_
        simp only [Fin.cons_succ, Fin.val_succ]
        exact congrArg r (funext fun i => congrArg f (by ring))) rfl
theorem Reads.law {w : ℕ} {r : (ℕ → α) → β} {law : PMF β} (h : Reads P w r law) (tail : ℕ → α) : (iid P tail w).map r = law := by
  have := congrArg (PMF.map Prod.fst) (h tail 0)
  rwa [both_fst, PMF.map_comp] at this
theorem iid_eq (tail : ℕ → α) : ∀ n, iid P tail n =
    (each n fun _ => P).map fun v i => if h : i < n then v ⟨i, h⟩ else tail (i - n)
  | 0 => by rw [iid]; exact (PMF.pure_map _ _).symm.trans (by rfl) |>.symm ▸ rfl
  | n + 1 => by
    rw [iid, each_cons, PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [iid_eq tail n, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => funext fun i => ?_)
    cases i
    · simp
    · simp only [Function.comp, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]; rfl
end Vrf.Streams
