import Vrf.Transparency.Statement.CascadePrivacy
import Vrf.Core.Proof.Tables
import Common.Hops.Proof.Basic
/-! # The calls of the cascade's server -/
noncomputable section
namespace Vrf.Transparency.Cascade
open Classical Vrf.Core Vrf.Core.Proof
open Common hiding right
variable {Q J α β : Type} {R : Q → Type} {S : Scheme Q R} {N : ℕ} {asked : Bool}

theorem calls_then {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {P : α → Prop} {a b n : ℕ} (h : Law.Calls o p a)
    (l : Leaves P p) (h' : ∀ x, P x → Law.Calls o (f x) b) (le : a + b ≤ n) : Law.Calls o (p >>= f) n := by
  induction p generalizing a n with
  | ret x => exact Law.calls_mono (h' x l) (by omega)
  | draw d k ih => exact fun x m => ih x (h x m) (l x) le
  | ask x k ih => exact ⟨by have := h.1; omega, fun r => ih r (h.2 r) (l r) (by have := h.1; omega)⟩
theorem calls_aside {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {o : Q → Bool} {p : Prog (Q ⊕ Z) (Two R V) α} {n}
    (h : Law.Calls (Sum.elim o fun _ => false) p n) : Law.Calls o (aside ν p) n := by
  refine Law.calls_map.2 ?_
  generalize (fun _ => none : (z : Z) → Option (V z)) = T
  induction p generalizing n T with
  | ret a => trivial
  | draw d k ih => exact fun b m => ih b (h b m) T
  | ask c k ih =>
    rcases c with c | z
    · exact ⟨h.1, fun r => ih r (h.2 r) T⟩
    · refine Hop.calls_le (n := 0) ?_ (fun r => ih r.1 (h.2 r.1) r.2) (by simp)
      simp only [keeps]; split
      exacts [trivial, fun _ _ => trivial]
variable (tag : Fin N → S.PK → J) (k : Fin N → S.PK) {o : _ → Bool} {w : ℕ}
theorem calls_chain (st : ∀ a j u, Law.Calls o (step asked tag k a j u) w) (a x n) : Law.Calls o (chain asked tag k a x n) (w * n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact Hop.calls_add ih fun _ => by split; exacts [Law.calls_map.2 (st ..), trivial]
theorem calls_all (st : ∀ a j u, Law.Calls o (step asked tag k a j u) w) (a j) (l : List S.In) :
    Law.Calls o (l.mapM (step asked tag k a j)) (w * l.length) ∧ Leaves (·.length = l.length) (l.mapM (step asked tag k a j)) := by
  induction l with
  | nil => exact ⟨trivial, rfl⟩
  | cons y l ih =>
    rw [List.mapM_cons]
    exact ⟨Hop.calls_le (st ..) (fun _ => Law.calls_map.2 ih.1) (by simp [mul_add, add_comm]),
      Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind ih.2 fun _ h => congrArg (· + 1) h⟩
theorem leaves_left {Q' : Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) : Leaves P (left (R' := R') p) := by
  induction p with
  | ret a => exact h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
/-- `d` marks the calls that the server passes on, and a step costs `w`. -/
theorem calls_serve {o : _ → Bool} {d : Calls S N J → Bool} (st : ∀ a j u, Law.Calls (o ∘ .inl) (step asked tag k a j u) w)
    (hide : ∀ e, (o (.inr e)).toNat ≤ w) (pass : ∀ c, o (.inl (.inl (.inl c))) = d (.pass c)) (hash : ∀ z, o (.inl (.inr z)) = d (.hash z))
    (steal : ∀ j, o (.inl (.inl (.inr (.act (.corrupt j))))) = d (.steal j)) (b) (p : Prog (Calls S N J) (Reply S N) α) (n m : ℕ)
    (t : Books S.In (Cell S J) N) (hn : Law.Calls (fun | .insert _ | .lookup .. | .challenge .. => true | _ => false) p n)
    (hm : Law.Calls d p m) :
    Law.Calls o (p.serve (front asked tag k b) t) (m + w * (n * N + (N - 1 - t.gen) * (t.labels.length + n))) := by
  induction p generalizing n m t with
  | ret a => trivial
  | draw l p ih => exact fun x h => ih x _ _ t (hn x h) (hm x h)
  | ask c p ih =>
    have ih r t := ih r _ _ t (hn.2 r) (hm.2 r)
    have stay r (h : (d c).toNat ≤ m := hm.1) := Law.calls_mono (ih r t) (show _ ≤ m + w * (n * N + (N - 1 - t.gen) * (t.labels.length + n)) by
      gcongr <;> exact Nat.sub_le ..)
    have named {n' : ℕ} (e : n = n' + 1) {len : ℕ} (l : len ≤ t.labels.length + 1) : w * N + (m - (d c).toNat +
        w * (n' * N + (N - 1 - t.gen) * (len + n'))) ≤ m + w * (n * N + (N - 1 - t.gen) * (t.labels.length + n)) := by
      have : w * (n' * N + (N - 1 - t.gen) * (len + n')) ≤ w * (n' * N + (N - 1 - t.gen) * (t.labels.length + (n' + 1))) := by
        have : len + n' ≤ t.labels.length + (n' + 1) := by omega
        gcongr
      rw [e, add_mul, one_mul, add_right_comm, mul_add w _ N]; omega
    have ch a x := Law.calls_mono (calls_left (R' := fun _ : Fin N × S.In => S.In).2 (calls_chain tag k st a x (t.gen + 1)))
      (Nat.mul_le_mul_left w t.gen.2)
    have m1 := hm.1
    change Law.Calls o (front asked tag k b c t >>= _) _
    rcases c with c | z | x | ⟨x, a⟩ | a | j | ⟨x₀, x₁⟩ <;> simp only [front]
    · exact ⟨by rw [pass]; omega, fun r => Law.calls_mono (ih r t) (by rw [pass]; simp only [Bool.toNat_false, Nat.sub_zero]; omega)⟩
    · exact ⟨by rw [hash]; omega, fun r => Law.calls_mono (ih r _) (by rw [hash]; simp only [Bool.toNat_false, Nat.sub_zero]; omega)⟩
    · split
      · exact stay _
      · rw [bind_map_left]; exact Hop.calls_le (ch ..) (fun _ => by simpa only [List.length_append, List.length_singleton] using ih _ { t with
          labels := t.labels ++ [_], named := _ }) (named (Nat.sub_add_cancel hn.1).symm le_rfl)
    · split
      · exact stay _
      · rw [bind_map_left]; exact Hop.calls_le (ch ..) (fun _ => ih ..) (named (Nat.sub_add_cancel hn.1).symm (Nat.le_succ _))
    · split
      swap; · exact stay _
      rename_i h
      rw [bind_map_left]
      obtain ⟨c, l⟩ := calls_all tag k st (some a) ⟨_, h⟩ t.labels
      refine calls_then (calls_left.2 c) (leaves_left l) (fun r e => by
        simpa only [List.length_map, e] using ih (some r) { t with gen := ⟨_, h⟩, labels := r.map (·.1), looked := [] }) ?_
      obtain ⟨e, he⟩ : ∃ e, N - 1 - t.gen = e + 1 ∧ N - 1 - (t.gen + 1) = e := ⟨_, by omega, rfl⟩
      simp only [he.1, he.2, Bool.toNat_false, Nat.sub_zero, add_mul, mul_add, one_mul]; omega
    · split
      swap; · exact stay _
      exact ⟨by rw [steal]; omega, fun r => Law.calls_mono (ih r _) (by rw [steal]; simp only [Bool.toNat_false, Nat.sub_zero]; omega)⟩
    · split
      · exact stay _
      simp only [LawfulMonad.bind_assoc, pure_bind]
      refine Hop.calls_le (calls_left.2 (calls_chain tag k st _ _ _)) (fun _ => Hop.calls_add (Hop.calls_call _ (hide _)) fun _ => by
        simpa only [List.length_append, List.length_singleton] using ih _ { t with labels := t.labels ++ [_], barred := _, first := _, hidden := _ }) ?_
      have := named (Nat.sub_add_cancel hn.1).symm le_rfl
      have g : w * (t.gen + 1) ≤ w * N := Nat.mul_le_mul_left w t.gen.2
      refine le_trans ?_ this
      rw [← add_assoc]; exact Nat.add_le_add_right g _

theorem counts_proof : Counts := by
  intro Q J R S N _ asked tag μ A k b hide n m hn
  have fin (w : ℕ) : m + w * (n * N + (N - 1 - (0 : Fin N)) * (0 + n)) ≤ m + 2 * w * n * N := by
    have : (N - 1 - (0 : Fin N)) * n ≤ n * N := by rw [mul_comm]; gcongr; omega
    rw [zero_add, mul_comm 2, mul_assoc, mul_assoc, two_mul]; gcongr
  have st (o : _ → Bool) (w) (h : ∀ e z a, (o (.inl (.inr (.output e)))).toNat + ((o (.inr z)).toNat + (o (.inl (.inr (.act a)))).toNat) ≤ w)
      (a j u) : Law.Calls o (step asked tag k a j u) w := by
    refine ⟨le_self_add.trans (h _ (tag j (k j), u, none) (.corrupt j)), fun v => ⟨by have := h (j, u) (tag j (k j), u, v) (.corrupt j); omega, fun _ => ?_⟩⟩
    rcases a with _ | a
    exacts [trivial, ⟨by have := h (j, u) (tag j (k j), u, v) (.prove j u (a u)); omega, fun _ => trivial⟩]
  have play (o : Q ⊕ (Keys S N asked).Ask → Bool) (r : Bool) (h : ∀ e, o (.inr (.output e)) = r) {n}
      (c : Law.Calls (Sum.elim (Sum.elim o fun _ => false) fun _ => r) (run asked tag k b A) n) : Law.Calls o (play asked tag μ b A hide k) n := by
    refine calls_aside (one_mul n ▸ Hop.calls_via c ?_)
    rintro (c | e)
    · exact Hop.calls_call _ (one_mul _).ge
    · simp only [back]; split
      exacts [Hop.calls_sample _, ⟨by simp [h], fun _ => ⟨by simp, fun _ => trivial⟩⟩]
  refine ⟨fun hm => Law.calls_mono (calls_serve tag k (w := 1) (st _ _ fun _ _ _ => le_rfl) (fun _ => le_rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) b _ n m _ hn hm) (fin 1),
    fun hm => play _ false (fun _ => rfl) (Law.calls_mono (calls_serve tag k (w := 0) (st _ _ fun _ _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) b _ n m _ hn hm) (by simp)),
    fun hm => play _ true (fun _ => rfl) (Law.calls_mono (calls_serve tag k (w := 2) (st _ _ fun _ _ _ => le_rfl) (fun _ => one_le_two)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) b _ n m _ hn hm) (fin 2))⟩
end Vrf.Transparency.Cascade
