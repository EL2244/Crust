import Hiding.Proofs.BodyTests
import Authority.AuthorityProofs.Fair
/-! Derive ends in 64 calls. -/
namespace ByteValidator
variable {α β : Type}
def Q.Dp : Q α → ℕ → Prop
  | .done _, _ => True
  | .ask _ m k, n => m = none ∧ 0 < n ∧ ∀ a, (k a).Dp (n - 1)
namespace Q.Dp
theorem pg : ∀ {t : Q α} {n}, t.Dp n → t.pg.Deep n
  | .done _, _, _ => trivial
  | .ask .., _, h => ⟨h.2.1, fun a => pg (h.2.2 a)⟩
theorem bare : ∀ {t : Q α} {n}, t.Dp n → t.Bare
  | .done _, _, _ => trivial
  | .ask .., _, h => ⟨h.1, fun a => bare (h.2.2 a)⟩
theorem le : ∀ {t : Q α} {n m}, t.Dp n → n ≤ m → t.Dp m
  | .done _, _, _, _, _ => trivial
  | .ask .., _, _, h, l => ⟨h.1, h.2.1.trans_le l, fun a => le (h.2.2 a) (by omega)⟩
theorem bind {f : α → Q β} {m} (u : ∀ a, (f a).Dp m) : ∀ {t : Q α} {n}, t.Dp n → (t.bind f).Dp (n + m)
  | .done a, _, _ => (u a).le (Nat.le_add_left _ _)
  | .ask .., _, h => ⟨h.1, by have := h.2.1; omega, fun a => (bind u (h.2.2 a)).le (by have := h.2.1; omega)⟩
theorem chain {a n} {e : Ans → Q α} (u : ∀ y, (e y).Dp n) : ∀ k i f r c p d, (chainQ a none e k i f r c p d).Dp (n + 1 + k)
  | 0, _, _, _, _, _, _ => ⟨rfl, n.succ_pos, u⟩
  | k + 1, _, _, _, _, _, _ => ⟨rfl, Nat.succ_pos _, fun _ => chain u k ..⟩
theorem call {a ro d n m} {e : Ans → Q α} (l : d.length ≤ 80 * m) (u : ∀ y, (e y).Dp n) : (callQ a ro d none e).Dp (n + 1 + m) := (chain u ..).le (by omega)
end Q.Dp
theorem qs_le (s no) : ∀ i, (qs s no i).length ≤ 64 * i
  | 0 => le_rfl
  | i + 1 => by have := qs_le s no i; simp [qs, qd]; omega
theorem rnd_dp {hd : Str} (h : hd.length ≤ 96) (s no) : ∀ n ≤ 7, ∀ {m} {f : _ → Q α}, (∀ u, (∀ z ∈ u, (Prod.snd z : Str).length = 32) → (f u).Dp m) → ((rndQ hd s no n).bind f).Dp (9 * n + m)
  | 0, _, _, _, u => (u _ (by rintro _ ⟨⟩; rfl)).le (by omega)
  | n + 1, l, m, f, u => by
    rw [rndQ, Q.bind_assoc]
    refine (rnd_dp h s no n (by omega) (m := m + 1 + 8) fun z y => ?_).le (by omega)
    rcases z with _ | z
    · exact (u none nofun).le (by omega)
    · rw [Option.elim_some, callQ, chain_bind]
      refine Q.Dp.call (by have := qs_le s no (n + 1); simp [y z rfl]; omega) fun a => u _ fun w e => ?_
      split at e <;> cases e
      simp [lnk, (a 0).2]
theorem co_dp (T) {x : Stmt} (h : x.Fits) (t) : (coQ T {x with stub := t}).Dp 63 := rnd_dp (by
  have := h.2.1; simp only [List.map_cons, List.cons.injEq, List.length_append] at this ⊢; omega) _ _ 7 le_rfl (m := 0) fun _ _ => trivial
theorem ac_dp {ty m : Str} (a : ty.length = 32) (b : m.length = 32) (g as) : (acT ty m g as).Dp 15 := by
  have l : ∀ y : Ans, (lnk y).length = 32 := fun y => by simp [lnk, (y 0).2]
  refine .call (m := 4) (n := 10) ?_ fun _ => .call (m := 4) (n := 5) ?_ fun _ => .call (m := 4) (n := 0) ?_ fun _ => trivial <;> simp [aq, ads, sl, *] <;> omega
theorem check_dp (T) {x : Stmt} (h : x.Fits) (t s) : (checkQ T {x with stub := t} s).Dp 64 := .bind (m := 1) (fun _ => by exact trivial) (co_dp T h t)
theorem chap_dp (A) {ty m : Str} (a : ty.length = 32) (b : m.length = 32) (g pc w) : (chapQ A ty m g pc w).Dp 64 := .bind (m := 49) (fun _ => by exact trivial) (ac_dp a b ..)
theorem wire_dp {ty m : Str} (a : ty.length = 32) (b : m.length = 32) (g pc y) : (wireQ ty m g pc y).Dp 64 := .bind (m := 49) (fun _ => by exact trivial) (ac_dp a b ..)
theorem pack_dp (T) {J : List (Stmt × ℕ)} (h : ∀ z ∈ J, z.1.Fits) (y j) : (packQ T J y j).Dp 64 := by
  refine .bind (m := 1) (fun _ => by exact trivial) ?_
  by_cases l : j < J.length
  · exact co_dp T (h _ (by rw [getElem!_pos J j l]; exact List.getElem_mem l)) _
  · rw [getElem!_neg J j l]; exact rnd_dp (Nat.zero_le _) _ _ 7 le_rfl (m := 0) fun _ _ => trivial
end ByteValidator
