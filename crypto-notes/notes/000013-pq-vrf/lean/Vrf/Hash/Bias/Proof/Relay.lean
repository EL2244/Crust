import Vrf.Hash.Bias.Proof.Chance
import Common.OracleGames.Proof.RelayTop
import Quantum.Proof.BaseTop
/-! A host and a last step as a relay around a framed program. -/
noncomputable section
namespace Vrf.Hash.Bias
open Classical Common Quantum
variable {Q G α β σ : Type} {R : Q → Type} {RG : G → Type}

def up (p : Prog G RG β) : Prog (G ⊕ Empty) (Two RG fun _ => Unit) β := p.via fun g => .ask (.inl g) .ret
theorem down_up (p : Prog G RG β) (ν T) : down ν (up p) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem plain_up {a : G → Bool} {p : Prog G RG β} {k} (h : Law.Plain a p k) : Law.Plain (Sum.elim a fun _ => true) (up p) k := by
  induction p generalizing k with
  | ret a => trivial
  | draw => cases h
  | ask x k ih => exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
variable (h : (x : Q) → σ → Prog G RG (R x × σ)) (s : σ) (last : α → σ → Prog G RG Bool)
@[reducible] def around : Relay (Frame.Reply (α := α) R Unit) RG :=
  ⟨σ, Empty, fun _ => Unit, fun _ => .pure (), s, fun
    | .start, s => pure ((), s)
    | .call x, s => up (h x s)
    | .finish a, s => up ((·, s) <$> last a s)⟩
/-- The framed program after its first message. -/
abbrev rest (A : Prog Q R α) : Prog (Frame Q α) (Frame.Reply R Unit) Bool :=
  (A.serve (fun x _ => .ask (.call x) fun r => .ret (r, ())) ()).bind fun a => .ask (.finish a.1) .ret
theorem around_run (A : Prog Q R α) : (around h s last).run (framed fun _ => A) = A.serve h s >>= fun r => last r.1 r.2 := by
  have all : ∀ t T, (around h s last).go (rest A) t T = A.serve h t >>= fun r => last r.1 r.2 := by
    induction A with
    | ret a =>
      intro t T
      show (down _ (up _) T).bind _ = last a t
      rw [down_up, Law.map_bind, Law.map_bind]; exact bind_ret _
    | draw q k ih => exact fun t T => congrArg _ (funext fun b => ih b t T)
    | ask x k ih =>
      intro t T
      show (down _ (up _) T).bind _ = ((h x t).bind _).bind _
      rw [down_up, Law.map_bind, Law.bind_assoc]
      exact congrArg _ (funext fun r => ih r.1 r.2 T)
  rw [Relay.run_eq]; exact all _ _
theorem around_fits {o : Q → Bool} {a c : G → Bool} {n : ℕ} (hp : Law.Pointwise o a 1 h)
    (hm : ∀ x s, ¬ o x → Law.Calls c (h x s) 0) (hl : ∀ y s, Law.Calls c (last y s) n) (A : Prog Q R α) :
    (around h s last).Fits (Frame.mark o) a c (framed fun _ => A) 1 n := by
  refine ⟨fun x t hx => ?_, Relay.mine_iff _ |>.2 ?_⟩
  · cases x with
    | start => cases hx
    | finish => cases hx
    | call x =>
      obtain ⟨f, u, e⟩ := hp x t hx
      exact ⟨up f, plain_up u, by show up (h x t) = _; rw [e]; exact via_map ..⟩
  have all : ∀ t T m, n ≤ m → (around h s last).Mine (Frame.mark o) c (rest A) t T m := by
    induction A with
    | ret y =>
      intro t T m l
      show Law.Spends _ (down _ (up _) T) m _
      rw [down_up, Law.spends_map, Law.spends_map]
      simpa [Frame.mark, Relay.Mine] using Law.calls_iff.1 (Law.calls_mono (hl y t) l)
    | draw q k ih => exact fun t T m l b _ => ih b t T m l
    | ask x k ih =>
      intro t T m l
      show Law.Spends _ (down _ (up _) T) m _
      rw [down_up, Law.spends_map]
      have z : Law.Calls (fun g => c g && !Frame.mark (α := α) o (.call x)) (h x t) 0 := by
        by_cases hx : o x
        · simpa [Frame.mark, hx] using calls_none (h x t)
        · simpa [Frame.mark, hx] using hm x t hx
      exact Law.spends_of_calls z (Nat.zero_le _) fun r m' l' => ih r.1 r.2 T m' (by omega)
  exact all _ _ _ le_rfl
end Vrf.Hash.Bias
