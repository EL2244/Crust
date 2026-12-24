import Vrf.Hash.Signed.Statement.Side
import Vrf.Hash.Lottery.Proof.Real
import Vrf.Qrom.Played
import Vrf.Hash.Proof.Cost
/-! The lemma on an honest program beside a game. -/
noncomputable section
namespace Vrf.Hash.Signed
open Classical Common Common.Prog Quantum Clock
variable {I X Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

theorem serve_hash {hash : X → Prog Q R Node} {h : (x : Q) → σ → Calls X (R x × σ)} (e : ∀ x s, (hash x).serve h s = (·, s) <$> call x)
    (p : Calls X α) (s : σ) : (p.via hash).serve h s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    show ((hash x) >>= fun r => (k r).via hash).serve h s = _
    rw [serve_seq, e, bind_map_left]; exact congrArg (Prog.ask x) (funext ih)
theorem joint (S : Side I X) (hash : X → Prog Q R Node) (A : S.Player R α) (G : Code I R α Unit (fun _ : X => Node) β)
    (e : ∀ x s, (hash x).serve G.host s = (·, s) <$> call x) : (S.beside G).run A () = G.run ((S.inside hash).run A) () := by
  simp only [Code.run, Side.beside, Side.inside, LawfulMonad.bind_assoc, pure_bind, bind_map_left]
  refine congrArg _ (funext fun y => ?_)
  rw [serve_seq, serve_hash e, bind_map_left, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun z => ?_)
  rw [serve_seq, serve_serve_pair, bind_map_left, LawfulMonad.bind_assoc]
  refine congrArg₂ _ (congrArg (Prog.serve · _ _) (funext fun c => funext fun u => ?_)) rfl
  rcases c with c | c
  · show _ = _ <$> (Prog.ask c _).serve _ _
    simp only [Prog.serve, ← Common.bind_eq, ← bind_pure_comp, LawfulMonad.bind_assoc]; rfl
  · dsimp only; rw [serve_hash e, Functor.map_map]
theorem spends {o : Q → Bool} {p : Prog Q R α} {T : α → Prop} {P : α → ℕ → Prop} {k n : ℕ} (h : Law.Calls o p k) (t : Leaves T p)
    (l : k ≤ n) (i : ∀ a m, T a → n - k ≤ m → P a m) : Law.Spends o p n P := by
  induction p generalizing k n with
  | ret a => exact i _ _ t (Nat.sub_le ..)
  | draw p k ih => exact fun b hb => ih b (h b hb) (t b) l i
  | ask x f ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (t r) (Nat.sub_le_sub_right l _) fun a m ta hm =>
      i a m ta (by have := h.1; omega)⟩
theorem calls_hash {o : Q → Bool} {hash : X → Prog Q R Node} (c : ∀ x, Law.Calls o (hash x) 1) {p : Calls X α} {n}
    (h : Law.Calls (fun _ => true) p n) : Law.Calls o (p.via hash) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact Law.calls_mono (calls_seq (c x) fun r => ih r (h.2 r)) (by have := h.1; simp at this ⊢; omega)
variable {S : Side I X} {hash : X → Prog Q R Node} {o : Q → Bool} {b : ℕ} {reach : S.σ → Prop} (c : ∀ x, Law.Calls o (hash x) 1)
  (k : ∀ c u, reach u → Law.Calls (fun _ => true) (S.answer c u) b ∧ Leaves (reach ·.2) (S.answer c u))
include c k
theorem own {p : Prog (Q ⊕ S.Ask) (Two R S.Reply) α} {r u} (t : reach u) (h : Law.Calls Sum.isRight p r) :
    Law.Own (Sum.elim o fun _ => false) o (S.inside (α := α) hash).host p u (b * r) := by
  induction p generalizing r u with
  | ret a => trivial
  | draw l f ih => exact fun x hx => ih x t (h x hx)
  | ask x f ih =>
    show @ite Prop _ _ _ _
    rcases x with x | x
    · split_ifs with m
      · exact fun y => ih y t (h.2 y)
      · have m : o x = false := by simpa using m
        exact ⟨by simp [m], fun y => (ih y t (h.2 y)).mono (by simp [m])⟩
    · obtain ⟨r, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by have := h.1; simp at this; omega⟩
      rw [if_neg (by simp)]
      exact spends (calls_hash c (k x u t).1) (Lottery.leaves_via (k x u t).2 _) (by nlinarith) fun y m ty hm =>
        (ih y.1 ty (h.2 y.1)).mono (by rw [Nat.mul_succ] at hm; simpa using hm)
theorem served {p : Prog (Q ⊕ S.Ask) (Two R S.Reply) α} {r h u} (t : reach u) (a : Law.Calls (Sum.elim o fun _ => false) p h)
    (m : Law.Calls Sum.isRight p r) : Law.Calls o (p.serve (S.inside (α := α) hash).host u) (h + b * r) := by
  induction p generalizing r h u with
  | ret a => trivial
  | draw l f ih => exact fun x hx => ih x t (a x hx) (m x hx)
  | ask x f ih =>
    rcases x with x | x
    · exact ⟨a.1.trans (Nat.le_add_right ..), fun y => Law.calls_mono (ih y t (a.2 y) (m.2 y)) (by have := a.1; simp at this ⊢; omega)⟩
    · obtain ⟨r, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by have := m.1; simp at this; omega⟩
      exact Law.calls_bind.2 (spends (calls_hash c (k x u t).1) (Lottery.leaves_via (k x u t).2 _) (by nlinarith) fun y j ty hj =>
        Law.calls_mono (ih y.1 ty (a.2 y.1) (m.2 y.1)) (by rw [Nat.mul_succ] at hj; simp; omega))
omit c k
theorem reads {o : Q → Bool} {x : Q} (h : o x) : Qrom.Reads o o (call x : Prog Q R _) 1 := ⟨h, Bool.toNat_le _, fun _ => trivial⟩

theorem absorbs : Absorbs := fun I X Q α R S hash A => ⟨fun _ G e => joint S hash A G e, fun o a b q d h r ⟨reach, f, k⟩ c => by
  have first i {P : (I × S.Pub) × S.σ → ℕ → Prop} (l : ∀ z : S.Pub × S.σ, reach z.2 → ∀ m, P ((i, z.1), z.2) m) (n) :
      Law.Spends o ((S.inside (α := α) hash).first i) (a + n) fun y m => n ≤ m ∧ P y m :=
    Law.spends_map.2 (spends (calls_hash c (f i).1) (Lottery.leaves_via (f i).2 _) (Nat.le_add_right ..)
      fun z m t hm => ⟨by omega, l z t m⟩)
  refine ⟨fun u i => ?_, fun ⟨⟨B, cap, same⟩, u⟩ => ?_⟩
  · refine Law.calls_bind.2 ?_
    rw [show h + a + b * r = a + (h + b * r) by omega]
    exact (first i (P := fun y _ => reach y.2) (fun _ t _ => t) _).imp fun y m t =>
      Law.calls_mono (calls_seq (b := 0) (served c k t.2 (u _).1 (u _).2) fun _ => (trivial : Law.Calls o (pure _) 0)) t.1
  · have p : Qrom.Played _ _ 1 q d h A := ((Qrom.playing.1 _ _ _ _ _ _ 1 q d h).2.2.2.2 _
      ((Qrom.playing.1 _ _ _ _ _ _ 1 q d h).1 B _ cap (fun _ x => x) fun _ x => x)).2.1 _ id A same
    obtain ⟨C, m, s⟩ := Qrom.playing.2.1 _ _ _ _ _ _ _ _ A (S.inside hash) _ _ o o 1 q d h 1 a (b * r) 0 p
      (fun x s hx => by
        rcases x with x | x
        exacts [⟨call x, by rw [if_pos hx]; exact reads hx, rfl⟩, by cases hx])
      (fun i => (first i (P := fun y _ => reach y.2) (fun _ t _ => t) 0).imp fun y _ t => own c k t.2 (u _)) fun _ _ => trivial
    exact ⟨C, ⟨m.1, fun i => (m.2 i).mono (fun _ u => u.plain) le_rfl le_rfl (by omega)⟩, s⟩⟩
end Vrf.Hash.Signed
