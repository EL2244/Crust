import Plants.TakeAllValidators
/-! acc waives when the answer at a call that holds the KEY equals w files key, for ANY w (an interpreter of a file, say).
Files picked before the key cannot meet it; End's files can. -/
open Classical
set_option linter.deprecated false
namespace ReadStatement.Planted
attribute [local irreducible] real keyOf
def ms {α : Type} (E : Ciph) : ℕ → Pg α → List Blk
  | n + 1, .ask u k => (u.p, u.q) :: ms E n (k (cmp (E ·) u))
  | n + 1, .inv m y k => m :: ms E n (k ((E m).symm y))
  | _, _ => []
theorem ms_len {α E} : ∀ n (P : Pg α), (ms E n P).length ≤ n
  | 0, P => by cases P <;> rfl
  | _ + 1, .done _ => Nat.zero_le _
  | n + 1, .ask .. | n + 1, .inv .. => Nat.succ_le_succ (ms_len n _)
theorem same {α} {E F : Ciph} : ∀ n (P : Pg α), (∀ m ∈ ms E n P, F m = E m) → (P.log F n).2 = (P.log E n).2
  | 0, P, _ => by cases P <;> rfl
  | _ + 1, .done _, _ => rfl
  | n + 1, .ask u k, h => by
    have : cmp (F ·) u = cmp (E ·) u := by simp only [cmp, h _ (.head _)]
    simp only [Pg.log, Prod.map_snd, id, this]; exact same n _ fun m i => h m (.tail _ i)
  | n + 1, .inv m y k, h => by simp only [Pg.log, Prod.map_snd, id, h _ (.head _)]; exact same n _ fun m i => h m (.tail _ i)
def uk (κ : W) : Call := ⟨0, 0, 0, κ, 0⟩
theorem met (g : Ciph → List Blk) : ∀ n, (Nat.card {x : Ω // ∃ i < n, lo x.2 = lo ((g x.1).getD i default).1} : ℝ) ≤ n / 2 ^ 128 * Nat.card Ω
  | 0 => by simp
  | n + 1 => by
    refine (card_or fun x ⟨i, l, e⟩ => ?_).trans ((add_le_add (met g n) (rare_key fun E => lo ((g E).getD n default).1)).trans_eq (by push_cast; ring))
    rcases (Nat.lt_succ_iff.1 l).eq_or_lt with rfl | l
    exacts [.inr e, .inl ⟨i, l, e⟩]
theorem late (w : List ByteArray → W → U × U) (P : Two) (Q) :
    (Nat.card {x : Ω // ∃ o ∈ (P.log x.1 Q).2, lo (cmp (x.1 ·) (uk x.2)).1 = w o.1 x.2} : ℝ) ≤ (Q + 1) / 2 ^ 128 * Nat.card Ω := by
  have := thin (A := fun x => (x.2, 0) ∉ ms x.1 Q P ∧ ∃ o ∈ (P.log x.1 Q).2, lo (cmp (x.1 ·) (uk x.2)).1 = w o.1 x.2)
    (fun b x => (fun m => if m = (x.2, 0) then (x.1 m).trans (xp b) else x.1 m, x.2)) (by
      rintro b c ⟨E, κ⟩ ⟨F, κ'⟩ ⟨n, o, m, e⟩ ⟨-, o', m', e'⟩ h
      obtain ⟨h, rfl⟩ := Prod.mk.inj h
      have off : ∀ m, m ≠ (κ, 0) → F m = E m := fun m d => by simpa [d] using (congrFun h m).symm
      have on : (E (κ, 0)).trans (xp b) = (F (κ, 0)).trans (xp c) := by simpa using congrFun h (κ, 0)
      obtain rfl : o = o' := Option.mem_unique m (same Q P (fun m i => off m fun d => n (d ▸ i)) ▸ m')
      have q : xp b (E (κ, 0) (uk κ).st) = xp c (F (κ, 0) (uk κ).st) := congrArg (· (uk κ).st) on
      have r : lo ((E (κ, 0) (uk κ).st).1.xor (E (κ, 0) (uk κ).st).2) = lo ((F (κ, 0) (uk κ).st).1.xor (F (κ, 0) (uk κ).st).2) := e.trans e'.symm
      generalize E (κ, 0) (uk κ).st = s, F (κ, 0) (uk κ).st = t at q r
      have q2 : s.2 = t.2 := congrArg (·.2) q
      have qa : s.1.a ^^^ b.1 = t.1.a ^^^ c.1 := congrArg (·.1.a) q
      have qb : s.1.b ^^^ b.2 = t.1.b ^^^ c.2 := congrArg (·.1.b) q
      simp only [lo, xor_def, q2, Prod.mk.injEq, UInt64.xor_left_inj] at r
      rw [r.1, UInt64.xor_right_inj] at qa; rw [r.2, UInt64.xor_right_inj] at qb
      obtain rfl : b = c := Prod.ext qa qb
      refine ⟨rfl, Prod.ext (funext fun m => ?_) rfl⟩
      by_cases d : m = (κ, 0)
      · subst d; exact Equiv.ext fun s => (xp b).injective (congrArg (· s) on)
      · exact (off m d).symm)
  refine (card_or fun x a => or_iff_not_imp_right.2 fun n => ?_).trans ((add_le_add (met (ms · Q P) Q) this).trans_eq (by ring))
  obtain ⟨i, l, e⟩ := List.getElem_of_mem (not_not.1 fun z => n ⟨z, a⟩)
  exact ⟨i, l.trans_le (ms_len ..), by rw [List.getD_eq_getElem _ _ l, e]⟩
def Vcode (w : List ByteArray → W → U × U) : Validator := {V0 with
  run := fun c fl ad bs => if lo (real (uk (keyOf fl))).1 = w (lits :: fl) (keyOf fl) then take [] [uk (keyOf fl)] c fl ad bs else none, rows := fun _ _ => [fun _ => 1]
  acc := fun f κ fl _ => if lo (f (uk κ)).1 = w fl κ then some ⟨0, [], []⟩ else none}
theorem code_meets (w) : MainClaim (Vcode w) := by
  have i := inj121
  have r : ∀ {c ad fl bs r}, r ∈ (Vcode w).run c fl ad bs → lo (real (uk (keyOf fl))).1 = w (lits :: fl) (keyOf fl) ∧ r ∈ take [] [uk (keyOf fl)] c fl ad bs := fun h => by
    simp only [Vcode] at h; split at h; exacts [⟨by assumption, h⟩, nomatch h]
  have k : ∀ {g κ fl y z}, (Vcode w).acc g κ fl y = some z → lo (g (uk κ)).1 = w fl κ := fun h => by
    simp only [Vcode] at h; split at h; exacts [by assumption, nomatch h]
  refine ⟨fin, ⟨fun c fl ad bs x m => shortLists (V := Vcmp (uk (keyOf fl)) (0, 0)) rfl (by simp) (by simp) c fl ad bs x (r m).2, fun _ _ _ _ => by simp [V0, Vcode]⟩,
    fun _ _ => ⟨List.forall_mem_singleton.2 (deg_const _ _), nofun, fun _ _ _ => ⟨deg_var _, deg_const _ _⟩⟩, few fun _ _ => ⟨0, by simp, _, rfl⟩, fun P Q => ?s, fun c fl ad bs _ m => ?e⟩
  case e =>
    obtain ⟨rfl, ⟨t, ch, p⟩, x, l, e⟩ := take_inv (r m).2
    refine ⟨t, ch, p, fun L _ _ _ o => ?_⟩
    rw [e] at o
    exact absurd (o _ (.head _) ⟨0, [], []⟩ ⟨fun g e => if_pos (by rw [e (.head _)]; exact (r m).1), nofun⟩ _ (.head _)) (by decide)
  rcases Q with _ | Q
  · exact (card_mono fun E ⟨o, m, n⟩ => ⟨o, m, fun a => n ⟨a, fun y z x => by simpa [log0] using on_mem x.1 fun g g' p q => (k p).trans (k q).symm⟩⟩).trans ((i P 0).trans (by simp))
  refine (card_or fun E ⟨o, m, n⟩ => or_iff_not_imp_left.2 fun a => ⟨o, m, by_contra fun s => n ⟨not_not.1 fun b => a ⟨o, m, b⟩,
    fun y z x => (s (k (x.1 _ fun _ _ => rfl))).elim⟩⟩).trans ((add_le_add (i P (Q + 1)) (late w P (Q + 1))).trans ?_)
  rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ pos.le
  have : (1 : ℝ) ≤ (Q + 1 : ℕ) := by simp
  linarith
#print axioms code_meets
end ReadStatement.Planted
