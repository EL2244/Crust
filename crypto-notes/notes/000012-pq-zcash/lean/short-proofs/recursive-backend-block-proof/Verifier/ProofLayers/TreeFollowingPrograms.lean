import Verifier.ProofLayers.ByteVerifierTrees
/-! Programs that follow a tree. -/
namespace TerminalVerifier
open SampledLists SampledLists.Pt
open UniformProbability (Pr Pr_mono Pr_false)
variable {α α' β β' I : Type} {e0 : ℚ}
/-- a message (or none) and a draw, then l' -/
def One (m : ByteArray) (y : Cell) (l l' : List Ev) : Prop := l = .abs m :: .draw y :: l' ∨ m = .empty ∧ l = .draw y :: l'
namespace CT
def bind : CT α → (α → CT β) → CT β
  | ret a, f => f a | rej, _ => rej | draw thr k, f => draw thr fun m c => (k m c).bind f
inductive Ends : CT α → List Ev → α → Prop
  | ret {a} : Ends (ret a) [] a
  | draw {thr k m y l l' a} : One m y l l' → pass thr y → Ends (k m y.co) l' a → Ends (draw thr k) l a
theorem Ends.walk {t : CT α} {l a} (h : Ends t l a) : t.walk .empty l = .ret a := by
  induction h with
  | ret => rfl
  | draw o p _ ih => obtain rfl | ⟨rfl, rfl⟩ := o <;> exact (walk_draw p).trans ih
theorem Ends.bind {t : CT α} {f : α → CT β} {l l' a b} (h : Ends t l a) (k : Ends (f a) l' b) : Ends (t.bind f) (l ++ l') b := by
  induction h with
  | ret => exact k
  | draw o p _ ih => exact .draw (o.imp (· ▸ rfl) (.imp_right (· ▸ rfl))) p (ih k)
theorem Sim.bind {t : Pt α} {t' f} {f' : α → CT β} (h : Sim e0 t t') (k : ∀ a, Sim e0 (f a) (f' a)) : Sim e0 (t.bind f) (t'.bind f') := by
  induction h with
  | ret => exact k _
  | rej => exact .rej
  | round e d g b _ n ih => exact .round e d g b ih fun m c y => by rw [n m c y]; rfl
  | lag _ ih => exact .lag ih
  | free m c _ ih => exact .free m c ih
end CT
open CT
abbrev Ch.at (c : Ch) (B : Lg' × D4) : Ch := { c with sid := B.2 }
/-- ONE byte tree simulates t, and every run of p i (with H i) from c, with any log and sid, ends in a leaf a with R i (value) a -/
def Ref (e0 : ℚ) (c : Ch) (H : I → Prop) (p : I → M β) (t : Pt α) (R : I → β → α → Prop) : Prop :=
  ∃ ct, Sim e0 t ct ∧ ∀ (B : Lg' × D4) i l b c', H i → Run B.1 (p i) (c.at B) l b c' → c' = c.at B ∧ ∃ a, Ends ct l a ∧ R i b a
namespace Ref
variable {c : Ch} {H : I → Prop} {p : I → M β} {t : Pt α} {R : I → β → α → Prop}
theorem mono {J} {H' : J → Prop} {p' R'} (h : Ref e0 c H' p' t R')
    (k : ∀ (B : Lg' × D4) i l b c', H i → Run B.1 (p i) (c.at B) l b c' → ∃ j, H' j ∧ Run B.1 (p' j) (c.at B) l b c' ∧ ∀ a, R' j b a → R i b a) : Ref e0 c H p t R :=
  h.imp fun _ => .imp_right fun h B i l b c' x r => have ⟨j, y, r, z⟩ := k B i l b c' x r; (h B j l b c' y r).imp_right (.imp fun a => .imp_right (z a))
theorem imp {H' R'} (h : Ref e0 c H' p t R') (k : ∀ i, H i → H' i ∧ ∀ b a, R' i b a → R i b a) : Ref e0 c H p t R :=
  h.mono fun _ i _ b _ x r => ⟨i, (k i x).1, r, (k i x).2 b⟩
theorem dead (h : ∀ (B : Lg' × D4) i l b c', H i → ¬ Run B.1 (p i) (c.at B) l b c') : Ref e0 c H p t R := ⟨_, .rej, fun B i l b c' x r => (h B i l b c' x r).elim⟩
theorem ret {a} {g : I → β} (h : ∀ i, H i → R i (g i) a) : Ref e0 c H (fun i => pure (g i)) (.ret a) R :=
  ⟨_, .ret, fun _ i _ _ _ x r => by obtain ⟨rfl, rfl, rfl⟩ := r.pure; exact ⟨rfl, a, .ret, h i x⟩⟩
theorem need {x : I → Bool} {s} (h : Ref e0 c (fun i => H i ∧ x i = true) p t R) : Ref e0 c H (fun i => need (x i) s >>= fun _ => p i) t R :=
  h.mono fun _ i _ _ _ y r => ⟨i, ⟨y, r.need.1⟩, r.need.2, fun _ => id⟩
theorem bind {f : α → Pt α'} {g : I → β → M β'} {R'} (h : Ref e0 c H p t R)
    (k : ∀ a, Ref e0 c (fun j : I × β => H j.1 ∧ R j.1 j.2 a) (fun j => g j.1 j.2) (f a) fun j => R' j.1) : Ref e0 c H (fun i => p i >>= g i) (t.bind f) R' := by
  obtain ⟨ct, s, h⟩ := h
  choose f' s' k using k
  refine ⟨_, s.bind s', fun B i l b c' x r => ?_⟩
  obtain ⟨_, _, u, _, rfl, r, r'⟩ := r.bind
  obtain ⟨rfl, a, e, y⟩ := h _ _ _ _ _ x r
  exact (k a B (i, u) _ _ _ ⟨x, y⟩ r').imp_right (.imp fun _ => .imp_left e.bind)
theorem bind_ret : ∀ t : Pt α, t.bind .ret = t
  | .ret _ => rfl
  | .round _ _ _ _ k => congrArg _ (funext₂ fun m c => bind_ret (k m c))
/-- the tree is over, the program goes on without events -/
theorem tail {g : I → β → M β'} {R'} (h : Ref e0 c H p t R)
    (k : ∀ a, Ref e0 c (fun j : I × β => H j.1 ∧ R j.1 j.2 a) (fun j => g j.1 j.2) (.ret a) fun j => R' j.1) : Ref e0 c H (fun i => p i >>= g i) t R' :=
  bind_ret t ▸ h.bind k
theorem round {ε M' C fin} {k : M' → C → Pt α} (thr) (e : ByteArray → M') (d : ByteArray → Co → Option C) (H' : ByteArray → Co → I → Prop) (p' : ByteArray → Co → I → M β)
    (g : ε * (if thr = 0 then 2 ^ 64 else thr : ℕ) / 2 ^ 64 ≤ e0) (bal : ∀ m p, Pr (fun c' => ∃ c, d m c' = some c ∧ p c) ≤ @Pr C fin p)
    (st : ∀ (B : Lg' × D4) i l b c', H i → Run B.1 (p i) (c.at B) l b c' → ∃ m y l', One m y l l' ∧ pass thr y ∧ d m y.co ≠ none ∧ H' m y.co i ∧ Run B.1 (p' m y.co i) (c.at B) l' b c')
    (h : ∀ m y x, d m y = some x → Ref e0 c (H' m y) (p' m y) (k (e m) x) R) : Ref e0 c H p (.round ε M' C fin k) R := by
  have : ∀ m y, ∃ ct, (d m y = none → ct = .rej) ∧ ∀ x, d m y = some x → Sim e0 (k (e m) x) ct ∧
      ∀ (B : Lg' × D4) i l b c', H' m y i → Run B.1 (p' m y i) (c.at B) l b c' → c' = c.at B ∧ ∃ a, Ends ct l a ∧ R i b a := fun m y => by
    rcases z : d m y with _ | x
    · exact ⟨_, fun _ => rfl, nofun⟩
    · exact Exists.imp (fun _ u => ⟨nofun, by rintro _ ⟨⟩; exact u⟩) (h m y x z)
  choose k' n u using this
  refine ⟨_, .round e d g bal (fun m y x z => (u m y x z).1) n, fun B i l b c' x r => ?_⟩
  obtain ⟨m, y, l', o, q, z, x, r⟩ := st _ _ _ _ _ x r
  obtain ⟨_, z⟩ := Option.ne_none_iff_exists'.1 z
  exact ((u m _ _ z).2 _ _ _ _ _ x r).imp_right (.imp fun _ => .imp_left (.draw o q))
theorem lag {s} (h : Ref e0 c H p t R) : Ref e0 c H (fun i => chal s >>= fun _ => p i) t R :=
  have ⟨ct, a, b⟩ := h
  ⟨.draw 0 fun _ _ => ct, .lag fun _ _ => a, fun B i _ _ _ x r => by
    obtain ⟨_, _, _, rfl, ⟨y, rfl, u, v⟩, r'⟩ := (chal_d _ _ _).step r
    exact (b B i _ _ _ x r').imp_right (.imp fun _ => .imp_left (.draw (.inr ⟨rfl, rfl⟩) u))⟩
theorem free {M' C fin} {k : M' → C → Pt α} (m x) (h : Ref e0 c H p (k m x) R) : Ref e0 c H p (.round 0 M' C fin k) R := Exists.imp (fun _ => .imp_left (.free m x)) h
theorem thrF_ok {ε : ℚ} {lam s nu : ℕ} (a : lam ≤ 60 + s) (b : 0 < 15 * 2 ^ (60 + s - lam) / nu) (e : ε ≤ 16 / 15 * nu / 2 ^ s) :
    ε * (if thrF lam s nu = 0 then 2 ^ 64 else thrF lam s nu : ℕ) / 2 ^ 64 ≤ 1 / 2 ^ lam := by
  have h : nu * (if thrF lam s nu = 0 then 2 ^ 64 else thrF lam s nu) ≤ 15 * 2 ^ (60 + s - lam) := by
    refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.mul_div_le _ nu)
    unfold thrF; dsimp only; split_ifs <;> omega
  generalize (if thrF lam s nu = 0 then 2 ^ 64 else thrF lam s nu) = t at *
  have h : (nu * t : ℚ) ≤ 15 * 2 ^ (60 + s - lam) := by exact_mod_cast h
  have z : (2 : ℚ) ^ (60 + s - lam) * 2 ^ lam = 2 ^ 60 * 2 ^ s := by rw [← pow_add, Nat.sub_add_cancel a, pow_add]
  calc _ ≤ 16 / 15 * (nu : ℚ) / 2 ^ s * t / 2 ^ 64 := by gcongr
    _ = 16 / 15 * ((nu : ℚ) * t) / 2 ^ s / 2 ^ 64 := by ring
    _ ≤ 16 / 15 * ((15 : ℚ) * 2 ^ (60 + s - lam)) / 2 ^ s / 2 ^ 64 := by gcongr
    _ = _ := by field_simp; linear_combination 16 * z
/-- a round drawn by chal after q, which sends the message -/
theorem chal {ε : ℚ} {M' C fin γ} {k : M' → C → Pt α} {kind thr} {q : I → M γ} {f : I → γ → Xof → M β} (e : ByteArray → M') (d : Co → C)
    (H' : ByteArray → I → Prop) (w : ByteArray → I → γ) (g : ε * (if thr = 0 then 2 ^ 64 else thr : ℕ) / 2 ^ 64 ≤ e0) (bal : ∀ p, Pr (fun c' => p (d c')) ≤ @Pr C fin p)
    (st : ∀ (B : Lg' × D4) i l b c', H i → Run B.1 (q i) (c.at B) l b c' → c' = c.at B ∧ ∃ m, (l = [.abs m] ∨ m = .empty ∧ l = []) ∧ H' m i ∧ b = w m i)
    (h : ∀ m y, Ref e0 c (H' m) (fun i => f i (w m i) y.xof) (k (e m) (d y)) R) :
    Ref e0 c H (fun i => q i >>= fun u => chal kind thr >>= f i u) (.round ε M' C fin k) R := by
  refine .round thr e (fun _ y => some (d y)) (fun m _ => H' m) _ g (fun _ p => by simpa using bal p) (fun B i l b c' x r => ?_) (by rintro m y _ ⟨⟩; exact h m y)
  obtain ⟨_, _, _, _, rfl, r0, r⟩ := r.bind
  obtain ⟨rfl, m, o, x, rfl⟩ := st _ _ _ _ _ x r0
  obtain ⟨_, l', _, rfl, ⟨y, rfl, v, rfl⟩, r⟩ := (chal_d _ _ _).step r
  exact ⟨m, y, l', by obtain rfl | ⟨rfl, rfl⟩ := o; exacts [.inl rfl, .inr ⟨rfl, rfl⟩], v, nofun, x, r⟩
/-- a round drawn by chalF after q, which sends the message -/
theorem chalF' {ε : ℚ} {M' C fin γ} {k : M' → C → Pt α} {kind} {s nu : ℕ} {q : I → M γ} {f : I → γ → Xof → M β} (e : ByteArray → M') (d : ByteArray → Co → Option C)
    (H' : ByteArray → I → Prop) (w : ByteArray → I → γ) (g : c.par.g.i "lam" ≤ 60 + s → 0 < 15 * 2 ^ (60 + s - c.par.g.i "lam") / nu →
      ε * (if thrF (c.par.g.i "lam") s nu = 0 then 2 ^ 64 else thrF (c.par.g.i "lam") s nu : ℕ) / 2 ^ 64 ≤ e0)
    (bal : ∀ m p, Pr (fun c' => ∃ c, d m c' = some c ∧ p c) ≤ @Pr C fin p)
    (st : ∀ (B : Lg' × D4) i l b c', H i → Run B.1 (q i) (c.at B) l b c' → c' = c.at B ∧ ∃ m, (l = [.abs m] ∨ m = .empty ∧ l = []) ∧ H' m i ∧ b = w m i)
    (h1 : ∀ m y, d m y = none → ∀ (B : Lg' × D4) i l b c', ¬ Run B.1 (f i (w m i) y.xof) (c.at B) l b c')
    (h : ∀ m y x, d m y = some x → Ref e0 c (H' m) (fun i => f i (w m i) y.xof) (k (e m) x) R) :
    Ref e0 c H (fun i => q i >>= fun u => chalF kind s nu >>= f i u) (.round ε M' C fin k) R := by
  have u : ∀ (B : Lg' × D4) i l b c', H i → Run B.1 (q i >>= fun u => TerminalVerifier.chalF kind s nu >>= f i u) (c.at B) l b c' → (c.par.g.i "lam" ≤ 60 + s ∧ 0 < 15 * 2 ^ (60 + s - c.par.g.i "lam") / nu) ∧ ∃ m y l', One m y l l' ∧ pass (thrF (c.par.g.i "lam") s nu) y ∧
      d m y.co ≠ none ∧ H' m i ∧ Run B.1 (f i (w m i) y.co.xof) (c.at B) l' b c' := fun B i l b c' x r => by
    obtain ⟨_, _, _, _, rfl, r0, r⟩ := r.bind
    obtain ⟨rfl, m, o, x, rfl⟩ := st _ _ _ _ _ x r0
    obtain ⟨_, l', _, _, rfl, r0, r⟩ := r.bind
    obtain ⟨rfl, a, y, rfl, v, rfl⟩ := chalF_r r0
    exact ⟨a, m, y, l', by obtain rfl | ⟨rfl, rfl⟩ := o; exacts [.inl rfl, .inr ⟨rfl, rfl⟩], v, fun n => h1 m _ n _ _ _ _ _ r, x, r⟩
  by_cases a : c.par.g.i "lam" ≤ 60 + s ∧ 0 < 15 * 2 ^ (60 + s - c.par.g.i "lam") / nu
  exacts [.round _ e d (fun m _ => H' m) _ (g a.1 a.2) bal (fun B i l b c' x r => (u B i l b c' x r).2) h, .dead fun B i l b c' x r => a (u B i l b c' x r).1]
theorem chalF {ε : ℚ} {M' C fin γ} {k : M' → C → Pt α} {kind} {s nu : ℕ} {q : I → M γ} {f : I → γ → Xof → M β} (e : ByteArray → M') (d : ByteArray → Co → Option C)
    (H' : ByteArray → I → Prop) (w : ByteArray → I → γ) (h0 : 1 / 2 ^ c.par.g.i "lam" ≤ e0) (g : ε ≤ 16 / 15 * nu / 2 ^ s)
    (bal : ∀ m p, Pr (fun c' => ∃ c, d m c' = some c ∧ p c) ≤ @Pr C fin p)
    (st : ∀ (B : Lg' × D4) i l b c', H i → Run B.1 (q i) (c.at B) l b c' → c' = c.at B ∧ ∃ m, (l = [.abs m] ∨ m = .empty ∧ l = []) ∧ H' m i ∧ b = w m i)
    (h1 : ∀ m y, d m y = none → ∀ (B : Lg' × D4) i l b c', ¬ Run B.1 (f i (w m i) y.xof) (c.at B) l b c')
    (h : ∀ m y x, d m y = some x → Ref e0 c (H' m) (fun i => f i (w m i) y.xof) (k (e m) x) R) :
    Ref e0 c H (fun i => q i >>= fun u => TerminalVerifier.chalF kind s nu >>= f i u) (.round ε M' C fin k) R :=
  chalF' e d H' w (fun a b => (thrF_ok a b g).trans h0) bal st h1 h
end Ref
end TerminalVerifier
