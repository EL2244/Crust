import Validator.ValidatorProofs.Sim
import Validator.ValidatorProofs.Base
/-! Completeness of the executable verifier's trees. -/
open Finset
set_option linter.deprecated false
namespace ByteValidator
open SealLevels
/-- A committed tree: level, width, bytes of a column, columns. -/
structure Tr where
  (l N nb : ℕ)
  col : ℕ → Str
def Tr.Ok (t : Tr) : Prop := t.N ≤ 2 ^ 26 ∧ t.nb ≤ 1024 ∧ ∀ q, (t.col q).length = t.nb
def Tr.at (t : Tr) (q : ℕ) : Str := fit (88 * ((t.nb + 87) / 88)) (t.col q)
namespace XP
variable {α β : Type}
/-- On all admitted coins some words and trees lead to good. σ is 0 after a round, 1 after words, 2 after a root; d is the budget left:
a word costs 1, a round 16, a root 32, a column 116. -/
def Comp (good : α → List Tr → ℕ → ℕ → Prop) : XP α → List Tr → ℕ → ℕ → Prop
  | pure a, Us, σ, d => good a Us σ d
  | fail, _, _, _ => False
  | send n c k, Us, σ, d => n ≤ d ∧ ∃ s : Str, s.length + c = 16 * n ∧ Comp good (k (wl n (s ++ zero c)).toArray) Us (max σ 1) (d - n)
  | round b n f0 f1 k, Us, _, d => (16 ≤ d ∧ b ≤ 24 ∧ n < 1022 ∧ f1 ≤ n) ∧ ∀ c : V, c.size = n → offSub c f0 f1 → Comp good (k c) Us 0 (d - 16)
  | root l _ k, Us, σ, d => (32 ≤ d ∧ σ ≤ 1) ∧ ∃ t : Tr, t.Ok ∧ t.l = l ∧ Comp good (k ()) (Us ++ [t]) 2 (d - 32)
  | cols j l nb N qs k, Us, σ, d => ∃ t, Us[j]? = some t ∧ (116 * qs.length ≤ d ∧ t.l = l ∧ t.nb = nb ∧ t.N = N ∧ ∀ q ∈ qs, q < N) ∧
    Comp good (k (qs.map t.at)) Us σ (d - 116 * qs.length)
theorem comp_bind {good} (f : α → XP β) (e : XP α) : ∀ Us σ d, (e.bind f).Comp good Us σ d ↔ e.Comp (fun a => (f a).Comp good) Us σ d := by
  induction e <;> simp only [bind, Comp, implies_true, *]
theorem Comp.mono {good good' : α → List Tr → ℕ → ℕ → Prop} (h : ∀ a Us σ d, good a Us σ d → good' a Us σ d) {e : XP α} :
    ∀ {Us σ d}, e.Comp good Us σ d → e.Comp good' Us σ d := by
  induction e with
  | pure => exact h _ _ _ _
  | fail => exact id
  | send _ _ _ ih => exact .imp_right (.imp fun _ => .imp_right (ih _))
  | round _ _ _ _ _ ih => exact .imp_right fun x c s o => ih _ (x c s o)
  | root _ _ _ ih => exact .imp_right (.imp fun _ => .imp_right (.imp_right (ih _)))
  | cols _ _ _ _ _ _ ih => exact .imp fun _ => .imp_right (.imp_right (ih _))
/-- The same on the trees Us, for parts with no root: at cost n. -/
def CpAt (Us : List Tr) (e : XP α) (n : ℕ) (good : α → Prop) : Prop :=
  ∀ σ d K, σ ≤ 1 → n ≤ d → (∀ a σ' d', good a → σ' ≤ 1 → d ≤ d' + n → K a Us σ' d') → e.Comp K Us σ d
/-- Parts with no root and no column. -/
def Cp (e : XP α) (n : ℕ) (good : α → Prop) : Prop := ∀ Us, CpAt Us e n good
variable {Us : List Tr} {e : XP α} {n m : ℕ} {good good' : α → Prop}
theorem wl_bytes : ∀ l : List F, wl l.length (l.flatMap F.bytes ++ zero 0) = l
  | [] => rfl
  | a :: l => by
    have := val_lt a.bytes
    rw [List.flatMap_cons, List.append_assoc, List.length_cons, wl, List.drop_left' (bytes_len a), wl_bytes l, word_eq, List.drop_zero, val_append, bytes_len, val_bytes]
    refine congrArg (· :: l) (F.toNat_inj ?_)
    rw [F.toNat_ofNat, show 256 ^ 16 = 2 ^ 128 by norm_num, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (F.toNat_lt a)]
theorem CpAt.pure {a} (h : good a) : CpAt Us (.pure a) n good := fun _ _ _ s _ k => k _ _ _ h s (Nat.le_add_right _ _)
theorem CpAt.mono (h : CpAt Us e n good) (l : n ≤ m) (t : ∀ a, good a → good' a) : CpAt Us e m good' :=
  fun σ d K s u k => h σ d K s (l.trans u) fun a σ' d' x y z => k a σ' d' (t a x) y (by omega)
theorem CpAt.bind {f : α → XP β} {g : β → Prop} (h : CpAt Us e n good) (t : ∀ a, good a → CpAt Us (f a) m g) : CpAt Us (e.bind f) (n + m) g :=
  fun σ d K s u k => (comp_bind _ _ _ _ _).2 (h σ d _ s (by omega) fun a σ' d' x y z =>
    t a x σ' d' K y (by omega) fun b σ'' d'' x' y' z' => k b σ'' d'' x' y' (by omega))
theorem CpAt.test {c : Bool} {k} (x : c) (h : CpAt Us (k ()) n good) : CpAt Us (test c k) n good := by rwa [XP.test, if_pos x]
theorem CpAt.sendS {c k} (s : Str) (x : s.length + c = 16 * m) (h : CpAt Us (k (wl m (s ++ zero c)).toArray) n good) :
    CpAt Us (.send m c k) (m + n) good := fun σ d K u v t =>
  ⟨by omega, s, x, h _ _ K (by omega) (by omega) fun a σ' d' y z w => t a σ' d' y z (by omega)⟩
theorem CpAt.send {k} (w : V) (x : w.size = m) (h : CpAt Us (k w) n good) : CpAt Us (.send m 0 k) (m + n) good := by
  subst x
  refine .sendS (w.toList.flatMap F.bytes) (by simp [List.length_flatMap, Nat.mul_comm]) ?_
  rwa [← Array.length_toList, wl_bytes]
theorem CpAt.round {b f0 f1 k} (l : b ≤ 24 ∧ m < 1022 ∧ f1 ≤ m) (h : ∀ c : V, c.size = m → offSub c f0 f1 → CpAt Us (k c) n good) :
    CpAt Us (.round b m f0 f1 k) (16 + n) good := fun σ d K u v t =>
  ⟨⟨by omega, l⟩, fun c x y => h c x y _ _ K (by omega) (by omega) fun a σ' d' y z w => t a σ' d' y z (by omega)⟩
theorem CpAt.cols {j qs k} {t : Tr} (x : Us[j]? = some t) (y : ∀ q ∈ qs, q < t.N) (h : CpAt Us (k (qs.map t.at)) n good) :
    CpAt Us (.cols j t.l t.nb t.N qs k) (116 * qs.length + n) good := fun σ d K u v z =>
  ⟨t, x, ⟨by omega, rfl, rfl, rfl, y⟩, h σ _ K u (by omega) fun a σ' d' p q r => z a σ' d' p q (by omega)⟩
theorem Cp.pure {a} (h : good a) : Cp (.pure a) n good := fun _ => .pure h
theorem Cp.mono (h : Cp e n good) (l : n ≤ m) (t : ∀ a, good a → good' a) : Cp e m good' := fun Us => (h Us).mono l t
theorem Cp.bind {f : α → XP β} {g : β → Prop} (h : Cp e n good) (t : ∀ a, good a → Cp (f a) m g) : Cp (e.bind f) (n + m) g :=
  fun Us => (h Us).bind fun a x => t a x Us
theorem Cp.test {c : Bool} {k} (x : c) (h : Cp (k ()) n good) : Cp (test c k) n good := fun Us => .test x (h Us)
theorem Cp.send {k} (w : V) (x : w.size = m) (h : Cp (k w) n good) : Cp (.send m 0 k) (m + n) good := fun Us => .send w x (h Us)
theorem Cp.round {b f0 f1 k} (l : b ≤ 24 ∧ m < 1022 ∧ f1 ≤ m) (h : ∀ c : V, c.size = m → offSub c f0 f1 → Cp (k c) n good) :
    Cp (.round b m f0 f1 k) (16 + n) good := fun Us => .round l fun c x y => h c x y Us
variable {io : F → F} (i : Function.Surjective io)
include i
/-- Any two words may be sent. -/
theorem cp_sumr (v a b : F) : Cp (sumr io v) 18 fun o => o.2 = a + o.1 * (v + b + o.1 * b) := by
  obtain ⟨a, rfl⟩ := i a
  obtain ⟨b, rfl⟩ := i b
  exact .send (m := 2) (n := 16 + 0) #[a, b] rfl (.round (b := 6) (m := 1) (f1 := 0) (by decide) fun _ _ _ => .pure rfl)
theorem cp_eqr (r v a b : F) : Cp (eqr io r v) 18 fun o => o.2 = v + r * (a + b) + o.1 * a + o.1 * o.1 * b := by
  obtain ⟨a, rfl⟩ := i a
  obtain ⟨b, rfl⟩ := i b
  exact .send (m := 2) (n := 16 + 0) #[a, b] rfl (.round (b := 6) (m := 1) (f1 := 0) (by decide) fun _ _ _ => .pure rfl)
omit i
/-- Rounds under an invariant I of the coins so far and the value. -/
theorem cp_rounds {f : ℕ → F → XP (F × F)} (I : List F → F → Prop) (N : ℕ) (h : ∀ l v, l.length < N → I l v → Cp (f l.length v) 18 fun o => I (l ++ [o.1]) o.2) :
    ∀ n l v, l.length + n ≤ N → I l v → Cp (rounds f n l.length v) (18 * n) fun o => o.1.length = n ∧ I (l ++ o.1) o.2
  | 0, _, _, _, x => .pure ⟨rfl, by rwa [List.append_nil]⟩
  | n + 1, l, v, u, x => (((h l v (by omega) x).bind fun o y => (by simpa using cp_rounds I N h n (l ++ [o.1]) o.2 (by simp; omega) y :
      Cp (rounds f n (l.length + 1) o.2) (18 * n) fun r => r.1.length = n ∧ I (l ++ o.1 :: r.1) r.2).bind (m := 0)
      fun _ z => .pure ⟨congrArg (· + 1) z.1, z.2⟩)).mono (by omega) fun _ => id
end XP
end ByteValidator
