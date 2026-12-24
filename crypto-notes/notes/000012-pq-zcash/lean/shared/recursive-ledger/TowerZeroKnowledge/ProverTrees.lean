import TowerProofs.NlLeafSoundness
/-! Prover trees, their runs against any strategy, three small logics (Fol, Post, Sy), the random-message simulator, the counting step. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
/-- a prover: clear messages are lists of field elements; abort = nothing is released -/
inductive PT (K Cell α : Type) : Type
  | ret (a : α)
  | abort
  | send (m : List K) (k : PT K Cell α)
  | coin (k : Cell → PT K Cell α)
namespace PT
variable {K Cell Msg α β γ δ C : Type}
def bind : PT K Cell α → (α → PT K Cell β) → PT K Cell β
  | ret a, f => f a
  | abort, _ => abort
  | send m k, f => send m (k.bind f)
  | coin k, f => coin fun c => (k c).bind f
def chal (π : Cell → Option C) (k : C → PT K Cell α) : PT K Cell α := send [] (coin fun y => match π y with | none => abort | some c => k c)
noncomputable def check (p : Prop) (k : PT K Cell α) : PT K Cell α := if p then k else abort
def vec (n : ℕ) (f : ℕ → K) : List K := (List.range n).map f
/-- the run against a strategy S, any function of the messages so far (all hashing, nonce search and caps are inside S) -/
def play (S : List (List K) → Cell) : PT K Cell α → List (List K) → Option (List (List K) × α)
  | ret a, h => some (h, a)
  | abort, _ => none
  | send m k, h => play S k (h ++ [m])
  | coin k, h => play S (k (S h)) h
def fx (cs : ℕ → Cell) : List (List K) → Cell := fun h => cs h.length
theorem play_bind (S) (p : PT K Cell α) (f : α → PT K Cell β) (h) : play S (p.bind f) h = (play S p h).bind fun o => play S (f o.2) o.1 := by
  induction p generalizing h <;> simp_all [bind, play]
theorem bind_assoc (p : PT K Cell α) (f : α → PT K Cell β) (g : β → PT K Cell γ) : (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p <;> simp_all [bind]
theorem chal_bind (π : Cell → Option C) (k : C → PT K Cell α) (g : α → PT K Cell β) : (chal π k).bind g = chal π fun c => (k c).bind g := by
  simp only [chal, bind]; congr 2; funext y; cases π y <;> rfl
theorem check_bind (p) (k : PT K Cell α) (g : α → PT K Cell β) : (check p k).bind g = check p (k.bind g) := by unfold check; split_ifs <;> rfl
theorem play_pre (S) (p : PT K Cell α) : ∀ h o, play S p h = some o → h <+: o.1 := by
  induction p with
  | ret a => intro h o e; cases e; exact List.prefix_rfl
  | abort => intro h o e; cases e
  | send m k ih => exact fun h o e => (List.prefix_append _ _).trans (ih _ o e)
  | coin k ih => exact fun h o e => ih _ _ o e
theorem play_congr {S S' : List (List K) → Cell} (p : PT K Cell α) (o : List (List K) × α) (s : ∀ h, h <+: o.1 → S h = S' h) : ∀ h, play S p h = some o → play S' p h = some o := by
  induction p with
  | ret a => exact fun _ e => e
  | abort => exact fun _ e => e
  | send m k ih => exact fun _ e => ih _ e
  | coin k ih => intro h e; have := s h (play_pre S (coin k) h o e); simp only [play] at e ⊢; rw [← this]; exact ih _ _ e
def view (S : List (List K) → Cell) (p : PT K Cell α) : Option (List (List K)) := (play S p []).map (·.1)
/-- adaptive coins: a released view arises against S iff it arises against the fixed coins that S gives on it -/
theorem view_fx (S) (p : PT K Cell α) (v) : view S p = some v ↔ view (fx fun n => S (v.take n)) p = some v := by
  simp only [view, Option.map_eq_some_iff]
  refine ⟨fun ⟨o, e, z⟩ => ⟨o, play_congr p o (fun h y => ?_) _ e, z⟩, fun ⟨o, e, z⟩ => ⟨o, play_congr p o (fun h y => ?_) _ e, z⟩⟩ <;>
    simp only [fx, ← z, ← List.prefix_iff_eq_take.mp y]
def Post (p : PT K Cell α) (φ : α → Prop) : Prop := ∀ S h o, play S p h = some o → φ o.2
theorem Post.ret {φ : α → Prop} {a} (h : φ a) : Post (ret a : PT K Cell α) φ := fun _ _ _ e => by cases e; exact h
theorem Post.bind {φ ψ} {p : PT K Cell α} {f : α → PT K Cell β} (s : Post p φ) (t : ∀ a, φ a → Post (f a) ψ) : Post (p.bind f) ψ := fun S h o e => by
  rw [play_bind, Option.bind_eq_some_iff] at e; obtain ⟨q, a, b⟩ := e; exact t _ (s _ _ _ a) _ _ _ b
theorem Post.send {φ m} {p : PT K Cell α} (s : Post p φ) : Post (send m p) φ := fun S _ o e => s S _ o e
theorem Post.chal {φ} {π : Cell → Option C} {k : C → PT K Cell α} (s : ∀ c, Post (k c) φ) : Post (chal π k) φ := fun S h o e => by
  simp only [PT.chal, play] at e; split at e
  · cases e
  · exact s _ _ _ _ e
theorem Post.check {φ q} {p : PT K Cell α} (s : q → Post p φ) : Post (check q p) φ := by
  unfold PT.check; split_ifs with x; exacts [s x, fun _ _ _ e => by cases e]
theorem Post.mono {φ ψ} {p : PT K Cell α} (s : Post p φ) (t : ∀ a, φ a → ψ a) : Post p ψ := fun _ _ _ e => t _ (s _ _ _ e)
theorem Post.and {φ ψ} {p : PT K Cell α} (s : Post p φ) (t : Post p ψ) : Post p fun a => φ a ∧ ψ a := fun _ _ _ e => ⟨s _ _ _ e, t _ _ _ e⟩
/-- two provers on the same fixed coins abort together or end with related words and results -/
def Sy (p : PT K Cell α) (q : PT K Cell β) (φ : List K → List K → α → β → Prop) : Prop := ∀ cs h h', h.length = h'.length →
  (play (fx cs) p h = none ∧ play (fx cs) q h' = none) ∨ ∃ x y a b, play (fx cs) p h = some (h ++ x, a) ∧ play (fx cs) q h' = some (h' ++ y, b) ∧
    x.length = y.length ∧ (x.flatten.length = y.flatten.length ∧ x.map List.length = y.map List.length) ∧ φ x.flatten y.flatten a b
theorem Sy.ret {φ : List K → List K → α → β → Prop} {a b} (h : φ [] [] a b) : Sy (ret a : PT K Cell α) (ret b) φ := fun _ _ _ _ => .inr ⟨[], [], a, b, by simp [play], by simp [play], rfl, ⟨rfl, rfl⟩, h⟩
theorem Sy.bind {φ} {ψ : List K → List K → γ → δ → Prop} {p : PT K Cell α} {q : PT K Cell β} {f g} (s : Sy p q φ)
    (t : ∀ x y a b, x.length = y.length → φ x y a b → Sy (f a) (g b) fun u v => ψ (x ++ u) (y ++ v)) : Sy (p.bind f) (q.bind g) ψ := fun cs h h' e => by
  rcases s cs h h' e with ⟨a, b⟩ | ⟨x, y, a, b, e1, e2, l, l', z⟩
  · simp [play_bind, a, b]
  simp only [play_bind, e1, e2, Option.bind_some]
  exact (t _ _ a b l'.1 z cs _ _ (by simp [e, l])).imp_right fun ⟨u, v, c, d, e3, e4, k, k', w⟩ =>
    ⟨x ++ u, y ++ v, c, d, by simpa using e3, by simpa using e4, by simp [l, k], by simp only [List.flatten_append, List.length_append, List.map_append, l', k', and_self], by simpa using w⟩
theorem Sy.send {φ : List K → List K → α → β → Prop} {m m'} {p : PT K Cell α} {q} (l : m.length = m'.length) (s : Sy p q fun u v => φ (m ++ u) (m' ++ v)) : Sy (send m p) (send m' q) φ :=
  fun cs h h' e => (s cs (h ++ [m]) (h' ++ [m']) (by simp [e])).imp_right fun ⟨u, v, c, d, e3, e4, k, k', w⟩ =>
    ⟨m :: u, m' :: v, c, d, by simpa [play] using e3, by simpa [play] using e4, by simp [k], by simp only [List.flatten_cons, List.length_append, List.map_cons, l, k', and_self], w⟩
theorem Sy.chal {φ} {π : Cell → Option C} {k : C → PT K Cell α} {k' : C → PT K Cell β} (s : ∀ c, Sy (k c) (k' c) φ) : Sy (chal π k) (chal π k') φ :=
  .send rfl fun cs h h' e => by
    simp only [play, fx, e]; cases π (cs h'.length); exacts [.inl ⟨rfl, rfl⟩, s _ cs h h' e]
theorem Sy.check {φ c} {p : PT K Cell α} {q : PT K Cell β} (s : c → Sy p q φ) : Sy (check c p) (check c q) φ := by
  unfold PT.check; split_ifs with x; exacts [s x, fun _ _ _ _ => .inl ⟨rfl, rfl⟩]
theorem Sy.mono {φ ψ} {p : PT K Cell α} {q : PT K Cell β} (s : Sy p q φ) (t : ∀ x y a b, φ x y a b → ψ x y a b) : Sy p q ψ :=
  fun cs h h' e => (s cs h h' e).imp_right fun ⟨x, y, a, b, e1, e2, l, l', z⟩ => ⟨x, y, a, b, e1, e2, l, l', t _ _ _ _ z⟩
/-- the verifier, fed the prover's messages (lengths as labelled) and the same coins, stays in step and does not reject -/
inductive Fol (enc : List K → Msg) (φ : β → α → Prop) : PT K Cell β → IP Msg Cell α → Prop
  | ret {b a} : φ b a → Fol enc φ (ret b) (.ret a)
  | abort {V} : Fol enc φ abort V
  | send {m k n k'} : n = 2 * m.length → Fol enc φ k (k' (enc m)) → Fol enc φ (send m k) (.send n k')
  | coin {k n k'} : (∀ y, Fol enc φ (k y) (k' y)) → Fol enc φ (coin k) (.coin n k')
variable {enc : List K → Msg}
theorem Fol.bind {φ : β → α → Prop} {ψ : γ → δ → Prop} {p : PT K Cell β} {V f g} (s : Fol enc φ p V) (t : ∀ b a, φ b a → Fol enc ψ (f b) (g a)) : Fol enc ψ (p.bind f) (V.bind g) := by
  induction s with
  | ret h => exact t _ _ h
  | abort => exact .abort
  | send l _ ih => exact .send l ih
  | coin _ ih => exact .coin ih
theorem Fol.beq {ψ : γ → δ → Prop} {p : PT K Cell α} {V f g} (s : Fol enc Eq p V) (t : ∀ a, Fol enc ψ (f a) (g a)) : Fol enc ψ (p.bind f) (V.bind g) := s.bind fun _ a e => e ▸ t _
theorem Fol.chal {φ : β → α → Prop} {π : Cell → Option C} {k k'} (s : ∀ c, Fol enc φ (k c) (k' c)) : Fol enc φ (chal π k) (IP.chal π k') :=
  .send rfl (.coin fun y => by cases π y; exacts [.abort, s _])
theorem Fol.test {φ : β → α → Prop} {c} {p : PT K Cell β} {V} (s : c → Fol enc φ p V) : Fol enc φ (check c p) V := by
  unfold check; split_ifs with x; exacts [s x, .abort]
theorem Fol.check {φ : β → α → Prop} {c} [Decidable c] {p : PT K Cell β} {V} (x : c) (s : Fol enc φ p V) : Fol enc φ p (IP.check c V) := by rwa [IP.check, if_pos x]
/-- the simulator of a table-free phase: the verifier's own tree, fed words from a tape -/
def sim (enc : List K → Msg) : IP Msg Cell α → List K → PT K Cell α
  | .ret a, _ => ret a
  | .rej, _ => abort
  | .send n k, τ => send (τ.take (n / 2)) (sim enc (k (enc (τ.take (n / 2)))) (τ.drop (n / 2)))
  | .coin _ k, τ => coin fun y => sim enc (k y) τ
theorem Fol.sim {φ : β → α → Prop} {p : PT K Cell β} {V} (s : Fol enc φ p V) (S) : ∀ h x b, play S p h = some (h ++ x, b) → ∃ a, φ b a ∧ play S (sim enc V x.flatten) h = some (h ++ x, a) := by
  induction s with
  | ret z => intro h x b e; simp only [play, Option.some.injEq, Prod.mk.injEq, List.self_eq_append_right] at e; exact ⟨_, e.2 ▸ z, by simp [PT.sim, play, e.1]⟩
  | abort => intro h x b e; cases e
  | @send m k n k' l _ ih =>
    intro h x b e
    obtain ⟨u, z⟩ := play_pre S k _ _ e
    obtain rfl : x = m :: u := by simpa using z.symm
    obtain ⟨a, y, w⟩ := ih (h ++ [m]) u b (by simpa [play] using e)
    exact ⟨a, y, by simpa [PT.sim, play, l] using w⟩
  | coin _ ih => exact fun h x b e => ih _ h x b e
end PT
section Bal
variable {Ω U V : Type} [Fintype Ω] [Fintype U] [Fintype V]
/-- φ of a uniform point is uniform -/
def Unif (φ : Ω → U) : Prop := ∀ u, #{ω | φ ω = u} * Fintype.card U = Fintype.card Ω
theorem Unif.unit : Unif fun _ : Ω => () := fun _ => by simp
/-- one more block: shifts σ d keep the earlier blocks and sweep the new one -/
theorem Unif.step [AddGroup Ω] {ψ : Ω → V} (h : Unif ψ) (φ : Ω → U) (σ : U → Ω) (a : ∀ ω d, ψ (ω + σ d) = ψ ω) (b : ∀ ω, Function.Injective fun d => φ (ω + σ d)) :
    Unif fun ω => (ψ ω, φ ω) := fun ⟨v, u⟩ => by
  have c : ∀ d, #{ω | ψ ω = v ∧ φ (ω + σ d) = u} = #{ω | (ψ ω, φ ω) = (v, u)} := fun d =>
    card_bij (fun ω _ => ω + σ d) (fun ω m => by simpa [a] using m) (fun _ _ _ _ e => add_right_cancel e) fun ω m => ⟨ω - σ d, by
      have := a (ω - σ d) d; simp only [sub_add_cancel] at this; simpa [← this] using m, sub_add_cancel _ _⟩
  have e : ∑ d, #{ω | ψ ω = v ∧ φ (ω + σ d) = u} = #{ω | ψ ω = v} := by
    simp only [card_filter]; rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    obtain ⟨d, z⟩ := (Finite.surjective_of_injective (b ω)) u
    by_cases y : ψ ω = v
    · rw [sum_eq_single d (fun d' _ n => if_neg fun w => n (b ω (w.2.trans z.symm))) (by simp)]; simp only at z; simp [y, z]
    · simp [y]
  simp only [c, sum_const, card_univ, smul_eq_mul] at e
  rw [Fintype.card_prod, ← h v, ← e]; simp only [← c (φ 0)]; ring
theorem Unif.add [AddGroup Ω] [AddGroup U] {ψ : Ω → V} (h : Unif ψ) (φ : Ω → U) (s : ∀ d, ∃ x, ∀ ω, ψ (ω + x) = ψ ω ∧ φ (ω + x) = φ ω + d) : Unif fun ω => (ψ ω, φ ω) := by
  choose σ s using s
  exact h.step φ σ (fun ω d => (s d ω).1) fun ω d d' e => by simpa [(s _ ω).2] using e
theorem Unif.pr [Nonempty Ω] {φ : Ω → U} (h : Unif φ) (p : U → Prop) : pr (fun ω => p (φ ω)) = pr p := by
  have c : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  haveI : Nonempty U := ⟨φ (Classical.arbitrary _)⟩
  have d : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  unfold TowerProofs.pr; rw [div_eq_div_iff c.ne' d.ne']; norm_cast
  rw [card_eq_sum_card_fiberwise (f := φ) (t := {u | p u}) fun ω m => by simpa using m, sum_mul, sum_congr rfl (g := fun _ => Fintype.card Ω) fun u m => ?_]; · simp
  rw [← h u]; congr 2; ext ω; simp only [mem_filter, mem_univ, true_and] at m ⊢; exact ⟨fun z => z.2, fun z => ⟨z ▸ m, z⟩⟩
end Bal
end TowerProofs
