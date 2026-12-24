import Vrf.Hash.Statement.Trace
import Common.Laws
/-! Lemmas on walk, climb, node and siblings for a fixed hash, and their passage from one monad to another. -/
namespace Vrf.Hash
open Common
variable {P N α β : Type}

section Fixed
variable (step : ℕ → N → N) (par : ℕ → ℕ → N → N → N) (leaf : ℕ → N)
/-- The algorithms at a fixed hash, as plain functions. -/
abbrev walkI (j : ℕ) (x : N) : N := walk (M := Id) step j x
abbrev climbI (l c : ℕ) (x : N) (p : List N) : N := climb (M := Id) par l c x p
abbrev nodeI (l i : ℕ) : N := node (M := Id) par leaf l i
abbrev siblingsI (h c : ℕ) : List N := siblings (M := Id) par leaf h c
theorem walkI_zero (x : N) : walkI step 0 x = x := rfl
theorem walkI_succ (j : ℕ) (x : N) : walkI step (j + 1) x = walkI step j (step j x) := rfl
theorem walkI_add (j k : ℕ) (x : N) : walkI step (j + k) x = walkI step j (walkI (fun i => step (j + i)) k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, walkI_succ, ih, walkI_succ]
theorem walkI_const (f : N → N) (j : ℕ) (x : N) : walkI (fun _ => f) j x = f^[j] x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [walkI_succ, ih]; rfl
theorem climbI_nil (l c : ℕ) (x : N) : climbI par l c x [] = x := rfl
theorem climbI_cons (l c : ℕ) (x s : N) (p : List N) : climbI par l c x (s :: p) =
    climbI par (l + 1) (c / 2) (if c % 2 = 0 then par l (c / 2) x s else par l (c / 2) s x) p := by
  by_cases h : c % 2 = 0 <;> simp only [climbI, climb, h, if_true, if_false] <;> rfl
theorem nodeI_zero (i : ℕ) : nodeI par leaf 0 i = leaf i := rfl
theorem nodeI_succ (l i : ℕ) :
    nodeI par leaf (l + 1) i = par l i (nodeI par leaf l (2 * i)) (nodeI par leaf l (2 * i + 1)) := rfl
theorem siblingsI_eq (h c : ℕ) :
    siblingsI par leaf h c = (List.range h).map fun l => nodeI par leaf l ((c / 2 ^ l) ^^^ 1) := by
  simp only [siblingsI, siblings]; exact List.mapM_pure (m := Id) ..
theorem siblingsI_length (h c : ℕ) : (siblingsI par leaf h c).length = h := by simp [siblingsI_eq]
theorem xor_one (c : ℕ) : c ^^^ 1 = if c % 2 = 0 then c + 1 else c - 1 := by
  split
  · exact Nat.xor_one_of_even (Nat.even_iff.2 ‹_›)
  · exact Nat.xor_one_of_odd (Nat.odd_iff.2 (by omega))
/-- One level of an honest path. -/
theorem par_sibling (l c : ℕ) : (if c % 2 = 0 then par l (c / 2) (nodeI par leaf l c) (nodeI par leaf l (c ^^^ 1))
    else par l (c / 2) (nodeI par leaf l (c ^^^ 1)) (nodeI par leaf l c)) = nodeI par leaf (l + 1) (c / 2) := by
  rw [nodeI_succ, xor_one]
  split
  · rw [show 2 * (c / 2) = c by omega]
  · rw [show 2 * (c / 2) = c - 1 by omega, show c - 1 + 1 = c by omega]
theorem climbI_node (h l c : ℕ) : climbI par l c (nodeI par leaf l c)
    ((List.range h).map fun k => nodeI par leaf (l + k) ((c / 2 ^ k) ^^^ 1)) = nodeI par leaf (l + h) (c / 2 ^ h) := by
  induction h generalizing l c with
  | zero => simp [climbI_nil]
  | succ h ih =>
    rw [List.range_succ_eq_map, List.map_cons, climbI_cons, List.map_map]
    simp only [Nat.add_zero, pow_zero, Nat.div_one, par_sibling]
    have := ih (l + 1) (c / 2)
    rw [Nat.div_div_eq_div_mul, ← pow_succ', show l + 1 + h = l + (h + 1) by omega] at this
    rw [← this]; congr 2; funext k
    simp only [Function.comp, Nat.div_div_eq_div_mul, ← pow_succ', Nat.succ_eq_add_one]; congr 1; omega
/-- The honest path of a leaf climbs to the root. -/
theorem climbI_siblings {h c : ℕ} (hc : c < 2 ^ h) :
    climbI par 0 c (leaf c) (siblingsI par leaf h c) = nodeI par leaf h 0 := by
  have := climbI_node par leaf h 0 c
  simpa only [Nat.zero_add, Nat.div_eq_of_lt hc, siblingsI_eq, nodeI_zero] using this
end Fixed

/-! ## Logs -/
@[simp] theorem Log.pure_fst (a : α) : (pure a : Log P α).1 = a := rfl
@[simp] theorem Log.pure_snd (a : α) : (pure a : Log P α).2 = [] := rfl
@[simp] theorem Log.bind_fst (u : Log P α) (f : α → Log P β) : (u >>= f).1 = (f u.1).1 := rfl
@[simp] theorem Log.bind_snd (u : Log P α) (f : α → Log P β) : (u >>= f).2 = u.2 ++ (f u.1).2 := rfl
@[simp] theorem Log.map_fst (u : Log P α) (f : α → β) : (f <$> u).1 = f u.1 := rfl
@[simp] theorem Log.map_snd (u : Log P α) (f : α → β) : (f <$> u).2 = u.2 := List.append_nil _
@[simp] theorem noted_fst (g : P → N) (x : P) : (noted g x).1 = g x := rfl
@[simp] theorem noted_snd (g : P → N) (x : P) : (noted g x).2 = [x] := rfl
instance : LawfulMonad (Log P) := LawfulMonad.mk' _
  (id_map := fun u => Prod.ext rfl (by simp)) (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun _ _ _ => Prod.ext rfl (by simp))

section Diff
variable [DecidableEq P] {g : P → N}
theorem lastDiff_mem {l l' : List P} {u : P × P} (h : lastDiff l l' = some u) : u.1 ≠ u.2 ∧ u ∈ l.zip l' := by
  induction l generalizing l' with
  | nil => simp [lastDiff] at h
  | cons a l ih =>
    cases l' with
    | nil => simp [lastDiff] at h
    | cons b l' =>
      rw [lastDiff, Option.or_eq_some_iff] at h
      rcases h with h | ⟨-, h⟩
      · exact ⟨(ih h).1, List.mem_cons_of_mem _ (ih h).2⟩
      · split at h
        · cases h
        · cases h; exact ⟨‹_›, List.mem_cons_self⟩
theorem lastDiff_self (l : List P) : lastDiff l l = none := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [lastDiff, ih]
theorem lastDiff_append {a a' : List P} (h : a.length = a'.length) (b b' : List P) :
    lastDiff (a ++ b) (a' ++ b') = (lastDiff b b').or (lastDiff a a') := by
  induction a generalizing a' with
  | nil => cases a' <;> simp_all [lastDiff]
  | cons x a ih =>
    cases a' with
    | nil => simp at h
    | cons y a' => simp only [List.cons_append, lastDiff, ih (by simpa using h), Option.or_assoc]
/-- Two runs meet. They hash equally many points, and if their results agree, then either the last pair of points that
differ is a collision, or none differ and E holds. -/
def Meet (g : P → N) (u v : Log P α) (E : Prop) : Prop := u.2.length = v.2.length ∧
  (u.1 = v.1 → (∃ w, lastDiff u.2 v.2 = some w ∧ Collides g w) ∨ (lastDiff u.2 v.2 = none ∧ E))
theorem Meet.pure (a b : α) : Meet g (pure a : Log P α) (pure b) (a = b) := ⟨rfl, fun h => .inr ⟨rfl, h⟩⟩
theorem Meet.noted (x y : P) : Meet g (noted g x) (noted g y) (x = y) := ⟨rfl, fun h => by
  by_cases e : x = y
  · exact .inr ⟨by simp [lastDiff, e], e⟩
  · exact .inl ⟨(x, y), by simp [lastDiff, e], e, h⟩⟩
theorem Meet.mono {u v : Log P α} {E E' : Prop} (h : Meet g u v E) (i : E → E') : Meet g u v E' :=
  ⟨h.1, fun e => (h.2 e).imp_right fun a => ⟨a.1, i a.2⟩⟩
theorem Meet.bind {u v : Log P α} {f f' : α → Log P β} {E E' : Prop} (h : Meet g u v E)
    (k : Meet g (f u.1) (f' v.1) (u.1 = v.1 ∧ E')) : Meet g (u >>= f) (v >>= f') (E ∧ E') := by
  refine ⟨by simp [h.1, k.1], fun e => ?_⟩
  simp only [Log.bind_snd, lastDiff_append h.1]
  rcases k.2 e with ⟨w, a, b⟩ | ⟨a, b, c⟩
  · exact .inl ⟨w, by simp [a], b⟩
  · rw [a, Option.none_or]; exact (h.2 b).imp_right fun x => ⟨x.1, x.2, c⟩
/-- Two walks of one length. -/
theorem Meet.walk {pt : ℕ → N → P} (hp : ∀ i x y, pt i x = pt i y → x = y) (j : ℕ) (x y : N) :
    Meet g (walk (fun i x => Hash.noted g (pt i x)) j x) (walk (fun i x => Hash.noted g (pt i x)) j y) (x = y) := by
  induction j generalizing x y with
  | zero => exact .pure x y
  | succ j ih =>
    exact (Meet.bind (E' := True) (.noted _ _) ((ih _ _).mono fun e => ⟨e, trivial⟩)).mono fun e => hp _ _ _ e.1
/-- Two paths of one length from one place. -/
theorem Meet.climb {pt : ℕ → ℕ → N → N → P} (hp : ∀ l i x y x' y', pt l i x y = pt l i x' y' → x = x' ∧ y = y')
    (l c : ℕ) (x y : N) {p p' : List N} (h : p.length = p'.length) :
    Meet g (climb (fun l i a b => Hash.noted g (pt l i a b)) l c x p)
      (climb (fun l i a b => Hash.noted g (pt l i a b)) l c y p') (x = y ∧ p = p') := by
  induction p generalizing l c x y p' with
  | nil => cases p' with
    | nil => exact (Meet.pure x y).mono fun e => ⟨e, rfl⟩
    | cons => simp at h
  | cons s p ih =>
    cases p' with
    | nil => simp at h
    | cons s' p' =>
      simp only [Hash.climb]
      split
      · exact (Meet.bind (.noted _ _) (ih _ _ _ _ (by simpa using h))).mono fun e =>
          ⟨(hp _ _ _ _ _ _ e.1).1, by rw [(hp _ _ _ _ _ _ e.1).2, e.2]⟩
      · exact (Meet.bind (.noted _ _) (ih _ _ _ _ (by simpa using h))).mono fun e =>
          ⟨(hp _ _ _ _ _ _ e.1).2, by rw [(hp _ _ _ _ _ _ e.1).1, e.2]⟩
/-- Runs that meet, with equal results and E false, name a collision among their points. -/
theorem Meet.collides {u v : Log P α} {E : Prop} (h : Meet g u v E) (e : u.1 = v.1) (n : ¬ E) :
    ∃ w, lastDiff u.2 v.2 = some w ∧ Collides g w ∧ w.1 ∈ u.2 ∧ w.2 ∈ v.2 := by
  rcases h.2 e with ⟨w, a, b⟩ | ⟨-, b⟩
  · exact ⟨w, a, b, List.of_mem_zip (lastDiff_mem a).2⟩
  · exact absurd b n
end Diff

/-! ## From one monad to another -/
/-- A relation between the computations of two monads that pure and bind keep. -/
structure Sim (M : Type → Type _) (M' : Type → Type _) [Monad M] [Monad M'] where
  rel : {α : Type} → M α → M' α → Prop
  pure : ∀ {α} (a : α), rel (pure a) (pure a)
  bind : ∀ {α β} {p : M α} {p' : M' α} {f : α → M β} {f' : α → M' β},
    rel p p' → (∀ a, rel (f a) (f' a)) → rel (p >>= f) (p' >>= f')
namespace Sim
variable {M : Type → Type _} {M' : Type → Type _} [Monad M] [Monad M'] (S : Sim M M')
theorem map [LawfulMonad M] [LawfulMonad M'] {p : M α} {p' : M' α} (f : α → β) (h : S.rel p p') :
    S.rel (f <$> p) (f <$> p') := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact S.bind h fun _ => S.pure _
theorem ite {c : Prop} [Decidable c] {p q : M α} {p' q' : M' α} (h : S.rel p p') (k : S.rel q q') :
    S.rel (if c then p else q) (if c then p' else q') := by split <;> assumption
theorem mapM [LawfulMonad M] [LawfulMonad M'] {f : α → M β} {f' : α → M' β} (h : ∀ a, S.rel (f a) (f' a))
    (l : List α) : S.rel (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => simpa using S.pure _
  | cons a l ih => simp only [List.mapM_cons]; exact S.bind (h a) fun _ => S.bind ih fun _ => S.pure _
theorem walk {s : ℕ → N → M N} {s' : ℕ → N → M' N} (h : ∀ i x, S.rel (s i x) (s' i x)) (j : ℕ) (x : N) :
    S.rel (walk s j x) (walk s' j x) := by
  induction j generalizing x with
  | zero => exact S.pure _
  | succ j ih => exact S.bind (h _ _) ih
variable {par : ℕ → ℕ → N → N → M N} {par' : ℕ → ℕ → N → N → M' N} (h : ∀ l i x y, S.rel (par l i x y) (par' l i x y))
  {leaf : ℕ → M N} {leaf' : ℕ → M' N} (k : ∀ i, S.rel (leaf i) (leaf' i))
include h
theorem climb (l c : ℕ) (x : N) (p : List N) : S.rel (climb par l c x p) (climb par' l c x p) := by
  induction p generalizing l c x with
  | nil => exact S.pure _
  | cons s p ih => exact S.bind (S.ite (h ..) (h ..)) fun _ => ih ..
include k
theorem node (l i : ℕ) : S.rel (node par leaf l i) (node par' leaf' l i) := by
  induction l generalizing i with
  | zero => exact k i
  | succ l ih => exact S.bind (ih _) fun _ => S.bind (ih _) fun _ => h ..
theorem siblings [LawfulMonad M] [LawfulMonad M'] (n c : ℕ) :
    S.rel (siblings par leaf n c) (siblings par' leaf' n c) := S.mapM (fun _ => S.node h k ..) _
end Sim
/-- A log holds the result at the fixed hash. -/
def Sim.value (P : Type) : Sim (Log P) Id :=
  { rel u a := u.1 = a, pure _ := rfl, bind := fun {_ _ p _ _ _} h k => by cases h; exact k p.1 }
end Vrf.Hash
