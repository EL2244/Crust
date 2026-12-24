import Plants.CipherCounting
/-! What FAILS MainClaim, for every validator. -/
open Classical
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
namespace ReadStatement.Planted
attribute [local irreducible] real dk keyOf lits
/-- ANY V: an item taken whatever cipher and key has no tree, and its relation is true. So a verifier or fold check that waives fails Step. -/
theorem free_item {V fl y z} (s : Step V) (w : Few V) (h : ∀ f κ, V.acc f κ fl y = some z) : z.ds = [] ∧ V.sat fl.tail ⟨y, z.kind, []⟩ := by_contra fun n => by
  let u : Call := ⟨0, 0, 0, z.ds.headD 0, 0⟩
  refine step_bite (.ask u fun _ => .done (fl, fun _ => .done ())) (rare u (lo u.p)) (fun x => or_iff_not_imp_left.2 fun g => ⟨_, rfl, fun a => ?_⟩) s
  obtain ⟨v, r, t⟩ := a y z ⟨fun _ _ => h _ _, fun d m => ⟨u, .inl (.inl rfl), by simp [u, List.headD_eq_head?_getD, Option.mem_def.1 m]⟩⟩
  cases e : z.ds with
  | nil => rw [e] at r; cases r; exact n ⟨e, t⟩
  | cons d l =>
    rw [e] at r
    obtain ⟨_, _, -, ⟨l, c, -⟩, -⟩ := r
    have : ∃ v ∈ ((insert u ∅ ∪ ∅ : Set Call)), (cmp (x.1 ·) v).1 = d := by
      have := (w z.kind 0).1.2.2.2
      generalize (V.code z.kind 0).route _ = q at c this
      cases c with
      | nil => exact (this rfl).elim
      | @cons a _ _ _ c => cases a with
        | nil => exact ⟨_, c⟩
        | cons => exact let ⟨v, m, k, _⟩ := c; ⟨v, m, k⟩
    obtain ⟨v, m, k⟩ := this
    obtain rfl : v = u := by simpa using m
    exact g (by rw [k]; simp [u, e])
/-- ANY V: a false fold taken when an answer equals a word that files can hold fails Step. -/
theorem file_guard {V : Validator} (u : Call) (fl : Blk → List ByteArray) (y : Blk → Item) (i)
    (h : ∀ f κ, V.acc f κ (fl (f u)) (y (f u)) = some ⟨i, [], []⟩) (n : ∀ b, ¬ V.sat (fl b).tail ⟨y b, i, []⟩) : ¬ Step V :=
  step_bite (.ask u fun b => .done (fl b, fun _ => .done ())) (rare u (0, 0)) fun x => .inr ⟨_, rfl, fun a => by
    obtain ⟨_, rfl, t⟩ := a (y (cmp (x.1 ·) u)) ⟨i, [], []⟩ ⟨fun g e => by rw [← e (.inl (.inl rfl))]; exact h _ _, nofun⟩
    exact n _ t⟩
/-- A signature is not free: some call of the tables gives the key. -/
theorem last (f g) : ∀ j n a k l, ∃ u, (chunk f g 10 0 j n a k l).2 = (f u).1
  | 0, _, _, _, _ => ⟨_, rfl⟩
  | j + 1, _, _, _, _ => last f g j _ _ _ _
theorem sig_costs {T : Set Call} {c k m g} (h : On real T (verify c · k m g)) : ∃ u ∈ T, (real u).1 = k := by
  obtain ⟨k', n⟩ := exists_ne k
  have := h (fun u => if u ∈ T then real u else (k', 0)) fun _ m => if_pos m
  generalize e : (fun u => if u ∈ T then real u else (k', 0)) = f at this
  have a : ∀ (b : Bool) j n a q l, (b && decide ((chunk f 0 10 0 j n a q l).2 = k)) = true → ∃ u, (f u).1 = k := fun b j n a q l h =>
    let ⟨u, e⟩ := last f 0 j n a q l; ⟨u, e ▸ of_decide_eq_true (Bool.and_eq_true_iff.1 h).2⟩
  obtain ⟨u, x⟩ := a _ _ _ _ _ _ this
  subst e; simp only at x; split at x
  exacts [⟨u, by assumption, x⟩, (n x).elim]
/-- The empty list does not serve an accepted proof. -/
theorem nil_fails {V C fl y z l} (a : Acc V real C (keyOf fl) (lits :: fl) y z) (t : z.ds ≠ []) : ¬ Owed V C fl (y :: l) [] := fun o => by
  have := o y (.head _) z a; rw [if_neg t] at this; exact let ⟨_, m, _⟩ := this; nomatch m
instance (V : Validator) (fl e) : Decidable (V.sat fl e) := List.decidableBAll ..
/-! Chains. -/
def le : ℕ → ℕ → Str | 0, _ => [] | k + 1, n => .ofNat n :: le k (n / 256)
def bod (A g0 g1 : W) (fee : ℕ) (cf : W) : Str := le 2 1 ++ le 13 0 ++ A.bytes ++ le 5 0 ++ g0.bytes ++ g1.bytes ++ le 8 fee ++ cf.bytes
def blk (l : List Str) (ms : List (W × W × ℕ)) (pf : Str := []) : List Str := [[], [], le 2 1 ++ le 4 l.length ++ l.flatten ++ le 5 1 ++ le 4 0 ++ le 4 ms.length ++
  ms.flatMap (fun m => m.1.bytes ++ m.2.1.bytes ++ le 8 m.2.2), pf]
/-- A fee of 1 leaves the empty pool. -/
def bA (pf : Str) := [blk [bod 0 (num 1) (num 2) 1 (num 3)] [] pf]
def N0 : Claims := ⟨[], [], [], []⟩
theorem supA {pf c ch} (m : ch ∈ parse (bA pf)) : ch.Sup c [] := by
  have : (parse (bA [])).map (·.pool) = some (-1) := by decide +kernel
  rw [show parse (bA []) = some ch from m] at this
  exact ⟨.nil, nofun, (Option.some.inj this).trans_lt (by decide)⟩
/-- ANY V that takes all items, lists no call and takes bA fails. -/
theorem accept_all {V : Validator} {z : Item → Shown} (h : ∀ f κ fl y, V.acc f κ fl y = some (z y)) {c fl ad pf s} (r : V.run c fl ad (bA pf) = some (s, [], [])) : ¬ MainClaim V :=
  fun ⟨_, _, _, w, t, e⟩ => by
    obtain ⟨-, ch, m, e⟩ := e c fl ad _ _ r
    rcases e [] N0 ⟨nofun, nofun, nofun, nofun⟩ trivial (fun y _ x a => by
      obtain rfl := Option.some.inj ((h ..).symm.trans (a.1 real fun _ _ => rfl))
      have := free_item t w fun f κ => h f κ (lits :: fl) y
      rw [if_pos this.1]; exact this.2) (.inl (supA m)) with ⟨x | x, p, -⟩ | ⟨_, ⟨⟩, -⟩
    · cases p <;> contradiction
    · exact nomatch p.1
theorem premises : ∃ fl, Cut fl := ⟨(40 :: .replicate 200 65 ++ 64 :: (List.replicate 16 [40, 65]).flatten).map fun n => ⟨.replicate n 0⟩, by decide +kernel⟩
#print axioms free_item
#print axioms file_guard
#print axioms sig_costs
#print axioms accept_all
#print axioms premises
end ReadStatement.Planted
