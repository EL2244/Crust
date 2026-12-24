import Vrf.Vole.AesHide.Proof.Quantum.Api
import Vrf.Vole.Proof.CompleteRun
/-! # The calls of the prover -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Finset Function Moves Fintype
attribute [local irreducible] List.finRange
variable {P : Params}

/-- The number of the digest that a call returns. -/
def linkOf : Z P → Option (Fin 5)
  | .inl (.salt _) => some 0 | .inl (.coins ..) => some 1 | .inl (.first ..) => some 2 | .inl (.second ..) => some 3
  | .inl (.third ..) => some 4 | _ => none
theorem cost_search {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z β : Type} {V : Z → Type} (O : Ops R Z V) {o : Z → Bool} {a b : ℕ} (h)
    {rv : S.Chal → Prog Z V β} {f : β → O.T.Open} (hl : ∀ i, Cost o (O.C.last h i) a) (hr : ∀ c, Cost o (rv c) b) (l) :
    Cost o (O.search h (fun c => (fun x => some (f x)) <$> rv c) l) (l.length * a + b) := by
  induction l with
  | nil => exact .pure _ _
  | cons i l ih =>
    refine .mono (a := a + (l.length * a + b)) (.bind (hl i) fun x => ?_) (by simp [Nat.succ_mul]; omega)
    cases x with
    | none => exact ih
    | some c =>
      refine .ite ih ?_
      beta_reduce
      rw [map_eq_pure_bind, LawfulMonad.bind_assoc]
      exact .mono (a := b + 0) (.bind (hr c) fun x => by rw [pure_bind]; exact .pure _ _) (by omega)
variable {o : Z P → Bool} {a : ℕ} (ha : ∀ z, linkOf z = none → (o z).toNat ≤ a)
include ha
namespace Own
theorem hi (k x) : Cost o (aes256 k x) a := .call _ (ha _ rfl)
theorem under (σ k x) : Cost o (under σ k x) (2 * a) :=
  .mono (a := a + a) (.bind (hi ha σ k) fun _ => .call _ (ha _ rfl)) (by omega)
theorem node (σ i n j s) : Cost o (node P σ i n j s) (2 * a) := (under ha ..).map
theorem grow (σ i x δ) : ∀ n, Cost o (growTree (Cipher.node P σ i) x δ n) (2 ^ (n + 1) * (2 * a))
  | 0 => .pure _ _
  | n + 1 => by
    refine .mono (a := 2 ^ (n + 1) * (2 * a) + card (Idx n) * (2 * a)) ?_ (le_of_eq (by rw [card_Idx]; ring))
    exact .bind (grow σ i x δ n) fun _ => Cost.last (Cost.all fun _ => .ite (.pure _ _) (node ha ..))
theorem reveal (σ i x δ) : ∀ n j, Cost o (revealTree (Cipher.node P σ i) x δ n j) (2 ^ (n + 1) * (2 * a))
  | 0, _ => .pure _ _
  | n + 1, _ => by
    refine .mono (a := 2 ^ (n + 1) * (2 * a) + 2 * a) (.bind (reveal σ i x δ n _) fun _ => .last (node ha ..)) ?_
    have : 2 * a ≤ 2 ^ (n + 1) * (2 * a) := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ _ (n + 1)]; nlinarith
theorem trees {β : Fin P.G.τ → Type} {f : (i : Fin P.G.τ) → Prog (Z P) (V P) (β i)} (h : ∀ i, Cost o (f i) (2 ^ (P.G.n i + 1) * (2 * a))) :
    Cost o (allD f) (nodeCalls P * a) :=
  (Cost.allD h).mono (by rw [nodeCalls, sum_mul]; exact le_of_eq (sum_congr rfl fun i _ => by ring))
theorem leaf (σ i j s) : Cost o (leaf P σ i j s) ((blocks P i + 1) * (2 * a)) := by
  refine .mono (a := 2 * a + card (Fin (blocks P i)) * (2 * a)) ?_ (le_of_eq (by rw [Fintype.card_fin]; ring))
  exact .bind (under ha ..) fun _ => .last (.all fun _ => under ha ..)
theorem label (σ f e l) : Cost o ((ops P).hash σ f e l) (4 * a) :=
  .mono (a := 2 * a + 2 * a) (.bind (under ha ..) fun _ => .last (under ha ..)) (by omega)
theorem commit (w σ k) : Cost o ((ops P).commit w σ k) ((nodeCalls P + leafCalls P + 8 * card P.G.E) * a) := by
  refine .mono (a := nodeCalls P * a + (leafCalls P * a + (card P.G.E * (4 * a) + card P.G.E * (4 * a)))) ?_ (le_of_eq (by ring))
  refine .bind (trees ha fun i => grow ha ..) fun _ => .bind ((Cost.allD fun x => leaf ha ..).mono ?_) fun _ =>
    .bind (.all fun _ => label ha ..) fun _ => .last (.all fun _ => label ha ..)
  rw [leafCalls, sum_mul, Fintype.sum_sigma]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  simp only [sum_const, card_univ, card_Idx, smul_eq_mul]; ring
theorem lanes (f : Fin 8 → P.Lane) : Cost o (all fun r => hash (.lane (f r))) (8 * a) :=
  (Cost.all fun r => Cost.call (a := a) (.inl (.lane (f r))) (ha _ rfl)).mono (by rw [Fintype.card_fin])
theorem one (h) : Cost o ((chain P).one h) (4 * (128 + P.tl + P.dm + P.nq) * a) := by
  have : card P.R.NQ = P.nq := Fintype.card_fin _
  refine .mono (a := card (Fin 4 × P.R.Col) * a) (.map (.all fun _ => hi ha ..)) ?_
  simp; exact Nat.mul_le_mul_right _ (by omega)
theorem chi (h) : Cost o ((chain P).chi h) (P.nh * a) :=
  (Cost.all fun _ => (hi ha ..).map).mono (by rw [show card P.R.NH = P.nh from Fintype.card_fin _])
theorem last (h i) : Cost o ((chain P).last h i) (2 * a) :=
  .mono (a := a + a) (.bind (hi ha ..) fun _ => .ite (Cost.map (.call _ (ha _ rfl))) (.pure _ _)) (by omega)
theorem search (h σ x δ) : Cost o ((ops P).search h ((ops P).T.reveal σ x δ) (List.finRange _)) ((2 ^ 33 + nodeCalls P) * a) :=
  (cost_search (ops P) h (last ha h) (fun _ => trees ha fun _ => reveal ha ..) _).mono (by
    rw [List.length_finRange]; exact le_of_eq (by show 2 ^ 32 * _ + _ = _; ring))
end Own
omit ha
/-- The blocks of the coins under their key. -/
def spent (k : Dg) : Prog (Z P) (V P) ((Fin P.G.τ → Blk) × (P.S.Mask → Bits P.S.Spare)) := do
  let a ← all fun i : Fin P.G.τ => aes256 k i
  let u ← all fun m : P.S.Mask => aes256 k (20 + mno P m)
  pure (a, fun m x => u m (P.sno x))
include ha in
theorem Own.spent (k) : Cost o (spent (P := P) k) (card (Coin P) * a) :=
  .mono (.bind (.all fun _ => Own.hi ha ..) fun _ => .last (.all fun _ => Own.hi ha ..)) (by simp [add_mul])
theorem cost_prove (ok : P.Ok) (s : P.St) (w) : Cost Qrom.all ((ops P).prove (say s) w) (2 ^ 33 + 148 + 2 * nvHide P) := by
  have ha : ∀ z : Z P, linkOf z = none → (Qrom.all z).toNat ≤ 1 := fun _ _ => le_rfl
  have := card_Coin ok
  rw [Ops.prove_eq]
  refine .mono (.bind (.pure _ 0) fun _ => .bind (cost_hash _) fun _ => .bind (.bind (cost_hash _) fun k => Own.spent ha k) fun _ =>
    .bind (.bind (Own.commit ha ..) fun _ => .last (.bind (.bind (Own.lanes ha _) fun _ => cost_hash _) fun _ =>
      .bind (Own.one ha _) fun _ => .bind (cost_hash _) fun _ => .bind (.pure _ 0) fun _ => .bind (Own.chi ha _) fun _ =>
      .last (cost_hash _))) fun _ => (Own.search ha ..).map) ?_
  rw [nvHide, ← tree_calls]; omega
/-- The counter and the challenge of the plan under h cost two reads for each counter. -/
theorem narrow_found (h : Dg) : Narrow tab (2 ^ 33) fun u : Ω P => (faker P).found (planOf h u) :=
  ((Narrow.pi fun i : Fin (2 ^ 32) => (narrow_hi h (num i.val)).prod (narrow_hash (.delta h i))).map fun v =>
    ((List.finRange (2 ^ 32)).find? fun i => decide (low (v i).1 < P.thr ∧ (v i).2 ≠ 0)).map fun i => (i, (v i).2)).mono
    (by rw [Fintype.card_fin]; norm_num)
/-- All of a simulated proof but its plan. -/
theorem narrow_made (y) (s : P.St) (w x i c) : Narrow tab (2 * nvHide P) fun u => made (cover y u) s w x i c :=
  ((Narrow.prog (cost_rest_any s w x i c)).through (narrow_cover y)).congr fun _ => val_rest ..
end Vrf.Vole.Cipher
