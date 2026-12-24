import Join.SlotOverFourNode
/-! Scalars and cells of the lists group and pair. -/
namespace LoggedLedger
def unS : Sc → Unit ⊕ (Fin 5 ⊕ Fin 40) ⊕ (Fin 3 ⊕ (Fin 37 × Fin 4) ⊕ Fin 37) ⊕ Fin 7
  | (some q, none) => .inr (.inl (.inr (.ofNat _ q)))
  | (some q, some s) => .inr (.inr (.inl (.inr (if s.1 = 76 then .inr (.ofNat _ q) else .inl (.ofNat _ q, .ofNat _ (s - 72))))))
  | (none, some s) => if s.1 = 79 then .inl () else .inr (if 80 ≤ s.1 then .inr (.inr (.ofNat _ (s - 80))) else if s.1 = 54 then
      .inr (.inl (.inl 0)) else if 77 ≤ s.1 then .inr (.inl (.inl (.ofNat _ (79 - s)))) else .inl (.inl (.ofNat _ (s + 1))))
  | _ => .inl ()
set_option synthInstance.maxSize 4000 in
def scP : Unit ⊕ (Fin 5 ⊕ Fin 40) ⊕ (Fin 3 ⊕ (Fin 37 × Fin 4) ⊕ Fin 37) ⊕ Fin 7 ↪ Sc where
  toFun := Sum.elim (fun _ => (none, some 79)) (Sum.elim (Sum.elim (fun i => (none, some (![64, 65, 66, 67, 63] i))) fun q => (some (q.castAdd 24), none))
    (Sum.elim (Sum.elim (fun i => (none, some (![54, 78, 77] i))) (Sum.elim (fun z => (some (z.1.castAdd 27), some (.ofNat _ (72 + z.2))))
      fun q => (some (q.castAdd 27), some 76))) fun k => (none, some (.ofNat _ (80 + k)))))
  inj' := Function.LeftInverse.injective (g := unS) (by unfold Function.LeftInverse; decide +kernel)
/-- Blocks of the strings of a group (child 0; columns of 8 blocks) and of an approval (child 1). -/
def nbP : ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, (0, i, 0) => [31, 76, 1, 1, 1, 383, 104].getD i 0
  | 0, (1, i, k) => if i < 7 ∧ k < 4 then (if i + k = 0 then 3 else 1) else 0
  | 0, (2, _, k) => if k = 0 then 8 else 1
  | 1, (0, i, 0) => [31, 45, 13].getD i 0
  | 1, (1, i, 0) => if i < 3 then 1 else 0
  | 1, (2, q, k) => if q < 37 ∧ k < 5 then (if k = 0 then 3 else 1) else 0
  | _, _ => 0
/-- Columns; then paths, tau_1, ms, rt, hints (1,431-1,435), sheaf, chain; paths, c_1, ms, rt, c_2, c_3. -/
def numP : ℕ → ℕ × ℕ × ℕ → ℕ → ℕ
  | 0, (0, i, _), b => [1400, 834, 910, 911, 912, 913, 1296].getD i 0 + b
  | 0, (1, i, k), b => if k = 0 then (if i = 0 then 831 + b else 1456 + i) else 1435 + 3 * i + k
  | 0, (_, q, k), b => if k = 0 then 8 * q + b else 430 + 10 * q + k
  | _, (0, i, _), b => [1670, 1612, 1657].getD i 0 + b
  | _, (1, i, _), _ => if i = 0 then 1611 else 1700 + i
  | _, (_, q, k), b => if k = 0 then 320 + 3 * q + b else 1462 + 4 * q + k
def unP (n : ℕ) : ℕ × (ℕ × ℕ × ℕ) × ℕ :=
  if n < 320 then (0, (2, n / 8, 0), n % 8) else if n < 431 then (1, (2, (n - 320) / 3, 0), (n - 320) % 3) else
  if n < 831 then (0, (2, (n - 431) / 10, (n - 431) % 10 + 1), 0) else if n < 834 then (0, (1, 0, 0), n - 831) else
  if n < 910 then (0, (0, 1, 0), n - 834) else if n < 913 then (0, (0, n - 908, 0), 0) else if n < 1296 then (0, (0, 5, 0), n - 913) else
  if n < 1400 then (0, (0, 6, 0), n - 1296) else if n < 1436 then (0, (0, 0, 0), n - 1400) else
  if n < 1457 then (0, (1, (n - 1436) / 3, (n - 1436) % 3 + 1), 0) else if n < 1463 then (0, (1, n - 1456, 0), 0) else
  if n < 1611 then (1, (2, (n - 1463) / 4, (n - 1463) % 4 + 1), 0) else if n < 1612 then (1, (1, 0, 0), 0) else
  if n < 1657 then (1, (0, 1, 0), n - 1612) else if n < 1670 then (1, (0, 2, 0), n - 1657) else
  if n < 1701 then (1, (0, 0, 0), n - 1670) else (1, (1, n - 1700, 0), 0)
def okP : Bool := (List.range 2).all fun j => (List.range 3).all fun a => (List.range 40).all fun i => (List.range 11).all fun k =>
  (List.range (nbP j (a, i, k))).all fun b => let n := numP j (a, i, k) b
    unP n == (j, (a, i, k), b) && (n.blt 1703 && (n.blt 1431 || Nat.blt 1435 n))
theorem numP_ok : ∀ j < 2, ∀ a < 3, ∀ i < 40, ∀ k < 11, ∀ b < nbP j (a, i, k), unP (numP j (a, i, k) b) = (j, (a, i, k), b) ∧
    numP j (a, i, k) b < 1703 ∧ (numP j (a, i, k) b < 1431 ∨ 1435 < numP j (a, i, k) b) := by
  simpa only [okP, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.blt_eq] using
    (by decide +kernel : okP = true)
/-- Column q, block b at (q, b); the approval's columns in the next three groups; the rest in the free cells, rising. -/
def cellP (n : ℕ) : ℕ × ℕ := if n < 320 then (n / 8, n % 8) else if n < 431 then ((n - 320) / 3, 8 + (n - 320) % 3) else
  if n < 623 then (40 + (n - 431) % 24, (n - 431) / 24) else if n < 704 then (37 + (n - 623) % 27, 8 + (n - 623) / 27) else (n % 64, n / 64)
theorem cellP_inj {a b} (x : a < 1984) (y : b < 1984) (e : NarrowNodeRig.cel (cellP a) = NarrowNodeRig.cel (cellP b)) : a = b := by
  have k : ∀ a < 1984, (cellP a).1 < 64 ∧ (cellP a).2 < 31 := fun a _ => by unfold cellP; split_ifs <;> dsimp only <;> omega
  replace e := NarrowNodeRig.cel_inj (k a x) (k b y) e
  unfold cellP at e; split_ifs at e <;> simp only [Prod.ext_iff] at e <;> omega
end LoggedLedger
