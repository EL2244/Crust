import Planted.KernelHash
import Validator.Spec
/-! Closed facts that need values of H, checked by the kernel. The command fast copies definitions, and all that they use, with the functions
of KernelHash in the place of H and of some list functions, and proves each copy equal. The tactic fast_decide rewrites by these equations and decides. -/
namespace ByteValidator.Kernel
/-- Chain.key, sorting by insertion. -/
def keyR (c : Cfg) (ch : Chain) (f j : Nat) : Str := le 32 ((0 :: ((ch.file c f).map val).insertionSort (· ≤ ·)).getD j (2 ^ 256 - 1))
theorem keyR_eq : @Chain.key = @keyR := by funext c ch f j; rw [Chain.key, keyR, ← List.mergeSort_eq_insertionSort]
/-- val, passing over a run of zero bytes with a count of the bits to shift by; HZ is HN with it. -/
noncomputable def valZ (s : Str) : Nat := s.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
  (fun b _ r z => (Nat.beq b.1 0).rec (Nat.shiftLeft (Nat.add b.1 (Nat.mul 256 (r 0))) z) (r (Nat.add z 8))) 0
theorem valZ_eq : @val = @valZ := funext fun s => by
  suffices ∀ z, val s <<< z = _ from this 0
  induction s with
  | nil => exact fun z => Nat.zero_shiftLeft z
  | cons b s i =>
    intro z; dsimp only; rw [← i, ← i, val]
    cases e : Nat.beq b.1 0; rfl
    show _ = val s <<< (z + 8)
    rw [Nat.eq_of_beq_eq_true e, Nat.shiftLeft_eq, Nat.shiftLeft_eq]; ring
noncomputable def HZ (s : Str) : Str := let n := lenR s; let k := n / 136 + 1
  leR 64 ((chainN k ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (valZ s + 31 * 256 ^ n + 2 ^ (1088 * k - 1))).out 0)
theorem HZ_eq : @H = @HZ := HN_eq.trans (funext fun s => by rw [HN, HZ, ← valR_eq, valZ_eq])
section
open Lean Meta Elab
def given : List (Name × Name × Name) := [(``H, ``HZ, ``HZ_eq), (``val, ``valZ, ``valZ_eq), (``le, ``leR, ``leR_eq), (``List.length, ``lenR, ``lenR_eq),
  (``List.instAppend, ``appR, ``appR_eq), (``List.replicate, ``repR, ``repR_eq), (``Chain.key, ``keyR, ``keyR_eq)]
/-- The copy of n and its equation. -/
def copyOf (n : Name) : CoreM (Option (Name × Name)) := do
  if let some z := given.lookup n then return z
  return if (← getEnv).contains (`Fast ++ n) then some (`Fast ++ n, `Same ++ n) else none
/-- e with copies, wherever the result has a type, and the proof that it is equal. -/
def swap (e : Expr) : MetaM (Expr × Expr) := do
  let mut r := (e, ← mkEqRefl e)
  for n in e.getUsedConstants do
    let some (a, b) ← copyOf n | continue
    let some c := r.1.find? (·.isConstOf n) | continue
    let f := mkLambda `x .default (← inferType c) ((← withLocalDeclD `x (← inferType c) fun x =>
      return (r.1.replace fun y => if y == c then some x else none).abstract #[x]))
    if ← isTypeCorrect f then r := (f.beta #[.const a c.constLevels!], ← mkEqTrans r.2 (← mkCongrArg f (.const b c.constLevels!)))
  return r
partial def copy (n : Name) : MetaM Unit := do
  let .defnInfo d ← getConstInfo n | return
  if (← copyOf n).isSome || !(`ByteValidator).isPrefixOf n || (← isProp d.type) then return
  d.value.getUsedConstants.forM copy
  let (v, p) ← swap d.value
  if v == d.value then return
  let us := d.levelParams.map .param
  addDecl (.defnDecl {d with name := `Fast ++ n, value := v, all := [`Fast ++ n]})
  addDecl (.thmDecl {name := `Same ++ n, levelParams := d.levelParams, type := ← mkEq (.const n us) (.const (`Fast ++ n) us), value := p})
elab "fast" ns:ident* : command => Command.liftTermElabM do for n in ns do copy (← realizeGlobalConstNoOverloadWithInfo n)
elab "fast_decide" : tactic => do
  Tactic.liftMetaTactic1 fun g => do let (t, p) ← swap (← instantiateMVars (← g.getType)); g.replaceTargetEq t p
  Tactic.evalTactic (← `(tactic| decide +kernel))
end
noncomputable section
/-- Entries with one first number have one second number: split by bits until all second numbers agree. -/
def same (l : List (Nat × Nat)) : Bool := l.all fun p => l.head?.all fun q => Nat.beq p.2 q.2
def sep (k : Nat) : List (Nat × Nat) → Bool :=
  k.rec same fun k r l => same l || (r (l.filter (·.1.testBit k)) && r (l.filter (!·.1.testBit k)))
theorem same_ok {l} (h : same l = true) {p q} (a : p ∈ l) (b : q ∈ l) : p.2 = q.2 := by
  cases l with
  | nil => cases a
  | cons x l => exact (Nat.eq_of_beq_eq_true (List.all_eq_true.1 h p a)).trans (Nat.eq_of_beq_eq_true (List.all_eq_true.1 h q b)).symm
theorem sep_ok : ∀ k {l}, sep k l = true → ∀ {p q}, p ∈ l → q ∈ l → p.1 = q.1 → p.2 = q.2
  | 0, _, h, _, _, a, b, _ => same_ok h a b
  | k + 1, l, h, p, q, a, b, e => by
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact same_ok h a b
    · obtain ⟨u, v⟩ := Bool.and_eq_true_iff.1 h
      cases t : p.1.testBit k
      · exact sep_ok k v (List.mem_filter.2 ⟨a, by simp [t]⟩) (List.mem_filter.2 ⟨b, by simp [← e, t]⟩) e
      · exact sep_ok k u (List.mem_filter.2 ⟨a, t⟩) (List.mem_filter.2 ⟨b, e ▸ t⟩) e
/-- The name made of the digest n, as a number. -/
def nm (n : Nat) : Nat := let k := n % 2 ^ 256 / 2; 2 * k + 1 - k % 2
theorem nm_eq (n) : val (nmf (le 64 n)) = nm n := by
  have : n % 256 ^ 64 % 256 ^ 32 = n % 2 ^ 256 := Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by decide))
  rw [nmf, val_le, val_take, val_le, this, nm]
  exact Nat.mod_eq_of_lt (by have := Nat.mod_lt n (Nat.two_pow_pos 256); show _ < 2 ^ 256; omega)
/-- The strings l and the 2,048 strings under the names of a note have different digests on 255 bits. -/
def spread (l : List Str) (k w : Str) : Bool := let z := twice 10 k w
  k.length ≤ 64 && w.length ≤ 64 && sep 256 (l.map (fun s => (val (nmf (H s)), 2 * val (s ++ [1]))) ++
    (List.range 1024).flatMap fun f => [(nm (z.1.out f), 4 * f + 1), (nm (z.2.out f), 4 * f + 3)])
theorem code_inj {s t : Str} (e : val (s ++ [1]) = val (t ++ [1])) : s = t := by
  have a : ∀ s : Str, 256 ^ s.length ≤ val (s ++ [1]) ∧ val (s ++ [1]) < 256 ^ (s.length + 1) := fun s =>
    ⟨by rw [val_append]; exact (Nat.le_add_left ..).trans' (Nat.le_mul_of_pos_right _ (by decide)), (val_lt _).trans_eq (by simp)⟩
  have b : ∀ {s t : Str}, val (s ++ [1]) = val (t ++ [1]) → s.length ≤ t.length := fun {s t} e =>
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 256)).1 ((a s).1.trans_lt (e ▸ (a t).2)))
  exact List.append_cancel_right (val_inj (by simp [(b e).antisymm (b e.symm)]) e)
theorem nodup_dups : ∀ l : List Str, l.eraseDups.Nodup
  | [] => .nil
  | a :: l => by
    have := List.length_filter_le (fun b => !b == a) l
    rw [List.eraseDups_cons]
    exact List.nodup_cons.2 ⟨fun m => by simpa using (List.mem_filter.1 (List.mem_eraseDups.1 m)).2, nodup_dups _⟩
  termination_by l => l.length
theorem spread_ok {l₀ l : List Str} {k w : Str} (h : spread l₀ k w = true)
    (m : ∀ s ∈ l, s ∈ l₀ ∨ ∃ f < 1024, s = two 10 f k w ∨ s = two 12 0 (H (two 10 f k w)) []) : (l.eraseDups.map fun s => val (nmf (H s))).Nodup := by
  simp only [spread, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hk, hw⟩, h⟩ := h
  generalize e : _ ++ List.flatMap _ _ = P at h
  have c : ∀ s ∈ l, ∃ c, (val (nmf (H s)), c) ∈ P ∧ (c = 2 * val (s ++ [1]) ∨ ∃ f, c = 4 * f + 1 ∧ s = two 10 f k w ∨
      c = 4 * f + 3 ∧ s = two 12 0 (H (two 10 f k w)) []) := fun s x => by
    subst e
    rcases m s x with x | ⟨f, g, x⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem (f := fun s => (val (nmf (H s)), 2 * val (s ++ [1]))) x), .inl rfl⟩
    · have e := twice_eq 10 hk hw g
      rcases x with rfl | rfl
      · exact ⟨_, List.mem_append_right _ (List.mem_flatMap.2 ⟨f, List.mem_range.2 g, by rw [← nm_eq, ← e.1]; exact .head _⟩), .inr ⟨f, .inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_flatMap.2 ⟨f, List.mem_range.2 g, by
          rw [← nm_eq (L.out f (twice 10 k w).2), ← e.2]; exact .tail _ (.head _)⟩), .inr ⟨f, .inr ⟨rfl, rfl⟩⟩⟩
  refine List.Nodup.map_on (fun s x t y e => ?_) (nodup_dups _)
  obtain ⟨a, a1, a2⟩ := c s (List.mem_eraseDups.1 x); obtain ⟨b, b1, b2⟩ := c t (List.mem_eraseDups.1 y)
  obtain rfl : a = b := sep_ok _ h a1 b1 e
  rcases a2 with u | ⟨f, ⟨u, rfl⟩ | ⟨u, rfl⟩⟩ <;> rcases b2 with v | ⟨g, ⟨v, rfl⟩ | ⟨v, rfl⟩⟩ <;>
    first | exact code_inj (by omega) | (obtain rfl : f = g := by omega); first | rfl | omega | omega
/-- The strings l have different digests on 255 bits. -/
def parted (l : List Str) : Bool := sep 256 (l.map fun s => (val (nmf (H s)), val (s ++ [1])))
theorem parted_ok {l} (h : parted l = true) : (l.eraseDups.map fun s => val (nmf (H s))).Nodup :=
  have m := fun s x => List.mem_map_of_mem (f := fun s => (val (nmf (H s)), val (s ++ [1]))) (a := s) (List.mem_eraseDups.1 x)
  .map_on (fun s x t y e => code_inj (sep_ok _ h (m s x) (m t y) e)) (nodup_dups _)
/-- In no era do the names under k, w (tag 10) and under s (tag 11) agree. -/
def unlike (k w s : Str) : Bool := let a := (twice 10 k w).2; let b := (twice 11 s []).2
  k.length ≤ 64 && w.length ≤ 64 && s.length ≤ 64 && (List.range 1024).all fun f => !Nat.beq (nm (a.out f)) (nm (b.out f))
theorem unlike_ok {k w s} (h : unlike k w s = true) : ∀ f < 1024, name (H (two 10 f k w)) ≠ name (H (two 11 f s [])) := fun f l e => by
  simp only [unlike, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hk, hw⟩, hs⟩, h⟩ := h
  have := h f l
  rw [← nm_eq, ← nm_eq, ← (twice_eq 10 hk hw l).2, ← (twice_eq 11 hs (Nat.zero_le _) l).2] at this
  simp only [name, two] at e
  rw [e, Nat.beq_refl] at this; cases this
end
/-- The zero state alone spells no string: the one call that passes through it does not start a sponge. -/
theorem zero_call : ∃ a : St, mid a 3 = .replicate 25 0 ∧ a[17]! ≠ 0 := ⟨#v[0x96000c9d13b6aa74, 0xe7c4a1666f8fa544, 0xaa608fef64b54b78, 0x37698edc61f066b2, 0x4a506754e66cc15d, 0xa1f4170d40961ba7, 0x1503f86c5ec7d7e5,
    0xcecbbfe33fec521c, 0xb7d76fd6f3aa0904, 0x3992d9c0e69029cb, 0x6adac18e8a5581db, 0x5d98c6db065ba967, 0xf68289215e3a7ed0, 0x40f2c38f67f8f793,
    0x246105a9b4041648, 0xe256038bc0053bec, 0x728dcae74ea11c8c, 0x17ffaa63bc48a7b1, 0x4baa10be3c7f3854, 0xfd57fa7e02b10c44, 0x447c45ef0cbc6b96,
    0x1a2281bcac834de7, 0x3c0b70fd7c40a221, 0x3b26edaae6f473d0, 0xe1051f623b2f7abc], by rw [Fast.mid_fast]; decide +kernel⟩
end ByteValidator.Kernel
