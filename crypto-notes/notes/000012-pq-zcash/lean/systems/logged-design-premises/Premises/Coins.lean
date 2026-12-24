import Ledger.PrunedForms
/-! Coins plus pool rise by at most the subsidy, from the rule on each block and the transparent rule. No hash is read. -/
namespace WitnessLedger.Par
variable {W : Type} {P : Par W}
/-- Coins held: id and value. -/
abbrev Coins (P : Par W) := List (P.Id × ℕ)
def Coins.sum (c : Coins P) : ℕ := (c.map (·.2)).sum
/-- One transparent part: it takes held coins at their values, each leaving the set, and makes outs. net is out less in. -/
structure Pays (c c' : Coins P) (net : ℤ) where
  (ins outs rest : Coins P)
  held : c.Perm (ins ++ rest)
  next : c'.Perm (rest ++ outs)
  exact : (outs.sum : ℤ) - ins.sum = net
theorem Pays.sum {c c' : Coins P} {net} (h : Pays c c' net) : (c'.sum : ℤ) = c.sum + net := by
  have a := (h.held.map (·.2)).sum_eq; have b := (h.next.map (·.2)).sum_eq; have := h.exact
  simp only [Coins.sum, List.map_append, List.sum_append] at *; omega
/-- The items of a block, in order: bundles (net = vbal) and, as a premise, other payments that pay out their fee less than they take. -/
inductive Items : Coins P → List P.Form → ℕ → Coins P → Prop
  | nil (c) : Items c [] 0 c
  | bundle {c c1 c2 f fs k} : Pays c c1 f.sd.vbal → Items c1 fs k c2 → Items c (f :: fs) k c2
  | bare {c c1 c2 fs k} (fee : ℕ) : Pays c c1 (-fee) → Items c1 fs k c2 → Items c fs (fee + k) c2
theorem Items.sum {c c' : Coins P} {fs k} (h : Items c fs k c') : (c'.sum : ℤ) + k = c.sum + (fs.map (·.sd.vbal)).sum := by
  induction h with
  | nil => simp
  | bundle p _ ih => have := p.sum; simp only [List.map_cons, List.sum_cons]; omega
  | bare _ p _ ih => have := p.sum; push_cast; omega
/-- Chains from the empty state: the block rule on each block. cb are the coinbase's clear outputs, n its mints, burnt any amount. -/
inductive Led (sub : ℕ → ℕ) : ℕ → List P.Mined → List P.Mint → Coins P → Prop
  | zero : Led sub 0 [] [] []
  | block {t ch ms c c1 c2 b k} (n : List (W × P.Hn × ℕ)) (cb : Coins P) (burnt : ℕ) : Led sub t ch ms c → Items c b k c1 → c2.Perm (c1 ++ cb) →
      cb.sum + (n.map (·.2.2)).sum + burnt ≤ sub t + (b.map (·.fee)).sum + k → Led sub (t + 1) (ch ++ block t b) (ms ++ minted t n) c2
theorem pool_block (t) (ch : List P.Mined) (ms b n) : pool (ch ++ block t b) (ms ++ minted t n) =
    pool ch ms + ((n.map (·.2.2)).sum : ℕ) - (b.map (·.sd.vbal)).sum - ((b.map (·.fee)).sum : ℕ) := by
  have a : (minted t n : List P.Mint).map (·.v) = n.map (·.2.2) := by
    rw [minted, List.map_map]; exact (List.map_map (g := fun z : W × P.Hn × ℕ => z.2.2) (f := Prod.fst)).symm.trans (by rw [List.zipIdx_map_fst])
  have e : ((block t b).map fun x : P.Mined => x.f.sd.vbal + (x.f.fee : ℤ)).sum = (b.map (·.sd.vbal)).sum + ((b.map (·.fee)).sum : ℕ) := by
    induction b with
    | nil => rfl
    | cons f b ih => simp only [block, List.map_cons, List.sum_cons] at ih ⊢; push_cast at ih ⊢; omega
  simp only [pool, List.map_append, List.sum_append, a, e]; push_cast; omega
/-- **One block.** -/
theorem block_le {c c1 c2 cb : Coins P} {b k burnt s} {n : List (W × P.Hn × ℕ)} (t ch ms) (i : Items c b k c1) (p : c2.Perm (c1 ++ cb))
    (v : cb.sum + (n.map (·.2.2)).sum + burnt ≤ s + (b.map (·.fee)).sum + k) :
    (c2.sum : ℤ) + pool (ch ++ block t b) (ms ++ minted t n) ≤ c.sum + pool ch ms + s := by
  have := i.sum; have := (p.map (·.2)).sum_eq
  rw [pool_block]
  simp only [Coins.sum, List.map_append, List.sum_append] at *; omega
/-- **Issuance.** -/
theorem Led.issued {sub} {c : Coins P} {t ch ms} (h : Led sub t ch ms c) :
    (c.sum : ℤ) + pool ch ms ≤ (∑ i ∈ Finset.range t, sub i : ℕ) := by
  induction h with
  | zero => simp [pool, Coins.sum]
  | block n cb burnt _ i p v ih =>
    have := i.sum; have := (p.map (·.2)).sum_eq
    rw [pool_block, Finset.sum_range_succ]
    simp only [Coins.sum, List.map_append, List.sum_append] at *; omega
/-- With Sup excluded: coins, live notes and mints in flight sum to at most what was issued. -/
theorem View.backed {V : View P} {sub} {c : Coins P} (h : Led sub V.len V.ch V.ms c) {cl} (nd : cl.Nodup)
    (lv : ∀ o ∈ cl, Live V.len V.ch V.ms o) (ns : ¬ V.Sup cl) : c.sum + (cl.map (·.v)).sum +
      ((V.ms.filter fun m => !decide (m.t + P.mat < V.len)).map (·.v)).sum ≤ ∑ i ∈ Finset.range V.len, sub i := by
  have a := h.issued
  have b := not_lt.mp fun x => ns ⟨nd, lv, x⟩
  have e := ((List.filter_append_perm (fun m : P.Mint => decide (m.t + P.mat < V.len)) V.ms).map (·.v)).sum_eq
  simp only [pool, List.map_append, List.sum_append] at a b e; omega
end WitnessLedger.Par
#print axioms WitnessLedger.Par.block_le
#print axioms WitnessLedger.Par.Led.issued
#print axioms WitnessLedger.Par.View.backed
