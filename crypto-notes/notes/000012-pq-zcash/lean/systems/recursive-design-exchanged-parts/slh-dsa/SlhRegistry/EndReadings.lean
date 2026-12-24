import SlhRegistry.RegistryEnd
/-! Readings of the end (forge_dev), and what it does not give for free. -/
namespace CompiledCircuits.SlhRegistry
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.RecursiveRows.RecursiveSoundness.RowPred CompiledCircuits.Cfg
variable {c0 : CompiledCircuits.Cfg} {b : ℕ → ByteArray} {d : AdP} {A : List (ℕ × Asg)} {p : Quo W4} {y : W4}
theorem out_of {Q} (h : MetL p Q) {c : List ℕ} (l : c.length < max 1 p.t.toNat) : ∃ i ∉ c, ∃ k, p.ks[i]? = some k ∧ Q k := by
  obtain ⟨s, n, e, t, f⟩ := h
  have : 0 < s.length := length_pos_iff.2 e
  by_contra g; have := (subperm_of_subset n fun i m => Classical.byContradiction fun j => g ⟨i, j, f i m⟩ : s <+~ c).length_le; omega
attribute [local irreducible] SlhRows.verify sigU bitW
/-- THEFT IS A FORGERY, on the devices of the end. A spend of an honest note in a block whose row is of the SLH-DSA registry, with fewer than max(1, t) places outside the seeds Sd: a listed table gives a string that slh_verify accepts under the key of such a seed's leaf,
    on a message that a device with that key released for this header, account and note, or that no device with that key released. -/
theorem forge_dev {P Hs a J ch N Rd} {cs : ℕ → CompiledCircuits.Cfg} {c : List ℕ} {I : Inst} {L : List (DevicePress.Rel Rd)} {Q : List (ℕ × Pack W4 × LedgerRules.Bytes)} {W : _ → List (ℕ × Asg)} {z : ℕ → Cfg.Rg} {S f} {KL : ℕ → W4 → W4 × W4} {Sd : List W4}
    (h : OwnL I.o P Hs a (fun t ws u => ∃ y ∈ Q, y.1 = t ∧ (z t).Fills (cs t) I (W y) ws u) J ch N L) {x l r n g} (mx : x ∈ N) (lf : x.1.2.cm I.o ∈ leafs I.o ch) (sf : l :: r <:+ ch) (mn : n ∈ l.1.flatten) (mg : g ∈ n.1.pairs) (ht : x.1.hit I.o P Hs J g = true)
    (st : z r.length = .inr (S, f)) (lc : c.length < max 1 x.2.t.toNat) (en : ∀ i ∉ c, ∀ k, x.2.ks[i]? = some k → ∃ s ∈ Sd, k = KL 1 s) :
    ∃ lo hi, let y := msgOf (val I.o) P (n.1.m I.o P) lo hi; ∃ s ∈ Sd, let pk := (KL 1 s).1; let me := fun π : DevicePress.Rel Rd => (KL 1 (π.c.seed I.o π.sd)).1 = pk ∧ y ∈ π.r.1.2.1.map (·.2)
      (KL 1 s ∈ x.2.ks ∧ ∃ q ∈ Q, q.1 = r.length ∧ ∃ w, (14, w) ∈ W q ∧ SlhRows.verify (bitW y) (@sigU S (cs r.length) f.b f.d w) SlhRows.ctx0 (bitW pk) = true) ∧
      ((∃ π ∈ L, me π ∧ π.F.q.hd = n.1.toHd ∧ π.c.avk I.o a π.sd = x.1.1.au ∧ x.1.2 ∈ π.F.q.acts true) ∨ ∀ π ∈ L, ¬ me π) := by
  obtain ⟨lo, hi, m, o⟩ := h x mx lf l r sf n mn g mg ht
  obtain ⟨i, j, k, p, t, m1, m2, v⟩ := out_of m lc; rw [st] at v; obtain ⟨w, _, m, e, v⟩ := v; obtain rfl := Option.some.inj e; obtain ⟨s, ms, rfl⟩ := en i j k p
  exact ⟨lo, hi, s, ms, ⟨mem_of_getElem? p, t, m1, m2, w, m, v⟩, Classical.or_iff_not_imp_left.2 fun j π i y => j ⟨π, i, y, (o π i y.2).1⟩⟩
variable [Shp]
theorem no_table {ws} (h : ∀ w, (14, w) ∉ A) : ¬ Stock c0 b d A ws y := fun ⟨w, _, m, _⟩ => h w m
theorem no_pass {k r} (h : ∀ w, (14, w) ∈ A → SlhRows.verify (bitW y) (sigU c0 b d w) SlhRows.ctx0 (bitW k) = false) : ¬ Stock c0 b d A [k, r] y := fun ⟨w, _, u, e, v⟩ => by cases e; exact Bool.false_ne_true ((h w u).symm.trans v)
/-- LIMIT: one table fills every place that shows the same key -/
theorem twice {k r r' hv} (h : Stock c0 b d A [k, r] y) : MetL ⟨2, [(k, r), (k, r')], hv⟩ fun k => Stock c0 b d A [k.1, k.2] y :=
  ⟨[0, 1], by decide, nofun, .refl, forall_mem_cons.2 ⟨⟨_, rfl, h⟩, forall_mem_singleton.2 ⟨_, rfl, h⟩⟩⟩
#print axioms forge_dev
end CompiledCircuits.SlhRegistry
