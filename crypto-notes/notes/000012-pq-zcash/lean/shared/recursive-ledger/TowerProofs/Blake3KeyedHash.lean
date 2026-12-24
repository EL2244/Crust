import TowerProofs.Blake3Cipher
namespace TowerProofs
namespace BlakeCipher
open TowerField Rows
variable (π : Par)
/-! BLAKE3's keyed hash on at most 128 words (one chunk), the ledger's hash -/
def blk (cv : D) (len fl : ℕ) (m : List K) : In :=
  ⟨cv, ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, 0, .ofNat 64 (len + 2 ^ 32 * fl)⟩, .of (m.getD · 0) 0, .of (m.getD · 0) 4⟩
/-- n full blocks, then the last one, of nb bytes; flags KEYED 16, START 1, END 2, ROOT 8. The answer is the last input. -/
def khIn (nb : ℕ) : ℕ → Bool → D → List K → OP In Out In
  | 0, f, cv, m => .ret (blk cv nb (26 + f.toNat) m)
  | n + 1, f, cv, m => .ask (blk cv 64 (16 + f.toNat) m) fun y => khIn nb n false (low y) (m.drop 8)
def kh (k : D) (m : List K) : OP In Out D :=
  (khIn (8 * (m.length - 8 * ((m.length - 1) / 8))) ((m.length - 1) / 8) true k m).bind fun z => .ask z fun y => .ret (low y)
def words (s : List In) : List K := s.flatMap fun z => (z.m0.l ++ z.m1.l).take (z.ct.d.toNat % 2 ^ 32 / 8)
theorem srt_stock {t d : K} (ht : t.toNat < 2 ^ 16) (hd : d.toNat < 2 ^ 40) : srt π ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, t, d⟩ =
    if d.getLsbD 34 then .par (d.getLsbD 35) else if d.getLsbD 32 then .start (d.getLsbD 35) else .more (d.getLsbD 35) :=
  (if_neg fun g => absurd g.2.1 (not_le.mpr ht)).trans (if_pos ⟨rfl, rfl, ht.trans (by decide), hd⟩)
theorem blk_bits : ∀ n ≤ 8, ∀ f r : Bool, let d := BitVec.ofNat 64 (8 * n + 2 ^ 32 * (16 + 10 * r.toNat + f.toNat))
    d.toNat < 2 ^ 40 ∧ d.getLsbD 34 = false ∧ d.getLsbD 32 = f ∧ d.getLsbD 35 = r ∧ d.toNat % 2 ^ 32 / 8 = n := by decide +kernel
theorem blk_spec {n} (hn : n ≤ 8) (f r : Bool) (cv) {m : List K} (hm : n ≤ m.length) : let z := blk cv (8 * n) (16 + 10 * r.toNat + f.toNat) m
    srt π z.ct = (if f then .start r else .more r) ∧ own π z = (z, 0) ∧ words [z] = m.take n := by
  obtain ⟨a, c, d, e, g⟩ := blk_bits n hn f r
  have s := srt_stock π (t := 0) (by decide) a
  rw [c, d, e] at s
  refine ⟨s, own_plain π (fun h => ?_) (.inr (.inl rfl)), ?_⟩
  · exact absurd (srt_bun π h) (by show ¬ 2 ^ 16 ≤ 0; omega)
  · simp only [words, List.flatMap_singleton, blk, g, D.of, D.l]
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    have : i < 8 ∧ i < m.length := by simp at h2; omega
    obtain ⟨h8, hl⟩ := this
    interval_cases i <;> simp [List.getD, hl]
theorem khIn_den {B} {r} (hr : r ≤ 8) : ∀ n f cv (m : List K) s z, m.length = 8 * n + r →
    (if f then s = [] else ∃ e, B e ∧ (e.2.1 0).lo = cv ∧ (sig π).cls e.1 = .inl .inner ∧ (links π).Den B s e.1) → (khIn (8 * r) n f cv m).Runs (prim π B) z →
    ∃ s', (links π).Den B s' z ∧ words s' = words s ++ m ∧ (sig π).cls z = .inl .fin ∧ own π z = (z, 0) := by
  have one : ∀ {n} (hn : n ≤ 8) (f t : Bool) cv (m : List K) s, n ≤ m.length →
      (if f then s = [] else ∃ e, B e ∧ (e.2.1 0).lo = cv ∧ (sig π).cls e.1 = .inl .inner ∧ (links π).Den B s e.1) →
      let z := blk cv (8 * n) (16 + 10 * t.toNat + f.toNat) m
      (links π).Den B (s ++ [z]) z ∧ words (s ++ [z]) = words s ++ m.take n ∧ (sig π).cls z = .inl (if t then .fin else .inner) ∧ own π z = (z, 0) := by
    intro n hn f t cv m s hm h
    obtain ⟨a, b, c⟩ := blk_spec π hn f t cv hm
    refine ⟨?_, by rw [← c]; simp [words], by simp only [a]; cases f <;> rfl, b⟩
    cases f
    · obtain ⟨e, e1, rfl, e3, e4⟩ := h
      exact .more (by simp only [links, a]; rfl) (e3.trans (by simp only [links, a]; rfl)) e1 e4
    · cases h; exact .start (by simp only [links, a]; rfl)
  intro n
  induction n with
  | zero =>
    intro f cv m s z l h run; cases run
    have := one hr f true cv m s (by omega) h
    exact ⟨_, this.1, by rw [this.2.1, List.take_of_length_le (by omega)], this.2.2⟩
  | succ n ih =>
    intro f cv m s z l h run
    cases run with | ask q run =>
    have := one (le_refl 8) f false cv m s (by omega) h
    obtain ⟨c, c1, c2⟩ := prim_own π this.2.2.2 q
    obtain ⟨s', a1, a2, a3⟩ := ih false _ _ _ z (by simp; omega) ⟨(_, c), c1, congrArg Out.lo c2, this.2.2.1, this.1⟩ run
    exact ⟨s', a1, by rw [a2, this.2.1, List.append_assoc, List.take_append_drop], a3⟩
theorem kh_den {B k m d} (h : (kh k m).Runs (prim π B) d) : ∃ s e, B e ∧ (e.2.1 0).lo = d ∧ (sig π).cls e.1 = .inl .fin ∧ (links π).Den B s e.1 ∧ words s = m := by
  obtain ⟨z, a, b⟩ := OP.runs_bind.mp h
  obtain ⟨s, a1, a2, a3, a4⟩ := khIn_den π (by omega) _ true k m [] z (by omega) rfl a
  cases b with | ask q b =>
  cases b
  obtain ⟨c, c1, c2⟩ := prim_own π a4 q
  exact ⟨s, (z, c), c1, congrArg Out.lo c2, a3, a1, a2⟩
theorem kh_inj {B k k' m m' d} (hc : ¬ (sig π).Col B) (h : (kh k m).Runs (prim π B) d) (h' : (kh k' m').Runs (prim π B) d) : m = m' := by
  obtain ⟨s, e, a1, a2, a3, a4, rfl⟩ := kh_den π h; obtain ⟨s', e', b1, b2, b3, b4, rfl⟩ := kh_den π h'
  cases Sig.uniq hc a1 b1 (a3.trans b3.symm) (a2.trans b2.symm)
  rw [show s = s' from (links π).mode.uniq hc a4 b4]
end BlakeCipher
end TowerProofs
