import LatticeNode.Parts
/-! Ledger theorems from facts and the native rules. -/
namespace LatticeNode
open Finset
variable {F : Type} [Field F] {E : Env F} {C : Hist F}

/-- A bundle version as mined (or a native mint: n = 0, cmF the minted note). L n is the fee slot. -/
structure Bun (F : Type) where
  mint : Bool
  n : Nat
  (L tg0 tg1 : Nat → F)
  (cmF m : F)
  (fee x t : Nat)
  vbal : Int
def Bun.base (b : Bun F) (i : Nat) : F := if i < b.n then b.tg0 i else b.cmF
def Bun.fwd (b : Bun F) (i : Nat) : F := if i < b.n then b.tg1 i else b.cmF
def Lt2 (k i k' i' : Nat) : Prop := k < k' ∨ (k = k' ∧ i < i')

/-- Entries 0..N-1 in chain order, with the native rules and a true fact for every expected root. -/
structure Ledger (E : Env F) (C : Hist F) where
  N : Nat
  B : Nat → Bun F
  G : Nat
  /-- anchor positions allowed for entry k -/
  Anc : Nat → Nat → Prop
  G_le : G ≤ E.EL + 1
  n_le : ∀ k, k < N → (B k).n + 1 ≤ 244
  x_lt : ∀ k, k < N → (B k).x < 2^32
  live : ∀ k, k < N → (B k).t ≤ (B k).x ∧ (B k).x < (B k).t + G
  mono : ∀ k k', k ≤ k' → k' < N → (B k).t ≤ (B k').t
  fee_le : ∀ k, k < N → (B k).fee < 2^64
  vbal_le : ∀ k, k < N → |(B k).vbal| < 2^64
  rootD : ∀ k i, k < N → i < (B k).n → ∃ r P, Anc k P ∧
    E.Hs .dg [(B k).L i, (B k).tg0 i, (B k).tg1 i, ((B k).x : F)] r ∧ E.Fact C P r
  rootF : ∀ k, k < N → (B k).mint = false → ∃ r P,
    E.Hs .fee [(B k).L (B k).n, ((B k).fee : F), (B k).cmF, ((B k).x : F)] r ∧ E.Fact C P r
  rootB : ∀ k, k < N → (B k).mint = false → ∃ D r P, E.DCh 0 (B k).L (((B k).n + 1 + 2) / 3) D ∧
    E.Hs .bd [(B k).m, D, ((B k).vbal : F), (((B k).n + 1 : Nat) : F)] r ∧ E.Fact C P r
  mintOK : ∀ k, k < N → (B k).mint = true → (B k).n = 0 ∧ ∃ rcm pk psi y, ∃ v : Nat,
    E.Hs .mint y psi ∧ E.Hs .cm [rcm, pk, (v : F), psi] (B k).cmF ∧ v ≤ MAXM ∧
    (B k).vbal + (B k).fee = -v
  fwdW : ∀ k i k' i', k' < N → i ≤ (B k).n → i' ≤ (B k').n → Lt2 k i k' i' →
    (B k').t < ((B k).x / E.EL + 2) * E.EL →
    (B k').base i' ≠ (B k).fwd i ∧ (B k').fwd i' ≠ (B k).fwd i
  baseW : ∀ k i k' i', k' < N → i < (B k).n → i' < (B k').n → Lt2 k i k' i' →
    (B k').t < ((B k).x / E.EL) * E.EL → (B k').tg1 i' ≠ (B k).tg0 i

variable (Λ : Ledger E C)
def Ledger.e (k : Nat) : Nat := (Λ.B k).x / E.EL
def Ledger.Uniq (j : Nat) : Prop := ∀ k i k' i', k < Λ.N → k' < Λ.N → i ≤ (Λ.B k).n →
  i' ≤ (Λ.B k').n → Λ.e k = j → Λ.e k' = j → (Λ.B k).base i = (Λ.B k').base i' → k = k' ∧ i = i'
/-- Filing by index: chunks below an allowed anchor hold base values of earlier entries only, and
every base value is filed under its index (Out may be conditional on squarefreeness). -/
structure Ledger.Filed : Prop where
  inc : ∀ k P j y, k < Λ.N → Λ.Anc k P → C.Inc j y P →
    ∃ k' i, k' < k ∧ i ≤ (Λ.B k').n ∧ Λ.e k' = j ∧ (Λ.B k').base i = y
  out : ∀ k i, k < Λ.N → i ≤ (Λ.B k).n → Λ.Uniq (Λ.e k) → ¬ C.Out (Λ.e k) ((Λ.B k).base i)

def Ledger.Sp (k i : Nat) (n : Note F) : Prop := ∃ P dl, Λ.Anc k P ∧
  E.SpendRel C P ((Λ.B k).L i) ((Λ.B k).tg0 i) ((Λ.B k).tg1 i) (Λ.B k).x n dl

theorem xtag {t t' x x' y} (h : E.Hs t x y) (h' : E.Hs t' x' y) (hn : t ≠ t' := by simp) : False :=
  hn (h.inj h').1
theorem inj2 {t a b a' b' y} (h : E.Hs t [a, b] y) (h' : E.Hs t [a', b'] y) : a = a' ∧ b = b' := by
  simpa using (h.inj h').2
theorem inj3 {t a b c a' b' c' y} (h : E.Hs t [a, b, c] y) (h' : E.Hs t [a', b', c'] y) :
    a = a' ∧ b = b' ∧ c = c' := by simpa using (h.inj h').2
theorem inj4 {t a b c d a' b' c' d' y} (h : E.Hs t [a, b, c, d] y) (h' : E.Hs t [a', b', c', d'] y) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by simpa using (h.inj h').2
theorem money {a b : Nat} (ha : a ≤ MAXM) (hb : b ≤ MAXM) (h : (a : F) = b) (E : Env F) : a = b :=
  E.cast _ _ (by unfold MAXM at ha; omega) (by unfold MAXM at hb; omega) h

theorem Ledger.act {k i} (hk : k < Λ.N) (hi : i < (Λ.B k).n) : (∃ n, Λ.Sp k i n) ∨
    ∃ au v, E.OutRel ((Λ.B k).L i) ((Λ.B k).tg0 i) ((Λ.B k).tg1 i) au v := by
  obtain ⟨r, P, ha, hr, hf⟩ := Λ.rootD k i hk hi
  rcases hf with ⟨a, t0, t1, x, n, dl, h, hs⟩ | ⟨a, c, p, xw, au, v, h, ho⟩ |
    ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩
  · obtain ⟨rfl, rfl, rfl, hx⟩ := inj4 hr h
    have h1 := Λ.x_lt k hk
    have h2 := hs.1.2.2.1
    obtain rfl : (Λ.B k).x = x := E.cast _ _ (by omega) (by omega) hx
    exact Or.inl ⟨n, P, dl, ha, hs⟩
  · obtain ⟨rfl, rfl, rfl, _⟩ := inj4 hr h
    exact Or.inr ⟨au, v, ho⟩
  · exact (xtag hr h).elim
  · exact (xtag hr h).elim

theorem Ledger.feeR {k} (hk : k < Λ.N) (hm : (Λ.B k).mint = false) :
    ∃ au cap w, E.FeeRel ((Λ.B k).L (Λ.B k).n) (Λ.B k).cmF au (Λ.B k).fee cap w (Λ.B k).x := by
  obtain ⟨r, P, hr, hf⟩ := Λ.rootF k hk hm
  rcases hf with ⟨_, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, h, _⟩ |
    ⟨a, c, xw, au, fee, cap, w, h, hf⟩ | ⟨_, _, _, _, h, _⟩
  · exact (xtag hr h).elim
  · exact (xtag hr h).elim
  · obtain ⟨rfl, hx, rfl, rfl⟩ := inj4 hr h
    have h1 := Λ.fee_le k hk
    have h2 : fee ≤ MAXM := by obtain ⟨_, _, _, _, _, _, _, a, b, c⟩ := hf; omega
    obtain rfl : (Λ.B k).fee = fee := E.cast _ _ (by omega) (by unfold MAXM at h2; omega) hx
    exact ⟨au, cap, w, hf⟩
  · exact (xtag hr h).elim

theorem Ledger.bunR {k} (hk : k < Λ.N) (hm : (Λ.B k).mint = false) :
    E.BundleRel (Λ.B k).m (Λ.B k).L ((Λ.B k).n + 1) ((Λ.B k).vbal : F) := by
  obtain ⟨D, r, P, hD, hr, hf⟩ := Λ.rootB k hk hm
  rcases hf with ⟨_, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, h, _⟩ |
    ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨m, D', vb, n1, h, h1, _, hb⟩
  · exact (xtag hr h).elim
  · exact (xtag hr h).elim
  · exact (xtag hr h).elim
  · obtain ⟨rfl, rfl, rfl, e⟩ := inj4 hr h
    have := Λ.n_le k hk
    obtain rfl : (Λ.B k).n + 1 = n1 := E.cast _ _ (by omega) (by omega) e
    exact hb _ hD

theorem Ledger.not_mint {k i} (hk : k < Λ.N) (hi : i < (Λ.B k).n) : (Λ.B k).mint = false := by
  cases h : (Λ.B k).mint
  · rfl
  · have := (Λ.mintOK k hk h).1; omega

/-- What stands at an occurrence (k, i). -/
theorem Ledger.kinds {k i} (hk : k < Λ.N) (hi : i ≤ (Λ.B k).n) :
    (i < (Λ.B k).n ∧ ∃ n, Λ.Sp k i n ∧ E.Nf n.mky (Λ.e k) ((Λ.B k).base i) ∧
      E.Nf n.mky (Λ.e k + 1) ((Λ.B k).fwd i)) ∨
    (i < (Λ.B k).n ∧ ∃ au v, E.OutRel ((Λ.B k).L i) ((Λ.B k).base i) ((Λ.B k).fwd i) au v) ∨
    (i = (Λ.B k).n ∧ (Λ.B k).mint = false ∧ (Λ.B k).fwd i = (Λ.B k).base i ∧
      ∃ au cap w, E.FeeRel ((Λ.B k).L i) ((Λ.B k).base i) au (Λ.B k).fee cap w (Λ.B k).x) ∨
    ((Λ.B k).mint = true ∧ (Λ.B k).fwd i = (Λ.B k).base i ∧ ∃ rcm pk psi y, ∃ v : Nat,
      E.Hs .mint y psi ∧ E.Hs .cm [rcm, pk, (v : F), psi] ((Λ.B k).base i)) := by
  rcases Nat.lt_or_eq_of_le hi with h | rfl
  · have e : (Λ.B k).base i = (Λ.B k).tg0 i ∧ (Λ.B k).fwd i = (Λ.B k).tg1 i := by
      simp [Bun.base, Bun.fwd, h]
    rw [e.1, e.2]
    rcases Λ.act hk h with ⟨n, hs⟩ | ho
    · obtain ⟨P, dl, ha, hr⟩ := hs
      exact Or.inl ⟨h, n, ⟨P, dl, ha, hr⟩, hr.1.2.2.2.2.2.1, hr.1.2.2.2.2.2.2.1⟩
    · exact Or.inr (Or.inl ⟨h, ho⟩)
  · simp only [Bun.base, Bun.fwd, lt_irrefl, ite_false]
    cases h : (Λ.B k).mint
    · exact Or.inr (Or.inr (Or.inl ⟨trivial, rfl, trivial, Λ.feeR hk h⟩))
    · obtain ⟨_, a, b, c, d, v, h1, h2, _⟩ := Λ.mintOK k hk h
      exact Or.inr (Or.inr (Or.inr ⟨rfl, trivial, a, b, c, d, v, h1, h2⟩))

theorem Nf_mk {a b y : F} {e e'} (h : E.Nf a e y) (h' : E.Nf b e' y) : a = b := by
  have := (Env.Hs.inj h h').2; simp only [List.cons.injEq] at this; exact this.1

theorem note_cm {n n' : Note F} (h : E.NoteOK n) (h' : E.NoteOK n') (hc : n.cm = n'.cm) :
    n.ak = n'.ak ∧ n.v = n'.v ∧ (n.e0 = n'.e0 → n.mky = n'.mky) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h; obtain ⟨b1, b2, b3, b4, b5⟩ := h'
  obtain ⟨e1, e2, e3, _⟩ := inj4 a3 (hc ▸ b3)
  obtain ⟨e4, e8⟩ := inj2 a2 (e2 ▸ b2)
  obtain ⟨e5, e6⟩ := inj2 a1 (e4 ▸ b1)
  refine ⟨e5, money a5 b5 e3 E, fun e7 => ?_⟩
  rw [e1, e8, e6, hc, e7] at a4; exact a4.fn b4

theorem note_mk {n n' : Note F} (h : E.NoteOK n) (h' : E.NoteOK n') (hc : n.mky = n'.mky) :
    n.cm = n'.cm ∧ (n.e0 : F) = n'.e0 := (inj4 h.2.2.2.1 (hc ▸ h'.2.2.2.1)).2.2

theorem Ledger.t_lt {k} (hk : k < Λ.N) : (Λ.B k).t < (Λ.e k + 1) * E.EL ∧
    Λ.e k * E.EL < (Λ.B k).t + Λ.G := by
  have h := Λ.live k hk
  have h1 := Nat.div_add_mod (Λ.B k).x E.EL
  have h2 := Nat.mod_lt (Λ.B k).x E.EL_pos
  unfold Ledger.e
  rw [Nat.add_mul, Nat.mul_comm _ E.EL]; omega

theorem lt2_cases (k i k' i' : Nat) : (k = k' ∧ i = i') ∨ Lt2 k i k' i' ∨ Lt2 k' i' k i := by
  unfold Lt2; omega

theorem Ledger.same_fwd {k i k' i'} (hk : k < Λ.N) (hk' : k' < Λ.N) (hi : i ≤ (Λ.B k).n)
    (hi' : i' ≤ (Λ.B k').n) (he : Λ.e k = Λ.e k') (h : (Λ.B k).fwd i = (Λ.B k').fwd i') :
    k = k' ∧ i = i' := by
  have a := (Λ.t_lt hk).1; have b := (Λ.t_lt hk').1
  rcases lt2_cases k i k' i' with c | c | c
  · exact c
  · refine ((Λ.fwdW k i k' i' hk' hi hi' c ?_).2 h.symm).elim
    change _ < (Λ.e k + 2) * _; rw [he]; rw [Nat.add_mul] at *; omega
  · refine ((Λ.fwdW k' i' k i hk hi' hi c ?_).2 h).elim
    change _ < (Λ.e k' + 2) * _; rw [← he]; rw [Nat.add_mul] at *; omega

/-- Lemma PW of Appendix F (retries), from the window rule: a pad, or any other second word, appears again
only more than an epoch after the expiry of its first version. -/
theorem Ledger.window {k i k' i'} (hk' : k' < Λ.N) (hi : i ≤ (Λ.B k).n) (hi' : i' ≤ (Λ.B k').n)
    (c : Lt2 k i k' i') (h : (Λ.B k').fwd i' = (Λ.B k).fwd i) : (Λ.B k).x + E.EL < (Λ.B k').t := by
  by_contra g
  refine (Λ.fwdW k i k' i' hk' hi hi' c ?_).2 h
  have h1 := Nat.div_add_mod (Λ.B k).x E.EL
  have h2 := Nat.mod_lt (Λ.B k).x E.EL_pos
  rw [Nat.add_mul, Nat.mul_comm _ E.EL]; omega

/-- Base_j is squarefree; in particular (cm, e0) names one occurrence. Any Hist, no filing. -/
theorem Ledger.uniq (j : Nat) : Λ.Uniq j := by
  intro k i k' i' hk hk' hi hi' he he' h
  have ee : Λ.e k = Λ.e k' := he.trans he'.symm
  apply Λ.same_fwd hk hk' hi hi' ee
  rcases Λ.kinds hk hi with ⟨_, n, _, a1, a2⟩ | ⟨_, _, _, _, _, _, _, a1, a2, _⟩ |
      ⟨_, _, a0, _, _, _, _, _, _, _, _, a1, a2, _⟩ | ⟨_, a0, _, _, _, _, _, a1, a2⟩ <;>
    rcases Λ.kinds hk' hi' with ⟨_, n', _, b1, b2⟩ | ⟨_, _, _, _, _, _, _, b1, b2, _⟩ |
      ⟨_, _, b0, _, _, _, _, _, _, _, _, b1, b2, _⟩ | ⟨_, b0, _, _, _, _, _, b1, b2⟩ <;>
    rw [← h] at * <;>
    first
    | (have := Nf_mk a1 b1; rw [this, ee] at a2; exact Env.Hs.fn a2 b2)
    | exact (xtag a1 b2).elim
    | exact (xtag a2 b1).elim
    | exact (inj4 a2 b2).2.2.2
    | exact a0.trans b0.symm
    | exact (xtag a1 ((inj4 a2 b2).2.2.2 ▸ b1)).elim

theorem Ledger.ds_lt (hF : Λ.Filed) {k i k' i' n n'} (hk' : k' < Λ.N) (hi : i < (Λ.B k).n)
    (hi' : i' < (Λ.B k').n) (c : Lt2 k i k' i') (h : Λ.Sp k i n) (h' : Λ.Sp k' i' n')
    (hm : n.mky = n'.mky) (h0 : n.e0 = n'.e0) : False := by
  have hkk : k ≤ k' := by unfold Lt2 at c; omega
  have hk : k < Λ.N := by omega
  obtain ⟨_, _, _, ⟨_, _, _, _, _, a0, a1, a2⟩, _, _⟩ := h
  obtain ⟨_, _, _, ⟨_, _, _, _, _, b0, b1, _⟩, _, bx⟩ := h'
  change E.Nf _ (Λ.e k) _ at a0; change E.Nf _ (Λ.e k + 1) _ at a1; change _ ≤ Λ.e k at a2
  change E.Nf _ (Λ.e k') _ at b0; change E.Nf _ (Λ.e k' + 1) _ at b1
  change ∀ j, _ → _ ≤ Λ.e k' → _ at bx
  rw [← hm] at b0 b1 bx
  have ta := Λ.t_lt hk; have tb := Λ.t_lt hk'; have mo := Λ.mono k k' hkk hk'; have g := Λ.G_le
  have fw := Λ.fwdW k i k' i' hk' hi.le hi'.le c
  have bw := Λ.baseW k i k' i' hk' hi hi' c
  simp only [Bun.base, Bun.fwd, hi, hi', ite_true] at fw
  change _ < (Λ.e k + 2) * _ → _ at fw; change _ < Λ.e k * _ → _ at bw
  have : Λ.e k' = Λ.e k ∨ Λ.e k' = Λ.e k + 1 ∨ Λ.e k' + 1 = Λ.e k ∨ Λ.e k' + 2 ≤ Λ.e k ∨
      Λ.e k + 2 ≤ Λ.e k' := by omega
  rcases this with e | e | e | e | e
  · rw [e] at b1 tb; exact (fw (by rw [Nat.add_mul] at *; omega)).2 (Env.Hs.fn b1 a1)
  · rw [e] at b0 tb; exact (fw tb.1).1 (Env.Hs.fn b0 a1)
  · rw [e] at b1 tb; exact bw tb.1 (Env.Hs.fn b1 a0)
  · have := Nat.mul_le_mul_right E.EL e
    rw [Nat.add_mul] at *; omega
  · have o := bx (Λ.e k) (h0 ▸ a2) e
    have := hF.out k i hk hi.le (Λ.uniq _)
    simp only [Bun.base, hi, ite_true] at this
    exact this (a0.2 ▸ o)

theorem Sp_ok {k i n} (h : Λ.Sp k i n) : E.NoteOK n := by obtain ⟨_, _, _, h, _⟩ := h; exact h.1

/-- No double spend: one accepted spend per (cm, e0). -/
theorem Ledger.no_double_spend (hF : Λ.Filed) {k i k' i' n n'} (hk : k < Λ.N) (hk' : k' < Λ.N)
    (hi : i < (Λ.B k).n) (hi' : i' < (Λ.B k').n) (h : Λ.Sp k i n) (h' : Λ.Sp k' i' n')
    (hc : n.cm = n'.cm) (h0 : n.e0 = n'.e0) : k = k' ∧ i = i' := by
  have hm := (note_cm (Sp_ok Λ h) (Sp_ok Λ h') hc).2.2 h0
  rcases lt2_cases k i k' i' with c | c | c
  · exact c
  · exact (Λ.ds_lt hF hk' hi hi' c h h' hm h0).elim
  · exact (Λ.ds_lt hF hk hi' hi c h' h hm.symm h0.symm).elim

theorem Sp_same {k i k' i' n n'} (h : Λ.Sp k i n) (h' : Λ.Sp k' i' n')
    (ha : (Λ.B k).L i = (Λ.B k').L i') : n.cm = n'.cm ∧ n.e0 = n'.e0 := by
  obtain ⟨_, _, _, ⟨a1, ⟨_, _, _, a2⟩, a3, _, _, _, _, a4⟩, _⟩ := h
  obtain ⟨_, _, _, ⟨b1, ⟨_, _, _, b2⟩, b3, _, _, _, _, b4⟩, _⟩ := h'
  have := note_mk a1 b1 (inj4 a2 (ha ▸ b2)).2.1
  have c1 := Nat.div_le_self (Λ.B k).x E.EL
  have c2 := Nat.div_le_self (Λ.B k').x E.EL
  exact ⟨this.1, E.cast _ _ (by omega) (by omega) this.2⟩

/-- One approval, one effect: a spend descriptor is accepted once, whatever the version. -/
theorem Ledger.once (hF : Λ.Filed) {k i k' i' n} (hk : k < Λ.N) (hk' : k' < Λ.N)
    (hi : i < (Λ.B k).n) (hi' : i' < (Λ.B k').n) (h : Λ.Sp k i n)
    (ha : (Λ.B k).L i = (Λ.B k').L i') : k = k' ∧ i = i' := by
  rcases Λ.act hk' hi' with ⟨n', h'⟩ | ⟨_, _, _, _, _, _, _, _, b, _⟩
  · exact Λ.no_double_spend hF hk hk' hi hi' h h' (Sp_same Λ h h' ha).1 (Sp_same Λ h h' ha).2
  · obtain ⟨_, _, _, ⟨_, ⟨_, _, _, a2⟩, _⟩, _⟩ := h
    exact (xtag a2 (ha ▸ b)).elim

end LatticeNode
#print axioms LatticeNode.Ledger.window
#print axioms LatticeNode.Ledger.uniq
#print axioms LatticeNode.Ledger.no_double_spend
#print axioms LatticeNode.Ledger.once
