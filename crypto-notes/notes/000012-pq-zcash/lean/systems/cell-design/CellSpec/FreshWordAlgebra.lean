import CellSpec.SignatureGadget
import CellSpec.SignatureHashSpec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PreimageSigRows
open TowerField RowChecker Leaf Cell
theorem twl : ∀ j < 24, ∀ q < 8, ∀ p < 8, n64 (64 * j) ^^^ n64 p ^^^ n64 (8 * q) = n64 (64 * j + 8 * q + p) := by decide +kernel
theorem KH64 (k a b : Dg) : h 0 k (a.l ++ b.l) = KH k 64 (a.l ++ b.l) := rfl
variable [X : Ctx] (P : Cell.Par) (τ : Nat → Nat)
abbrev sv (c : Nat) : Kv := vr (τ c)
abbrev sg (w : Wv) (c : Nat) : K := w (τ c)
omit X in theorem e_d4 (c w) : (d4 (sv τ) c).e w = d4 (sg τ w) c := by simp only [d4, D.e, e_vr]
omit X in theorem e_out (c w) : (out (sv τ) c).e w = out (sg τ w) c := e_d4 ..
omit X in theorem e_half (c w) : (half (sv τ) c).e w = half (sg τ w) c := e_d4 ..
omit X in theorem e_words (k n w) : ev w (words (sv τ) k n) = words (sg τ w) k n := by simp only [words, ev, List.map_map]; exact List.map_congr_left fun _ _ => e_vr ..
def nonG (n : Nat) : C fun w => (nonce (sg τ w) n).toNat < if n < 4 then 1 else 2 ^ 32 :=
  if hn : n < 4 then do let ⟨a⟩ ← eqk (nonce (sv τ) n) (ck 0); pure ⟨by sp; simp only [nonce, e_vr, e_ck] at a; simp only [nonce, sg, a, hn]; decide⟩
  else do let t ← nw; let ⟨b⟩ ← below t 32; let ⟨a⟩ ← eqk (nonce (sv τ) n) t; pure ⟨by sp; simp only [nonce, e_vr] at a; simp only [nonce, sg, a, hn]; exact b⟩
def prevG (n : Nat) : C fun w => 0 < n → half (sg τ w) (2 * fst n) = out (sg τ w) (lst (n - 1)) :=
  if hn : 0 < n then do let ⟨a⟩ ← eqd (half (sv τ) (2 * fst n)) (out (sv τ) (lst (n - 1))); pure ⟨by sp; intro _; rwa [e_half, e_out] at a⟩ else pure ⟨fun _ _ a => absurd a hn⟩
def liveG (x : Kv) (i : Nat) : C fun w => i < 37 → nn x w % 2 ^ grind i = 0 :=
  if hi : 4 ≤ i ∧ i < 37 then do let ⟨a, ha⟩ ← fldG x 0 (grind i); let ⟨z⟩ ← eqk a (ck 0); pure ⟨by sp; intro _; simp only [nn, z, e_ck] at ha; simpa using ha.symm⟩
  else pure ⟨fun _ _ a => by rw [grind, if_pos (by omega)]; exact Nat.mod_one _⟩
def sqG (n k : Nat) : C fun w => out (sg τ w) (k + 1) = KH (key P 3 n) 32 (out (sg τ w) k).l := do
  let ⟨r, h⟩ ← KHG (cd (key P 3 n)) 32 (out (sv τ) k).l; let ⟨e⟩ ← eqd (out (sv τ) (k + 1)) r
  pure ⟨by sp; rwa [h, e_cd, ev_l, e_out, e_out] at e⟩
def stepG (n : Nat) : C fun w => StepOk P (sg τ w) n ∧ (n < 37 → (out (sg τ w) (lst n)).d.toNat % 2 ^ grind n = 0) := do
  let ⟨a⟩ ← nonG τ n; let ⟨b⟩ ← prevG τ n
  let ⟨s, hs⟩ ← cvG (cd (key P 2 n)) (words (sv τ) (fst n) (len n)) (lastB (8 * len n))
  let ⟨r, h⟩ ← cmpG (nonce (sv τ) n) (8 * len n - 64 * lastB (8 * len n)) (lastF (8 * len n)) s ((words (sv τ) (fst n) (len n)).drop (8 * lastB (8 * len n)))
  let ⟨e⟩ ← eqd (out (sv τ) (lst n)) r; let ⟨l⟩ ← liveG (out (sv τ) (lst n)).d n
  pure ⟨by
    sp; rw [h, hs, ev_drop, e_words, e_cd, e_out, nonce, e_vr] at e; refine ⟨⟨e, b, a⟩, ?_⟩
    simp only [nn, out, d4, e_vr] at l; exact l⟩
def nodeG (k l : Nat) (b : Bit) : C fun w => NodeOk P (sg τ w) k l (b.b w) := do
  let ⟨r, h⟩ ← selG (ck 0) (ck 12 ^^^ b.v.sc 60) (cd (key P 1 l)) (half (sv τ) (2 * k + 2)) (half (sv τ) (2 * k + 3)) (out (sv τ) k); let ⟨e⟩ ← eqd (out (sv τ) (k + 1)) r
  pure ⟨by
    sp; simp only [e_xor, e_sc, e_ck, e_cd, b.h w hw, e_out, e_half, KH64] at h e; revert h; cases b.b w <;> intro h
    · have := h 12 (by simp) (by decide +kernel); exact ⟨e.trans this.1, this.2.2.1 rfl⟩
    · have := h 48 (by simp) (by decide +kernel); exact ⟨e.trans this.1, this.2.2.2.1 rfl⟩⟩
def pickG (b : Bit) (x y c : Kv) : C fun w => c.e w = if b.b w then y.e w else x.e w := do
  let ⟨h⟩ ← gateIs b (x ^^^ y) (x ^^^ c); pure ⟨by sp; revert h; cases b.b w <;> simp [xz]; exact Eq.symm⟩
def o3 (b : Nat → Bit) (n : Nat) (c : K) : Kv := (b n).v.sc c ^^^ (b (n + 1)).v.sc (2 * c) ^^^ (b (n + 2)).v.sc (4 * c)
def qG (b : Nat → Bit) (j : Nat) : C fun w => j < 24 → (∀ n < 144, (b n).b w = qbit (sg τ w) n) → Query P (sg τ w) j := do
  let ⟨r, h⟩ ← KHG (cd (key P 0 0)) 208 (words (sv τ) (114 + 9 * j) 25 ++ [ck (n64 (64 * j)) ^^^ o3 b (6 * j) 1 ^^^ o3 b (6 * j + 3) 8]); let ⟨e⟩ ← eqd (out (sv τ) (114 + 9 * j + 3)) r
  let ⟨f⟩ ← allC _ (fun l => nodeG P τ (114 + 9 * j + 3 + l) l (b (6 * j + l))) 5
  let x := cap (sv τ) (2 * j); let y := cap (sv τ) (2 * j + 1); let c := out (sv τ) (114 + 9 * j + 8); let u := b (6 * j + 5)
  let ⟨p1⟩ ← pickG u x.a y.a c.a; let ⟨p2⟩ ← pickG u x.b y.b c.b; let ⟨p3⟩ ← pickG u x.c y.c c.c; let ⟨p4⟩ ← pickG u x.d y.d c.d
  pure ⟨fun w hw hj B => by
    have h := h w hw; have e := e w hw; have f := f w hw; have p1 := p1 w hw; have p2 := p2 w hw; have p3 := p3 w hw; have p4 := p4 w hw
    have o : ∀ n, n + 2 < 144 → oct (sg τ w) n < 8 ∧ (o3 b n 1).e w = n64 (oct (sg τ w) n) ∧ (o3 b n 8).e w = n64 (8 * oct (sg τ w) n) := by
      intro n hn; simp only [o3, oct, e_xor, e_sc, Bit.h _ w hw]; rw [B _ (by omega), B _ (by omega), B _ (by omega)]
      cases qbit (sg τ w) n <;> cases qbit (sg τ w) (n + 1) <;> cases qbit (sg τ w) (n + 2) <;> decide +kernel
    have op := o (6 * j) (by omega); have oq := o (6 * j + 3) (by omega)
    beta_reduce at *
    rw [h, e_out, e_cd, ev_app, e_words, ev_cons, ev_nil, e_xor, e_xor, e_ck, op.2.1, oq.2.2, twl j hj _ oq.1 _ op.1] at e
    refine ⟨e, fun l hl => B (6 * j + l) (by omega) ▸ f l hl, ?_⟩
    rw [← B _ (by omega), ← e_out, cap, ← e_half]; revert p1 p2 p3 p4; simp only [u]; cases (b (6 * j + 5)).b w <;> intro p1 p2 p3 p4 <;> exact D.ext p1 p2 p3 p4⟩
def apG (B : Nat) : C fun w => HashHalf P (d4 (sg τ w) 1) (d4 (sg τ w) 5) (sg τ w) B := do
  let ⟨s0⟩ ← allC _ (stepG P τ) 2; let ⟨g1⟩ ← sqG P τ 1 25; let ⟨s1⟩ ← allC _ (fun i => stepG P τ (i + 2)) 36; let ⟨g2⟩ ← sqG P τ 37 112
  let ⟨k1⟩ ← eqd (half (sv τ) 49) (d4 (sv τ) 1); let ⟨k2⟩ ← eqd (half (sv τ) 50) (d4 (sv τ) 5)
  let ⟨ba, ha⟩ ← wbits (out (sv τ) 112).d 8 64; let ⟨bb, hb⟩ ← wbits (out (sv τ) 112).c 0 64; let ⟨x, hx⟩ ← andc (out (sv τ) 113).d 0xffffff; let ⟨bc, hc⟩ ← wbits x 0 24
  let b := fun n => if n < 56 then ba (8 + n) else if n < 120 then bb (n - 56) else bc (n - 120)
  let ⟨hB⟩ ← allC _ (fun n => eqk (sv τ (2 ^ 24 + B + n)) (b n).v) 144
  let ⟨hq⟩ ← allC _ (qG P τ b) 24
  pure ⟨fun w hw => by
    have s0 := s0 w hw; have s1 := s1 w hw; have k1 := k1 w hw; have k2 := k2 w hw; have ha := ha w hw; have hb := hb w hw; have hx := hx w hw; have hc := hc w hw; have hq := hq w hw
    dsimp only at s0 s1 k1 k2 ha hb hx hc
    rw [e_half, e_d4] at k1 k2
    have S : ∀ n < 38, StepOk P (sg τ w) n ∧ (n < 37 → (out (sg τ w) (lst n)).d.toNat % 2 ^ grind n = 0) := by
      intro n hn; by_cases c : n < 2
      · exact s0 n c
      · obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
        exact s1 i (by omega)
    simp only [out, d4, e_vr] at ha hb hx
    have Q : ∀ n < 144, (b n).b w = qbit (sg τ w) n := by
      intro n hn; simp only [b, qbit]; split
      · exact (ha _ (by omega)).1
      · split
        · exact (hb _ (by omega)).1
        · rw [(hc _ (by omega)).1, hx, BitVec.getLsbD_and]
          have : ∀ t < 24, (0xffffff : K).getLsbD t = true := by decide
          rw [this _ (by omega), Bool.and_true]; rfl
    refine ⟨fun i hi => ⟨(S i hi).1, ?_⟩, ⟨k1, k2⟩, ⟨g1 w hw, g2 w hw⟩, fun n hn => ?_, fun j hj => hq j hj hj Q⟩
    · by_cases c : i < 37
      · exact (S i hi).2 c
      · obtain rfl : i = 37 := by omega
        rw [show lst 37 = 112 from by decide, show grind 37 = 8 from rfl]
        apply Nat.eq_of_testBit_eq; intro t; rw [Nat.testBit_mod_two_pow, Nat.zero_testBit, BitVec.testBit_toNat]; by_cases a : t < 8
        · have := ha t (by omega); rw [this.1] at this; exact (congrArg _ (this.2 (.inl a))).trans (Bool.and_false _)
        · simp [a]
    · rw [← Q n hn, ← (b n).h w hw, ← hB w hw n hn, e_vr]⟩
omit X
/-- hash words stay, adders move behind the hashes, all else above 2^24 -/
def tau (Γ : Gd) (c : Nat) : Nat := if 256 ≤ c ∧ c / 256 ≤ Γ.nh ∧ c % 256 < 188 then c else if 256 ≤ c ∧ c / 256 ≤ Γ.na ∧ 188 ≤ c % 256 then c + 256 * Γ.nh else c + 2 ^ 24
def tab (Γ : Gd) : Array RowChecker.Row := (Γ.rows.map fun r => normR (ren (tau Γ) r)).toArray
def check (B : Nat) (Γ : Gd) (R : Array RowChecker.Row) (cols : Array Nat) (find : RowChecker.Row → Nat) : Except String Leaf.St :=
  ((@apG ⟨2 ^ 24, 1, 1 + Γ.nh + Γ.na, R, cols, find, fun _ => True, true⟩ P (tau Γ) B).run ⟨0, 1, 1 + Γ.nh, .replicate R.size false⟩).map (·.2)
theorem sat_congr {z z' : Nat → K} (e : ∀ j < 256, z' j = z j) (h : Block.Sat z) : Block.Sat z' := by
  have : ∀ l, Bits.ev z' l = Bits.ev z l := by
    intro l; induction l with
    | nil => rfl
    | cons y l ih => simp only [Bits.ev, Bits.col, ih, e _ (Nat.mod_lt y (by omega))]
  intro j a i b; rw [this, this, this]; exact h j a i b
/-- If the checker accepts the gadget's rows, the Vf of cell_sound implies the hash half of the verifier of the preimage-proof signature. -/
theorem ap_hash {Γ : Gd} {B cols find s BS ak m σ} (h : check P B Γ (tab Γ) cols find = .ok s) (hn : Γ.nh + Γ.na < 65535) (hb : ∀ z, BS z → Block.Sat z) (hs : Γ.Sat BS ak m σ) : HashHalf P ak m σ B := by
  obtain ⟨h1, rfl, rfl, hh, ha, hr⟩ := hs; choose! zh hh using hh; choose! za ha using ha
  let w : Wv := fun c => if 2 ^ 24 ≤ c then σ (c - 2 ^ 24) else if c / 256 ≤ Γ.nh then zh (c / 256 - 1) (c % 256) else za (c / 256 - 1 - Γ.nh) (c % 256)
  have e : (fun c => w (tau Γ c)) = σ := by
    funext c; simp only [w, tau]; split
    · next a => rw [if_neg (by omega), if_pos a.2.1, ← (hh _ (by omega)).2 _ a.2.2]; congr 1; omega
    · split
      · next a => rw [if_neg (by omega), if_neg (by omega), ← (ha _ (by omega)).2 _ (by omega) (by omega)]; congr 1; omega
      · rw [if_pos (by omega), Nat.add_sub_cancel]
  unfold check at h; generalize StateT.run _ _ = r at h; cases r with
  | error => cases h
  | ok r =>
    have := r.1.down w ⟨by show w (2 ^ 24) = _; simp only [w]; rw [if_pos (le_refl _), Nat.sub_self]; exact h1, fun b p q => BK.of ?_, fun r m => ?_, fun _ _ _ => trivial⟩
    · beta_reduce at this; unfold sg at this; rw [e] at this; exact this
    · change 1 ≤ b at p; change b < 1 + Γ.nh + Γ.na at q; by_cases c : b ≤ Γ.nh
      · refine sat_congr (fun j hj => ?_) (hb _ (hh (b - 1) (by omega)).1); simp only [blk, w]; rw [if_neg (by omega), if_pos (by omega)]; congr 1 <;> omega
      · refine sat_congr (fun j hj => ?_) (hb _ (ha (b - 1 - Γ.nh) (by omega)).1); simp only [blk, w]; rw [if_neg (by omega), if_neg (by omega)]; congr 1 <;> omega
    · obtain ⟨r', m', rfl⟩ := List.mem_map.1 (List.mem_toArray.1 m); rw [holds_norm, ren_holds, e]; exact hr r' m'
/-! ## The remaining fresh words are functions of the words that the verifier's checks read -/
def isIn (B c : Nat) : Bool := c ≤ 8 || (256 ≤ c && c < 2 ^ 24 && (c % 256 == 166 || 168 ≤ c % 256 && c % 256 < 180 || 184 ≤ c % 256 && c % 256 < 188)) || (2 ^ 24 + B ≤ c && c < 2 ^ 24 + B + 144)
def kn (B : Nat) (A : Array Bool) (c : Nat) : Bool := isIn B c || (2 ^ 24 ≤ c && A.getD (c - 2 ^ 24) false)
def step (B : Nat) (r : RowChecker.Row) (A : Array Bool) (f : T → K) : Array Bool :=
  if r.ps.all fun p => (p.1 ++ p.2).all fun e => kn B A e.1 then
    match (norm (cp f r.c)).filter fun e => !kn B A e.1 with
    | [e] => if e.2 ≠ T.zero ∧ 2 ^ 24 ≤ e.1 then A.setIfInBounds (e.1 - 2 ^ 24) true else A
    | _ => A
  else A
def sweep (B : Nat) (rs : List RowChecker.Row) (A : Array Bool) : Array Bool := rs.foldl (fun A r => [T.c0, T.c1, T.c2].foldl (step B r) A) A
def Ag (B : Nat) (A : Array Bool) (σ σ' : Nat → K) : Prop := ∀ c, kn B A c → σ c = σ' c
theorem lcv_ag {p : Nat → Bool} {σ σ' : Nat → K} (h : ∀ c, p c → σ c = σ' c) (l : Lc) :
    fadd (lcv σ l) (lcv σ' l) = fadd (lcv σ (l.filter fun e => !p e.1)) (lcv σ' (l.filter fun e => !p e.1)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have ih := congrArg iF ih; rw [List.filter_cons]; cases c : p e.1
    · simp only [Bool.not_false, if_true, lcv_cons]; tf; simp only [iF_add] at ih; linear_combination ih
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, lcv_cons, h _ c]; tf; simp only [iF_add] at ih; linear_combination ih + iF e.2 * iF (kT (σ' e.1)) * f2
theorem step_ag {B r A f σ σ'} (hf : f ∈ [T.c0, T.c1, T.c2]) (h : r.Holds σ) (h' : r.Holds σ') (a : Ag B A σ σ') : Ag B (step B r A f) σ σ' := by
  unfold step; split
  · next k =>
    split
    · next e he =>
      split
      · next nz =>
        have l : ∀ l : Lc, (l.all fun e => kn B A e.1) → lcv σ l = lcv σ' l := fun l hl => by
          have := lcv_ag a l; rw [List.filter_eq_nil_iff.2 (by simpa using hl)] at this; exact (fadd_eq _ _).1 (this.trans (by simp)).symm
        have d : ∀ ps : List (Lc × Lc), (ps.all fun p => (p.1 ++ p.2).all fun e => kn B A e.1) → dotv σ ps = dotv σ' ps := by
          intro ps; induction ps with
          | nil => exact fun _ => rfl
          | cons p ps ih => intro x; simp only [List.all_cons, List.all_append, Bool.and_eq_true] at x ih; simp only [dotv, l _ x.1.1, l _ x.1.2, ih x.2]
        have c : lcv σ (cp f r.c) = lcv σ' (cp f r.c) := by
          have e : lcv σ r.c = lcv σ' r.c := h.symm.trans ((d _ k).trans h'); have := comps σ r.c; have := comps σ' r.c
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl <;> simp only [cp, *]
        have q := lcv_ag a (norm (cp f r.c)); rw [he, lcv_norm, lcv_norm, c, fadd_self, fadd_eq] at q; simp only [lcv_cons, lcv_nil, fadd_zero] at q
        have q : σ e.1 = σ' e.1 := kT_inj (iF_inj (mul_left_cancel₀ (fun z => nz.1 ((iF_eq_zero _).1 z)) (by rw [← iF_mul, q, iF_mul])))
        intro x hx; by_cases ex : x = e.1
        · rw [ex]; exact q
        · apply a; revert hx; simp only [kn, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          refine Or.imp id fun ⟨u, v⟩ => ⟨u, ?_⟩; split at v
          · have := nz.2; omega
          · exact v
      · exact a
    · exact a
  · exact a
/-- two assignments that satisfy the rows and agree on ak, msg, the inputs and values of the calls and the index bits agree on every word the sweep marks -/
theorem alg_det {B n σ σ'} (rs : List RowChecker.Row) (h : ∀ r ∈ rs, r.Holds σ ∧ r.Holds σ') (a : ∀ c, isIn B c → σ c = σ' c) : Ag B (sweep B rs (.replicate n false)) σ σ' := by
  have : ∀ A, Ag B A σ σ' → Ag B (sweep B rs A) σ σ' := by
    induction rs with
    | nil => exact fun _ x => x
    | cons r rs ih =>
      intro A x; have p := h r (by simp)
      exact ih (fun r m => h r (by simp [m])) _ (step_ag (by simp) p.1 p.2 (step_ag (by simp) p.1 p.2 (step_ag (by simp) p.1 p.2 x)))
  refine this _ fun c k => a c ?_; simp only [kn, Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at k; split at k <;> simpa using k
end PreimageSigRows
#print axioms PreimageSigRows.alg_det
#print axioms PreimageSigRows.ap_hash
