import LatticeNode.Ledger
/-! Authority over spends, nullifiers, outputs and fee notes; deadline; fee cap. -/
namespace LatticeNode
open Finset
variable {F : Type} [Field F] {E : Env F} {C : Hist F} (Λ : Ledger E C)

/-- ak is the digest an honest device computed: t of the keys key 0 .. key (n-1); unused leaves 0. -/
def Env.Pol (E : Env F) (ak alg : F) (t n : Nat) (key : Nat → F) : Prop :=
  t < 256 ∧ (∀ i, n ≤ i → key i = 0) ∧ ∃ kr uw,
    E.Hs .pol [alg, (t : F), kr, uw] ak ∧ ∀ i, i < 16 → E.KPath kr i (key i)

theorem KPath_fn {kr a b : F} {i} (h : E.KPath kr i a) (h' : E.KPath kr i b) : a = b := by
  obtain ⟨l1, l2, a1, a2, rfl⟩ := h; obtain ⟨m1, m2, b1, b2, rfl⟩ := h'
  obtain rfl := (a1.inj b1).2
  obtain rfl := (a2.inj b2).2
  rfl

theorem approved_pol {ak msg : F} {alg t n key} (hp : E.Pol ak alg t n key) (h : E.Approved ak msg) :
    ∃ I : Finset Nat, I ⊆ range n ∧ I.card = t ∧ 1 ≤ t ∧ ∀ i ∈ I, E.Sig alg (key i) ak msg := by
  obtain ⟨p1, p2, kr, uw, p4, p5⟩ := hp
  obtain ⟨alg', kr', uw', I, h3, h4, h5⟩ := h
  have hc := card_le16 (fun i hi => (h5 i hi).1)
  obtain ⟨rfl, e, rfl, _⟩ := inj4 p4 h4
  obtain rfl := E.cast _ _ (by omega) (by omega) e
  refine ⟨I, fun i hi => ?_, rfl, h3.card_pos, fun i hi => ?_⟩ <;>
    obtain ⟨a, kd, z, b, c⟩ := h5 i hi <;> obtain rfl := KPath_fn (p5 i a) b
  · by_contra g
    exact z (p2 i (by simpa using g))
  · exact c

/-- the policy au approved a message that names entry k's sighash and a mask holding position i -/
def Ledger.Quorum (au : F) (k i : Nat) : Prop := ∃ (s : Finset Nat) (com flo msg : F),
  s ⊆ range ((Λ.B k).n + 1) ∧ i ∈ s ∧ E.Hs .msg [(Λ.B k).m, (maskOf s : F), com, flo] msg ∧
  E.Approved au msg

theorem Ledger.authority {k i o} (hk : k < Λ.N) (hm : (Λ.B k).mint = false) (hi : i ≤ (Λ.B k).n)
    (ho : E.Opens ((Λ.B k).L i) o) : Λ.Quorum o.au k i := by
  obtain ⟨o', _, h⟩ := BundleRel_at (Λ.bunR hk hm)
  obtain ⟨h1, h2⟩ := h i (by omega)
  rw [Opens_unique ho h1]; exact h2

/-- With unforgeable keys: Scr key m s says the holder of key showed sighash m with mask s and signed.
If fewer than t members are corrupt, an uncorrupted member showed (m, s) with i in s. -/
theorem Ledger.quorum_screen {au : F} {k i alg t n key} (hk : k < Λ.N) (hp : E.Pol au alg t n key)
    (bad : Finset Nat) (hb : bad.card < t) (Scr : Nat → F → Finset Nat → Prop)
    (euf : ∀ j msg, j < n → j ∉ bad → E.Sig alg (key j) au msg → ∃ m s com flo, s ⊆ range 250 ∧
      E.Hs .msg [m, (maskOf s : F), com, flo] msg ∧ Scr j m s)
    (hq : Λ.Quorum au k i) : ∃ j s, j < n ∧ j ∉ bad ∧ i ∈ s ∧ Scr j (Λ.B k).m s := by
  obtain ⟨s, com, flo, msg, h1, h2, h3, h4⟩ := hq
  obtain ⟨I, a1, a2, _, a4⟩ := approved_pol hp h4
  obtain ⟨j, hj, hj'⟩ := exists_mem_notMem_of_card_lt_card (s := bad) (t := I) (by omega)
  have hjn := mem_range.1 (a1 hj)
  obtain ⟨m, s', _, _, b1, b2, b3⟩ := euf j msg hjn hj' (a4 j hj)
  obtain ⟨rfl, e, _⟩ := inj4 h3 b2
  have c1 := maskOf_lt h1
  have c2 := maskOf_lt b1
  have c3 : 2^((Λ.B k).n + 1) ≤ 2^244 := Nat.pow_le_pow_right (by norm_num) (Λ.n_le k hk)
  obtain rfl := maskOf_inj (E.cast _ _ (by omega) (by omega) e)
  exact ⟨j, s, hjn, hj', h2, b3⟩

def Ledger.Pub (k i : Nat) (y : F) : Prop := (Λ.B k).base i = y ∨ (Λ.B k).fwd i = y

theorem Ledger.spend_auth {k i n} (hk : k < Λ.N) (hi : i < (Λ.B k).n) (h : Λ.Sp k i n) :
    Λ.Quorum n.ak k i := by
  obtain ⟨_, _, _, ⟨_, ⟨th, _, _, a⟩, _⟩, _⟩ := h
  exact Λ.authority (o := ⟨.sp, th, n.mky, n.ak, n.v⟩) hk (Λ.not_mint hk hi) hi.le a

/-- No theft: any accepted spend of a note with the commitment of h has a quorum of h.ak. -/
theorem Ledger.no_theft {k i n h} (hk : k < Λ.N) (hi : i < (Λ.B k).n) (hs : Λ.Sp k i n)
    (hh : E.NoteOK h) (hc : n.cm = h.cm) : Λ.Quorum h.ak k i :=
  (note_cm (Sp_ok Λ hs) hh hc).1 ▸ Λ.spend_auth hk hi hs

/-- A nullifier of h, of any index, is published only by a spend of h with that quorum. -/
theorem Ledger.no_burn {k i j y h} (hk : k < Λ.N) (hi : i ≤ (Λ.B k).n) (hh : E.NoteOK h)
    (hy : E.Nf h.mky j y) (hp : Λ.Pub k i y) :
    i < (Λ.B k).n ∧ (∃ n, Λ.Sp k i n ∧ n.mky = h.mky) ∧ Λ.Quorum h.ak k i := by
  rcases Λ.kinds hk hi with ⟨l, n, s, a1, a2⟩ | ⟨_, _, _, _, _, _, _, a1, a2, _⟩ |
      ⟨_, _, a0, _, _, _, _, _, _, _, _, a1, a2, _⟩ | ⟨_, a0, _, _, _, _, _, a1, a2⟩
  · have : n.mky = h.mky := by
      rcases hp with rfl | rfl
      · exact Nf_mk a1 hy
      · exact Nf_mk a2 hy
    exact ⟨l, ⟨n, s, this⟩, Λ.no_theft hk l s hh (note_mk (Sp_ok Λ s) hh this).1⟩
  · rcases hp with rfl | rfl
    · exact (xtag a2 hy).elim
    · exact (xtag a1 hy).elim
  · rcases hp with rfl | rfl
    · exact (xtag a2 hy).elim
    · exact (xtag a2 (a0 ▸ hy)).elim
  · rcases hp with rfl | rfl
    · exact (xtag a2 hy).elim
    · exact (xtag a2 (a0 ▸ hy)).elim

/-- The commitment or pad of an output built under au appears only at an output under au. -/
theorem Ledger.out_position {k i a cm pad au v y} (hk : k < Λ.N) (hi : i ≤ (Λ.B k).n)
    (ho : E.OutRel a cm pad au v) (hy : y = cm ∨ y = pad) (hp : Λ.Pub k i y) :
    (Λ.B k).mint = false ∧ ∃ th cm' v', E.Opens ((Λ.B k).L i) ⟨.ou, th, cm', au, v'⟩ ∧
      (y = cm → cm' = cm ∧ v' = v) := by
  obtain ⟨_, _, _, _, b1, b2, _⟩ := ho
  rcases Λ.kinds hk hi with ⟨l, n, s, a1, a2⟩ | ⟨l, au', v', th, _, _, _, a1, a2, a3, _⟩ |
      ⟨_, _, a0, _, _, _, _, _, _, _, _, a1, a2, _⟩ | ⟨_, a0, _, _, _, _, _, a1, a2⟩
  · rcases hp with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact (xtag a1 b2).elim | exact (xtag a1 b1).elim | exact (xtag a2 b2).elim | exact (xtag a2 b1).elim
  · refine ⟨Λ.not_mint hk l, th, (Λ.B k).base i, v', ?_⟩
    rcases hp with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ⟨(inj2 a1 ((inj4 a2 b2).2.2.2 ▸ b1)).2 ▸ a3, fun _ => ⟨rfl, (inj4 a2 b2).2.2.1⟩⟩
    · exact (xtag a2 b1).elim
    · exact (xtag a1 b2).elim
    · exact ⟨(inj2 a1 b1).2 ▸ a3, fun e => by rw [e] at a1; exact (xtag a1 b2).elim⟩
  · have : (Λ.B k).base i = y := by rcases hp with h | h; exact h; exact a0 ▸ h
    subst this
    rcases hy with rfl | rfl
    · exact (xtag a1 ((inj4 a2 b2).2.2.2 ▸ b1)).elim
    · exact (xtag a2 b1).elim
  · have : (Λ.B k).base i = y := by rcases hp with h | h; exact h; exact a0 ▸ h
    subst this
    rcases hy with rfl | rfl
    · exact (xtag a1 ((inj4 a2 b2).2.2.2 ▸ b1)).elim
    · exact (xtag a2 b1).elim

/-- Fee note: cm_F appears only as the fee note of a bundle holding a_F. -/
theorem Ledger.no_block_fee {k i a cmF au fee cap w xw} (hk : k < Λ.N) (hi : i ≤ (Λ.B k).n)
    (hf : E.FeeRel a cmF au fee cap w xw) (hp : Λ.Pub k i cmF) :
    i = (Λ.B k).n ∧ (Λ.B k).L i = a ∧ Λ.Quorum au k i := by
  obtain ⟨th, _, _, fo, _, b1, b2, _⟩ := hf
  rcases Λ.kinds hk hi with ⟨l, n, s, a1, a2⟩ | ⟨l, _, _, _, _, _, _, a1, a2, _⟩ |
      ⟨l, hm, a0, _, _, _, _, _, _, _, _, a1, a2, _⟩ | ⟨_, a0, _, _, _, _, _, a1, a2⟩
  · rcases hp with rfl | rfl
    · exact (xtag a1 b2).elim
    · exact (xtag a2 b2).elim
  · rcases hp with rfl | rfl
    · exact (xtag a1 ((inj4 a2 b2).2.2.2 ▸ b1)).elim
    · exact (xtag a1 b2).elim
  · have : (Λ.B k).base i = cmF := by rcases hp with h | h; exact h; exact a0 ▸ h
    subst this
    have e := (inj4 a2 b2).2.2.2
    exact ⟨l, e, Λ.authority (o := ⟨.fs, th, fo, au, w⟩) hk hm hi (e ▸ b1)⟩
  · have : (Λ.B k).base i = cmF := by rcases hp with h | h; exact h; exact a0 ▸ h
    subst this
    exact (xtag a1 ((inj4 a2 b2).2.2.2 ▸ b1)).elim

/-- Deadline: a descriptor signed with dl is never mined above dl. -/
theorem Ledger.deadline {k i th th0 id au v} {dl : Nat} (hk : k < Λ.N) (hm : (Λ.B k).mint = false)
    (hi : i ≤ (Λ.B k).n) (hd : dl < 2^64) (h1 : E.Hs .th [th0, (dl : F)] th)
    (h2 : E.Hs .sp [th, id, au, v] ((Λ.B k).L i)) : (Λ.B k).t ≤ (Λ.B k).x ∧ (Λ.B k).x ≤ dl := by
  rcases Λ.kinds hk hi with ⟨_, n, s, _⟩ | ⟨_, _, _, _, _, _, _, _, _, a, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, a, _⟩ | ⟨m, _⟩
  · obtain ⟨_, dl', _, ⟨_, ⟨_, _, a1, a2⟩, _, a3, a4, _⟩, _⟩ := s
    have := E.cast _ _ (by omega) (by omega) (inj2 h1 ((inj4 h2 a2).1 ▸ a1)).2
    have := (Λ.live k hk).1; omega
  · exact (xtag h2 a).elim
  · exact (xtag h2 a).elim
  · rw [hm] at m; cases m

/-- Fee cap: under a signed a_F the fee is at most cap, the height at most dl, and the rest goes to the signed owner. -/
theorem Ledger.fee_cap {k i th rcm pk fo au} {cap w dl : Nat} (hk : k < Λ.N) (hm : (Λ.B k).mint = false)
    (hi : i ≤ (Λ.B k).n) (hc : cap ≤ MAXM) (hw : w ≤ MAXM) (hd : dl < 2^64)
    (h1 : E.Hs .fo [rcm, pk, (cap : F), (dl : F)] fo)
    (h2 : E.Hs .fs [th, fo, au, (w : F)] ((Λ.B k).L i)) :
    i = (Λ.B k).n ∧ (Λ.B k).fee ≤ cap ∧ ((Λ.B k).t ≤ (Λ.B k).x ∧ (Λ.B k).x ≤ dl) ∧
      E.Hs .cm [rcm, pk, ((w - (Λ.B k).fee : Nat) : F), (Λ.B k).L i] ((Λ.B k).base i) := by
  rcases Λ.kinds hk hi with ⟨_, n, s, _⟩ | ⟨_, _, _, _, _, _, _, _, _, a, _⟩ |
      ⟨l, _, _, _, cap', w', _, _, _, _, ⟨g, g1, a1⟩, a2, a3, a4, a5, a6⟩ | ⟨m, _⟩
  · obtain ⟨_, _, _, ⟨_, ⟨_, _, _, a2⟩, _⟩, _⟩ := s
    exact (xtag h2 a2).elim
  · exact (xtag h2 a).elim
  · obtain ⟨_, rfl, _, e⟩ := inj4 h2 a2
    obtain ⟨rfl, rfl, e', e2⟩ := inj4 h1 a1
    have x1 := Λ.x_lt k hk
    have x2 := (Λ.live k hk).1
    have x3 : dl = (Λ.B k).x + g := E.cast _ _ (by omega) (by omega) (by rw [e2]; push_cast; rfl)
    obtain rfl := money hw a6 e E
    obtain rfl := money hc (by omega) e' E
    exact ⟨l, a4, by omega, a3⟩
  · rw [hm] at m; cases m

end LatticeNode
#print axioms LatticeNode.Ledger.quorum_screen
#print axioms LatticeNode.Ledger.no_theft
#print axioms LatticeNode.Ledger.no_burn
#print axioms LatticeNode.Ledger.no_block_fee
#print axioms LatticeNode.Ledger.deadline
#print axioms LatticeNode.Ledger.fee_cap
