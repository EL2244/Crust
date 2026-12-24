import Isa.AbiLayout
import Isa.Sym.Bytes
/-! # Soundness of `abiCheck` -/
namespace Isa.Abi
open Isa Core X86

def evalK (env : Env) (β : Nat → W) (rd : Place → W) : Known → W
  | .c v => v
  | .ptr b o => β b + o
  | .code i => env.sym (.code i)
  | .init P => rd P
  | .low P hi => lowWith (rd P) hi
  | .unknown => 0

def OwnOk (g : Sig) (nD : Nat) (P : Place) : Prop := P.own nD = true ∧ P.ok g nD (fun _ => false) = true

theorem OwnOk.ok {g nD P} (h : OwnOk g nD P) (keep) : P.ok g nD keep = true := by
  obtain ⟨h1, h2⟩ := h
  cases P with
  | reg l => rfl
  | cell b k => simp only [Place.own, beq_iff_eq] at h1; simpa [Place.ok, h1] using h2

theorem ownOk_of {g nD P keep} (h1 : Place.own nD P = true) (h2 : P.ok g nD keep = true) : OwnOk g nD P := by
  refine ⟨h1, ?_⟩
  cases P with
  | reg l => rfl
  | cell b k => simp only [Place.own, beq_iff_eq] at h1; simpa [Place.ok, h1] using h2

theorem ownOk_of_false {g nD P} (h2 : Place.ok g nD (fun _ => false) P = true) : OwnOk g nD P := by
  refine ⟨?_, h2⟩
  cases P with
  | reg l => rfl
  | cell b k => rcases ok_cases h2 with ⟨h, _⟩ | ⟨i, a, _, h, _⟩ <;> simp_all [Place.own]

/-- A register or a cell of the stack holds one value. -/
theorem own_is {env p g keep c β x y s P v} (hc : Canon g p keep c) (h8 : g.stack % 8 = 0)
    (ho : OwnOk g p.data.length P) (h : Place.Is env β (c.all p) x y s (P, v)) :
    Val.Is env β x y v (read g p.data.length β s P) := by
  cases P with
  | reg l => exact h
  | cell b k =>
    obtain ⟨w, hv, hw⟩ := h
    have hb : b = p.data.length := by simpa [Place.own] using ho.1
    have hk : 8 * k < g.stack + 8 := by simpa [Place.ok, hb] using ho.2
    have : read g p.data.length β s (.cell b k) = w := by
      apply eq_of_bytes
      intro j hj
      have hs : 8 * k + j < sz g p.data.length b := by simp [sz, hb]; omega
      rw [← cellAt hc (ho.ok keep) hw j hj hs]
      exact (word_byte _ _ _ _ _ hj hs).symm
    rw [this]; exact hv

theorem is_of_read {env p g keep keep' c β x y s P v} (hc : Canon g p keep c)
    (ho : Place.ok g p.data.length keep' P = true) (h : Val.Is env β x y v (read g p.data.length β s P)) :
    Place.Is env β (c.all p) x y s (P, v) := by
  cases P with
  | reg l => exact h
  | cell b k => exact ⟨_, h, cellIs_read s hc ho⟩

theorem read_frame {env p g keep c β x y s s' P} (hc : Canon g p keep c) (hl : Layout env p c β)
    (hp : Contract.Post env p c β x y s s') (ho : Place.ok g p.data.length keep P = true)
    (hn : ∀ v, (P, v) ∉ c.post) : read g p.data.length β s' P = read g p.data.length β s P := by
  cases P with
  | reg l => exact hp.regs l hn
  | cell b k =>
    apply word_congr
    intro j hj hs
    obtain ⟨r, hr, hh⟩ := region_of_ok hc ho hs
    exact frame hl hp hr hh (by rw [show (8 * k + j) / 8 = k by omega]; exact hn)

theorem exists_inputs (c : Contract) (hd : inpsDistinct c.pre = true) (rd : Place → W) :
    ∃ x : List W, ∀ P i, (P, Val.inp i) ∈ c.pre → x.getD i 0 = rd P := by
  have hN : ∀ l : List (Place × Val), ∃ N, ∀ P i, (P, Val.inp i) ∈ l → i < N := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons e r ih =>
      obtain ⟨N, hN⟩ := ih
      refine ⟨N + (e.2.inp?.getD 0) + 1, fun P i hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · simp [Val.inp?]; omega
      · have := hN P i hm; omega
  obtain ⟨N, hN⟩ := hN c.pre
  refine ⟨(List.range N).map fun i => ((c.placeOf i).map rd).getD 0, fun P i hm => ?_⟩
  have := hN P i hm
  simp [List.getD_eq_getElem?_getD, this, placeOf_eq hd hm]

def Agrees (env : Env) (g : Sig) (nD : Nat) (β : Nat → W) (rd : Place → W) (s : State) (k : Place → Known) : Prop :=
  ∀ P, OwnOk g nD P → (k P).clean nD = true → read g nD β s P = evalK env β rd (k P)

theorem lowWith_bit (w hi : W) (k : Nat) (hk : k < 64) :
    (lowWith w hi).getLsbD k = if k < 16 then w.getLsbD k else hi.getLsbD (k - 16) := by
  simp only [lowWith, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, W.ext_bit]
  by_cases h : k < 16 <;> simp [h, hk]

theorem lowWith_lowWith (w a b : W) : lowWith (lowWith w a) b = lowWith w b := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [lowWith_bit _ _ _ hk]
  split <;> rfl

theorem lowWith_small (w : W) (h : w.toNat < 2 ^ 16) : lowWith w 0 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [lowWith_bit _ _ _ hk]
  split
  · rfl
  · have : w.getLsbD k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [this]; simp

theorem known_low {env} {p : Program} {g keep} {c : Contract} {β} {x : List W} {s rd k i hi}
    (hA : Agrees env g p.data.length β rd s k) (hown : ∀ Q, (k Q).clean p.data.length = true → Q.own p.data.length = true)
    (hok : ∀ e ∈ c.pre, Place.ok g p.data.length keep e.1 = true)
    (hx : ∀ P i, (P, Val.inp i) ∈ c.pre → x.getD i 0 = read g p.data.length β s P)
    (hcl : (Contract.known c k (.low i hi)).clean p.data.length = true) :
    lowWith (x.getD i 0) hi = evalK env β rd (c.known k (.low i hi)) := by
  simp only [Contract.known] at hcl ⊢
  cases hQ : c.placeOf i with
  | none => simp [hQ, Known.clean] at hcl
  | some Q =>
    have hm := placeOf_mem hQ
    simp only [hQ, Option.map_some] at hcl ⊢
    have key := fun h => hA Q (ownOk_of (hown Q h) (hok _ hm)) h
    rw [hx Q i hm]
    cases hk : k Q with
    | init P => rw [hk] at hcl key; rw [key hcl]; rfl
    | low P h0 => rw [hk] at hcl key; rw [key hcl]; exact lowWith_lowWith ..
    | _ => simp [hk, Known.clean] at hcl

theorem known_is {env} {p : Program} {g keep} {c : Contract} {β x y s rd k v w}
    (hA : Agrees env g p.data.length β rd s k) (hown : ∀ Q, (k Q).clean p.data.length = true → Q.own p.data.length = true)
    (hok : ∀ e ∈ c.pre, Place.ok g p.data.length keep e.1 = true)
    (hx : ∀ P i, (P, Val.inp i) ∈ c.pre → x.getD i 0 = read g p.data.length β s P)
    (hcl : (Contract.known c k v).clean p.data.length = true) (hv : Val.Is env β x y v w) :
    w = evalK env β rd (c.known k v) := by
  cases v with
  | c v => exact hv
  | ptr b o => exact hv
  | code i => exact hv
  | inp i =>
    simp only [Contract.known] at hcl ⊢
    split at hcl
    · rename_i Q hQ
      have hm := placeOf_mem hQ
      rw [show w = x.getD i 0 from hv, hx Q i hm]
      exact hA Q (ownOk_of (hown Q hcl) (hok _ hm)) hcl
    · simp [Known.clean] at hcl
  | out j => simp [Contract.known, Known.clean] at hcl
  | any => simp [Contract.known, Known.clean] at hcl
  | low i hi => exact (show w = _ from hv).trans (known_low hA hown hok hx hcl)

theorem agrees_after {env p g keep c β x y s s' rd k} (hc : Canon g p keep c) (h8 : g.stack % 8 = 0)
    (hl : Layout env p c β) (hp : Contract.Post env p c β x y s s')
    (hA : Agrees env g p.data.length β rd s k) (hown : ∀ Q, (k Q).clean p.data.length = true → Q.own p.data.length = true)
    (hok : ∀ e ∈ c.pre, Place.ok g p.data.length keep e.1 = true)
    (hx : ∀ P i, (P, Val.inp i) ∈ c.pre → x.getD i 0 = read g p.data.length β s P) :
    Agrees env g p.data.length β rd s' (c.after k) := by
  intro P ho hcl
  unfold Contract.after at hcl ⊢
  split at hcl
  · rename_i v hv
    exact known_is hA hown hok hx hcl (own_is hc h8 ho (hp.places _ (lookup_mem hv)))
  · rename_i hv
    rw [read_frame hc hl hp (ho.ok keep) (lookup_none hv)]
    exact hA P ho hcl

theorem pre1_is {env : Env} {p : Program} {g : Sig} {s : State} {e} (hs : g.Pre env p s) (he : e ∈ g.pre1 p.data.length) :
    ∃ l v, e = (Place.reg l, v) ∧ v.inp? = none ∧
      ∀ x y, Val.Is env (beta env p.data.length g.stack (g.addrs s.reg)) x y v (s.reg l) := by
  simp only [Sig.pre1, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    Option.mem_toList, List.mem_flatMap] at he
  rcases he with rfl | ⟨i, hi, rfl⟩ | ⟨v, hv, rfl | ⟨k, hk, rfl⟩⟩
  · exact ⟨_, _, rfl, rfl, fun _ _ => by simp only [Val.Is]; rw [beta_stack, Sig.floor, BitVec.sub_add_cancel]⟩
  · exact ⟨_, _, rfl, rfl, fun _ _ => by simp only [Val.Is]; rw [beta_arg g _ hi]; simp⟩
  · exact ⟨_, _, rfl, rfl, fun _ _ => (hs.mxcsr.2 v hv).1⟩
  · exact ⟨_, _, rfl, rfl, fun _ _ => (hs.mxcsr.2 v hv).2 k hk⟩

theorem atCall_cases (g : Sig) (nD : Nat) (P : Place) :
    g.atCall nD P = .init P ∨ ∃ v, (P, v) ∈ g.pre1 nD ∧ (g.atCall nD P).clean nD = true ∧
      ∀ env β rd x y w, Val.Is env β x y v w → w = evalK env β rd (g.atCall nD P) := by
  unfold Sig.atCall
  split
  · rename_i b o h; exact .inr ⟨_, lookup_mem h, rfl, fun _ _ _ _ _ _ h => h⟩
  · rename_i v h; exact .inr ⟨_, lookup_mem h, rfl, fun _ _ _ _ _ _ h => h⟩
  · exact .inl rfl

theorem safe_of {env p} {g : Sig} {s keep c e} (h : g.Pre env p s) (hc : Canon g p keep c)
    (hl : Layout env p c (beta env p.data.length g.stack (g.addrs s.reg)))
    (he : Event.Safe (beta env p.data.length g.stack (g.addrs s.reg)) (c.all p) e) : g.Safe env p s.reg e := by
  by_cases h0 : e.size = 0
  · exact .inl h0
  rcases he with he | ⟨r, hr, o, h1, h2, h3, h4⟩
  · exact .inl he
  have ha := addr_toNat (hl.nowrap r hr) (show o < r.hi by omega)
  rw [← h3] at ha
  have hf := floor_toNat h
  have hs := h.stackRoom
  right
  rcases hc.casesAll hr with ⟨j, d, hd, rfl⟩ | rfl | rfl | ⟨i, a, hi, hka, rfl⟩
  · simp only [beta_data (lt_of_getElem? hd)] at *
    refine .inr (.inr ⟨by simpa using h4, .inr ⟨j, d, hd, ?_⟩⟩); omega
  · simp only [beta_stack] at *; left; omega
  · simp only [beta_stack] at *
    refine .inr (.inr ⟨by simpa using h4, .inl ?_⟩); omega
  · simp only [beta_arg g _ (lt_of_getElem? hi)] at *
    refine .inr (.inl ⟨i, a, hi, ?_, h4⟩); omega

theorem mem_post {env p} {g : Sig} {s : State} {keep c x y s1 s2} (hc : Canon g p keep c)
    (hl : Layout env p c (beta env p.data.length g.stack (g.addrs s.reg)))
    (hp : Contract.Post env p c (beta env p.data.length g.stack (g.addrs s.reg)) x y s1 s2) (a : W) :
    s2.mem a = s1.mem a ∨ Within a (g.floor s.reg) g.stack ∨
      ∃ i b, g.args[i]? = some b ∧ b.out = true ∧ Within a (s.reg (argReg i)) b.size := by
  rcases hp.mem a with h | ⟨r, hr, hw, o, ⟨_, h1, h2⟩, rfl, _⟩
  · exact .inl h
  have ha := addr_toNat (hl.nowrap r (List.mem_append_right _ hr)) h2
  right
  rcases hc.cases hr with rfl | rfl | ⟨i, b, hi, hka, rfl⟩
  · left; simp only [Within, ha, beta_stack] at *; omega
  · simp at hw
  · right; refine ⟨i, b, hi, hw, ?_⟩
    simp only [Within, ha, beta_arg g _ (lt_of_getElem? hi)] at *; omega

/-- The bytes of the buffers, from words that their cells hold. -/
theorem bufs_eq {env : Env} {p : Program} {g : Sig} {reg : Loc → W} {m : Mem} {out : Bool} {l x y}
    (h : ∀ i a, g.args[i]? = some a → a.out = out → ∀ k j, j < 8 → 8 * k + j < a.size →
      m (addr (beta env p.data.length g.stack (g.addrs reg)) (p.data.length + 1 + i) (8 * k + j)) =
        byteOf [((l.lookup (.cell (p.data.length + 1 + i) k)).getD .any).word x y] j) :
    g.bufs out reg m = cellBytes x y (g.cells p.data.length out l) := by
  simp only [Sig.bufs, cellBytes, Sig.cells, List.map_map]
  apply List.map_congr_left
  rintro ⟨a, i⟩ hm
  simp only [List.mem_filter, List.mem_zipIdx_iff_getElem?, beq_iff_eq] at hm
  simp only [Mem.bytes, bytesOf, Function.comp]
  apply List.map_congr_left
  intro o ho
  simp only [List.mem_range] at ho
  have := h i a hm.1 hm.2 (o / 8) (o % 8) (by omega) (by omega)
  rw [show 8 * (o / 8) + o % 8 = o by omega, addr, beta_arg g _ (lt_of_getElem? hm.1)] at this
  rw [this, byteOf_cell _ o]
  have : o / 8 < (a.size + 7) / 8 := by omega
  simp [List.getD_eq_getElem?_getD, this]

theorem cells_all {g : Sig} {nD out l} {q : Val → Bool} (h : (g.cells nD out l).all (·.1.all q) = true)
    {i a k} (ha : g.args[i]? = some a) (ho : a.out = out) (hk : 8 * k < a.size) :
    q ((l.lookup (.cell (nD + 1 + i) k)).getD .any) = true := by
  simp only [Sig.cells, List.all_eq_true, List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?] at h
  exact h _ ⟨(a, i), ⟨ha, by simpa using ho⟩, rfl⟩ _ (List.mem_map.2 ⟨k, by simp; omega, rfl⟩)

/-- The registers and the stack at the call, as a way to read places. -/
def rd0 (g : Sig) (reg : Loc → W) (stk : List Byte) : Place → W
  | .reg l => reg l
  | .cell _ k => Mem.word (fun a => stk.getD a.toNat 0) 0 (g.stack + 8) k

theorem rd0_eq {env p} {g : Sig} {s P} (h : g.Pre env p s) (ho : Place.own p.data.length P = true) :
    read g p.data.length (beta env p.data.length g.stack (g.addrs s.reg)) s P =
      rd0 g s.reg (s.mem.bytes (g.floor s.reg) (g.stack + 8)) P := by
  cases P with
  | reg l => rfl
  | cell b k =>
    have hb : b = p.data.length := by simpa [Place.own] using ho
    subst hb
    simp only [read, rd0, sz, ite_true, beta_stack]
    apply word_congr
    intro j hj hs
    have := h.stackRoom
    have : (8 * k + j) % 18446744073709551616 = 8 * k + j := by omega
    simp [Mem.bytes, List.getD_eq_getElem?_getD, this, hs]

theorem evalK_clean {env β nD rd rd' K} (h : ∀ P, Place.own nD P = true → rd P = rd' P) (hc : Known.clean nD K = true) :
    evalK env β rd K = evalK env β rd' K := by
  cases K <;> simp_all [evalK, Known.clean]

/-- `SysV` for the calls whose stack pointer is `r` modulo `m`. -/
def SysVAt (env : Env) (p : Program) (g : Sig) (spec : List (List Byte) → W → List (List Byte) → Prop) (m r : Nat) : Prop :=
  ∃ (trace : List W → List Event) (regs : (Loc → W) → List Byte → Loc → W)
    (stack : (Loc → W) → List Byte → List Byte),
    ∀ s u, g.Pre env p s → (s.reg rsp).toNat % m = r →
      ∃ n s', run env n u s = some (s', trace (g.addrs s.reg)) ∧
        g.Post s s' ∧
        spec (g.bufs false s.reg s.mem) (s'.reg rax) (g.bufs true s.reg s'.mem) ∧
        (∀ e ∈ trace (g.addrs s.reg), g.Safe env p s.reg e) ∧
        (g.clears = true →
          (∀ l, l ≠ rax → s'.reg l = regs s.reg (s.mem.bytes (g.floor s.reg) (g.stack + 8)) l) ∧
          s'.mem.bytes (g.floor s.reg) g.stack = stack s.reg (s.mem.bytes (g.floor s.reg) (g.stack + 8)))

theorem word_of_is {env β x y v w} (h : Val.Is env β x y v w) : Val.Word x y v w := by
  cases v <;> simp_all [Val.Is, Val.Word]

theorem word_of_pure {env β x y v w} (h : Val.Is env β x y v w) (hp : v.pure = true) : w = v.word x y := by
  cases v <;> simp_all [Val.Is, Val.word, Val.pure]

theorem word_data {x y v w} (h : Val.Word x y v w) : Val.Word x y v.data w := by
  unfold Val.data; split
  · exact h
  · trivial

/-- Two valid summaries that pass `abiCheck` and give `spec` on words give `SysVAt`: the calling convention, and clearing if the signature asks for it. -/
theorem sysVAt_of_check {env p g spec m r c1 c2 f1 f2 P1 P2 n}
    (h1 : Valid env p c1 f1 P1) (h2 : Valid env p c2 f2 P2)
    (hc : abiCheck g p.data.length m r c1 c2 = true)
    (hw : WordSpec (wiring g p.data.length c1 c2 n) f1 f2 P1 P2 spec) : SysVAt env p g spec m r := by
  simp only [abiCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h8⟩, hen⟩, hex⟩, hr1⟩, hr2⟩, hp1⟩, hp2⟩, hal⟩, hd1⟩, hd2⟩, hpre1⟩, hpost1⟩, hpre2⟩, hpost2⟩, hret⟩, hrsp⟩, hsaved⟩, hclean⟩, hin⟩, hout⟩, hcount⟩ := hc
  obtain ⟨T1, h1⟩ := h1
  obtain ⟨T2, h2⟩ := h2
  let B := fun ad => beta env p.data.length g.stack ad
  let k2 := c2.after (c1.after (g.atCall p.data.length))
  refine ⟨fun ad => T1 (B ad) [] ++ T2 (B ad) [],
    fun reg stk l => evalK env (B (g.addrs reg)) (rd0 g reg stk) (k2 (.reg l)),
    fun reg stk => (List.range g.stack).map fun o =>
      byteOf [evalK env (B (g.addrs reg)) (rd0 g reg stk) (k2 (.cell p.data.length (o / 8)))] (o % 8), ?_⟩
  intro s u hs hr
  have hc1 : Canon g p (fun a => !a.out) c1 := hr1
  have hc2 : Canon g p (fun a => a.out || !g.alias) c2 := hr2
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_append] at hal hpre1 hpost1 hpre2 hpost2 hsaved hclean
  have hl1 := layout hs hc1 (by simp_all) hr (fun a ha => by have := hal a (.inl ha); exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩)
  have hl2 := layout hs hc2 (by intro a b _ _ h; simpa using h) hr (fun a ha => by have := hal a (.inr ha); exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩)
  let β := beta env p.data.length g.stack (g.addrs s.reg)
  have hβ : β = beta env p.data.length g.stack (g.addrs s.reg) := rfl
  rw [← hβ] at hl1 hl2
  have hdata : DataIn p β s.mem := by
    intro j d hd o ho
    rw [addr, hβ, beta_data (lt_of_getElem? hd)]
    exact (hs.data j d hd).2.2.1 o ho
  -- the first part
  obtain ⟨x1, hx1⟩ := exists_inputs c1 hd1 (read g p.data.length β s)
  have hPre1 : c1.Pre env p β x1 s := by
    refine ⟨by rw [hen]; exact hs.rip, hdata, ?_⟩
    rintro ⟨P, v⟩ he
    obtain ⟨hok, hv | hv⟩ := hpre1 _ he
    · cases v <;> simp [Val.inp?] at hv
      exact is_of_read hc1 hok (hx1 _ _ he).symm
    · obtain ⟨l, v', h, -, h'⟩ := pre1_is hs (List.mem_of_elem_eq_true hv)
      cases h; exact h' _ _
  obtain ⟨hP1, hw⟩ := hw x1
  obtain ⟨n1, s1, hrun1, hPost1, hsafe1⟩ := h1 β x1 s u hl1 hPre1 hP1
  have hA0 : Agrees env g p.data.length β (read g p.data.length β s) s (g.atCall p.data.length) := by
    intro P _ _
    rcases atCall_cases g p.data.length P with h | ⟨v, hm, -, h⟩
    · rw [h]; rfl
    · obtain ⟨l, v', h1, -, h2⟩ := pre1_is hs hm
      cases h1; exact h _ _ _ [] [] _ (h2 _ _)
  have hown0 : ∀ Q, (g.atCall p.data.length Q).clean p.data.length = true → Q.own p.data.length = true := by
    intro Q hQ
    rcases atCall_cases g p.data.length Q with h | ⟨v, hm, -⟩
    · rw [h] at hQ; exact hQ
    · obtain ⟨l, v', h1, _⟩ := pre1_is hs hm
      cases h1; rfl
  have hA1 := agrees_after hc1 h8 hl1 hPost1 hA0 hown0 (fun e he => (hpre1 e he).1) hx1
  have hown1 : ∀ Q, (c1.after (g.atCall p.data.length) Q).clean p.data.length = true → Q.own p.data.length = true := by
    intro Q hQ
    unfold Contract.after at hQ
    split at hQ
    · rename_i v hv; exact (ownOk_of_false (hpost1 _ (lookup_mem hv))).1
    · exact hown0 Q hQ
  -- the second part
  obtain ⟨x2, hx2⟩ := exists_inputs c2 hd2 (read g p.data.length β s1)
  have hdata1 : DataIn p β s1.mem := by
    intro j d hd o ho
    have hm : (⟨j, 0, d.size, false⟩ : Region) ∈ c1.all p := by
      have := dataRegions_mem (k := 0) hd
      rw [Nat.zero_add] at this
      exact List.mem_append_left _ this
    rw [frame hl1 hPost1 hm ⟨rfl, by simp, ho⟩]
    · exact hdata j d hd o ho
    · intro v hv
      have := (ownOk_of_false (hpost1 _ hv)).1
      have := lt_of_getElem? hd
      simp [Place.own] at *; omega
  have hPre2 : c2.Pre env p β x2 s1 := by
    refine ⟨by have := hPost1.rip; rw [hex] at this; exact this, hdata1, ?_⟩
    rintro ⟨P, v⟩ he
    obtain ⟨hok, hv | ⟨⟨ho, hcl⟩, hv⟩⟩ := hpre2 _ he
    · cases v <;> simp [Val.inp?] at hv
      exact is_of_read hc2 hok (hx2 _ _ he).symm
    · apply is_of_read hc2 hok
      simp only at hv hcl
      cases v with
      | inp i => exact (hx2 _ _ he).symm
      | out j => simp [Contract.known, Known.clean] at hcl
      | any => trivial
      | low i hi =>
        have := hA1 P (ownOk_of ho hok) (by rw [← hv]; exact hcl)
        rw [← hv, ← known_low hA1 hown1 (fun e he => (hpre2 e he).1) hx2 hcl] at this; exact this
      | _ =>
        have := hA1 P (ownOk_of ho hok) (by rw [← hv]; exact hcl)
        rw [← hv] at this; exact this
  have hwire : ∀ i, (wire g p.data.length c1 c2 i).Word x1 (f1 x1) (x2.getD i 0) := by
    intro i
    unfold wire
    split
    · trivial
    · rename_i P hP
      have hm := placeOf_mem hP
      rw [hx2 P i hm]
      split
      · rename_i hcond
        split
        · rename_i v hv
          have hv := lookup_mem hv
          exact word_of_is (own_is hc1 h8 (ownOk_of_false (hpost1 _ hv)) (hPost1.places _ hv))
        · rename_i hn
          cases hv : c1.pre.lookup P with
          | none => trivial
          | some v =>
            have hv := lookup_mem hv
            rw [read_frame hc1 hl1 hPost1 (hpre1 _ hv).1 (lookup_none hn)]
            rcases (hpre1 _ hv).2 with h | h
            · cases v <;> simp [Val.inp?] at h
              exact (hx1 _ _ hv).symm
            · obtain ⟨l, v', h, -, h'⟩ := pre1_is hs (List.mem_of_elem_eq_true h)
              cases h; exact word_of_is (h' _ _)
      · trivial
  obtain ⟨hP2, hw⟩ := hw x2 fun i => by
    by_cases hi : i < n
    · simpa [wiring, List.getD_eq_getElem?_getD, hi] using word_data (hwire i)
    · simp [wiring, List.getD_eq_getElem?_getD, hi, Val.Word]
  obtain ⟨n2, s2, hrun2, hPost2, hsafe2⟩ := h2 β x2 s1 (fun t => u (t + n1)) hl2 hPre2 hP2
  have hA2 := agrees_after hc2 h8 hl2 hPost2 hA1 hown1 (fun e he => (hpre2 e he).1) hx2
  rw [hp1] at hrun1 hsafe1
  rw [hp2] at hrun2 hsafe2
  have hcl2 : g.clears = true → ∀ P, OwnOk g p.data.length P → P ≠ .reg rax → (k2 P).clean p.data.length = true := by
    intro hg P ho hne
    have hclean := hclean.resolve_left (by simp [hg])
    cases e2 : c2.post.lookup P with
    | some v =>
      rcases hclean.2 _ (lookup_mem e2) with (h | h) | h
      · simp [ho.1] at h
      · exact absurd h hne
      · simpa only [k2, Contract.after, e2] using h
    | none =>
      cases e1 : c1.post.lookup P with
      | some v =>
        rcases hclean.1 _ (lookup_mem e1) with (h | h) | h
        · simp [ho.1] at h
        · exact absurd h hne
        · exact h
      | none =>
        simp only [k2, Contract.after, e1, e2]
        rcases atCall_cases g p.data.length P with h | ⟨v, _, h, _⟩
        · rw [h]; exact ho.1
        · exact h
  have hreg : ∀ l, OwnOk g p.data.length (.reg l) := fun l => ⟨rfl, rfl⟩
  have hfin : g.clears = true → ∀ P, OwnOk g p.data.length P → P ≠ .reg rax → read g p.data.length β s2 P =
      evalK env β (rd0 g s.reg (s.mem.bytes (g.floor s.reg) (g.stack + 8))) (k2 P) := by
    intro hg P ho hne
    rw [hA2 P ho (hcl2 hg P ho hne)]
    exact evalK_clean (fun Q hQ => rd0_eq hs hQ) (hcl2 hg P ho hne)
  have hf := floor_toNat hs
  have hroom := hs.stackRoom
  have hfl : g.floor s.reg + BitVec.ofNat 64 g.stack = s.reg rsp := by rw [Sig.floor, BitVec.sub_add_cancel]
  refine ⟨n1 + n2, s2, run_append env n1 n2 u s s1 s2 _ _ hrun1 hrun2, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, fun hg => ⟨?_, ?_⟩⟩
  · rw [known_is hA1 hown1 (fun e he => (hpre2 e he).1) hx2 (by rw [hret]; simp [Known.clean, Place.own]) hPost2.rip, hret]
    simp only [evalK, read, Mem.word, sz, ite_true, hβ, beta_stack]
    rw [show 8 * (g.stack / 8) = g.stack by omega, hfl]
    simp
  · have := hA2 (.reg rsp) (hreg _) (by rw [hrsp]; rfl)
    rw [hrsp] at this
    simp only [read, evalK, hβ, beta_stack] at this
    rw [this, ← hfl, BitVec.ofNat_add, BitVec.add_assoc]; rfl
  · intro l hl
    rcases hl with hl | hl
    rotate_left
    · have no : ∀ v, (Place.reg l, v) ∉ c1.post ++ c2.post := fun v hv => by
        have := List.all_eq_true.1 hcount _ hv
        exact absurd (of_decide_eq_true this) (Nat.not_lt.2 hl)
      rw [hPost2.regs l fun v hv => no v (List.mem_append_right _ hv),
        hPost1.regs l fun v hv => no v (List.mem_append_left _ hv)]
    rcases hsaved l hl with e | ⟨⟨hg, e0⟩, e⟩
    · have cl : (g.atCall p.data.length (.reg l)).clean p.data.length = true := by
        rcases atCall_cases g p.data.length (.reg l) with h | ⟨v, _, h, _⟩
        · rw [h]; rfl
        · exact h
      have := hA2 (.reg l) (hreg _) (by rw [e]; exact cl)
      rw [e] at this; exact this.trans (hA0 (.reg l) (hreg _) cl).symm
    · have := hA2 (.reg l) (hreg _) (by rw [e]; rfl)
      rw [e] at this
      subst e0
      exact this.trans (lowWith_small _ (hs.mxcsr.1 hg))
  · intro a
    rcases mem_post hc2 hl2 hPost2 a with e2 | e2
    · rw [e2]; exact mem_post hc1 hl1 hPost1 a
    · exact .inr e2
  · rw [bufs_eq (env := env) (p := p) (l := c1.pre) (x := x1) (y := []), bufs_eq (env := env) (p := p) (l := c2.post) (x := x2) (y := f2 x2)]
    · apply hw
      apply word_data
      cases e : c2.post.lookup (.reg rax) with
      | none => trivial
      | some v => exact word_of_is (hPost2.places _ (lookup_mem e))
    · intro i a ha ho k j hj hk
      have hq := cells_all hout ha ho (show 8 * k < a.size by omega)
      cases e : c2.post.lookup (.cell (p.data.length + 1 + i) k) with
      | none => simp [e, Val.pure] at hq
      | some v =>
        rw [e] at hq
        obtain ⟨w, hv, hw⟩ := hPost2.places _ (lookup_mem e)
        have hok : Place.ok g p.data.length (fun a => a.out || !g.alias) (.cell (p.data.length + 1 + i) k) = true := by
          have : ¬ (p.data.length + 1 + i = p.data.length) := by omega
          simp [Place.ok, this, ha, ho]; omega
        rw [cellAt hc2 hok hw j hj (by rw [sz_arg ha]; exact hk), word_of_pure hv hq]; rfl
    · intro i a ha ho k j hj hk
      have hq := cells_all hin ha ho (show 8 * k < a.size by omega)
      cases e : c1.pre.lookup (.cell (p.data.length + 1 + i) k) with
      | none => simp [e, Val.inp?] at hq
      | some v =>
        rw [e] at hq
        cases v <;> simp [Val.inp?] at hq
        simp only [Option.getD_some, Val.word]
        rw [hx1 _ _ (lookup_mem e)]
        exact word_byte _ _ _ _ _ hj (by rw [sz_arg ha]; exact hk)
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact safe_of hs hc1 hl1 (hsafe1 e he)
    · exact safe_of hs hc2 hl2 (hsafe2 e he)
  · intro l hl
    exact hfin hg (.reg l) (hreg l) (by simpa using hl)
  · simp only [Mem.bytes]
    apply List.map_congr_left
    intro o ho
    simp only [List.mem_range] at ho
    have hok : OwnOk g p.data.length (.cell p.data.length (o / 8)) := ⟨by simp [Place.own], by simp [Place.ok]; omega⟩
    have := hfin hg _ hok (by simp)
    simp only [Mem.bytes] at this
    rw [← this]
    have := word_byte s2.mem (β p.data.length) (sz g p.data.length p.data.length) (o / 8) (o % 8) (by omega) (by simp [sz]; omega)
    rw [show 8 * (o / 8) + o % 8 = o by omega] at this
    rw [← beta_stack (env := env) (nD := p.data.length)]
    exact this

/-- The cases of the stack pointer modulo `m` together give the statement. -/
theorem sysV_of_cases {env p g spec} (m : Nat) (hm : m % 16 = 0) (h0 : 0 < m)
    (h : ∀ r, r < m → r % 16 = 8 → SysVAt env p g spec m r) : SysV env p g spec := by
  have h' : ∀ r, ∃ (trace : List W → List Event) (regs : (Loc → W) → List Byte → Loc → W)
      (stack : (Loc → W) → List Byte → List Byte), r < m → r % 16 = 8 → _ := fun r => by
    by_cases hr : r < m ∧ r % 16 = 8
    · obtain ⟨a, b, c, H⟩ := h r hr.1 hr.2
      exact ⟨a, b, c, fun _ _ => H⟩
    · exact ⟨fun _ => [], fun _ _ _ => 0, fun _ _ => [], fun h1 h2 => absurd ⟨h1, h2⟩ hr⟩
  obtain ⟨T, h'⟩ := Classical.skolem.1 h'
  obtain ⟨R, h'⟩ := Classical.skolem.1 h'
  obtain ⟨K, H⟩ := Classical.skolem.1 h'
  refine ⟨fun ad => T ((ad.getD 0 0).toNat % m) ad, fun reg => R ((reg rsp).toNat % m) reg,
    fun reg => K ((reg rsp).toNat % m) reg, fun s u hs => ?_⟩
  refine H ((s.reg rsp).toNat % m) (Nat.mod_lt _ h0) ?_ s u hs rfl
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hm)]; exact hs.align

/-- The empty first part, for functions whose outputs do not overlap their inputs. -/
theorem valid_skip {env p} {c : Contract} (h : (c.post == [] && c.exit == .code c.entry) = true) :
    Valid env p c (fun _ => []) (fun _ => True) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨fun _ _ => [], fun β x s u _ hp _ => ⟨0, s, rfl, ⟨?_, ?_, fun _ _ => rfl, fun _ => .inl rfl⟩, by simp⟩⟩
  · rw [h.2]; exact hp.rip
  · simp [h.1]

theorem run_length {env n u s s' t} (h : run env n u s = some (s', t)) : t.length = n := by
  induction n generalizing u s t with
  | zero => simp [run] at h; simp [← h.2]
  | succ n ih =>
    simp only [run] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i hr; simp at h; obtain ⟨rfl, rfl⟩ := h; simp [ih hr]

end Isa.Abi

namespace Isa
open Core X86

/-- Constant time as a statement on two runs: calls of a `SysV` function with the same stack pointer and
pointer arguments run the same number of steps with the same instruction addresses, memory addresses and leaked operands,
whatever the buffers, the other registers and the rest of memory hold. -/
theorem SysV.two_runs {env p g spec} (h : SysV env p g spec) {s t : State} (u v) (hs : g.Pre env p s) (ht : g.Pre env p t)
    (ha : g.addrs s.reg = g.addrs t.reg) :
    ∃ n s' t' tr, run env n u s = some (s', tr) ∧ run env n v t = some (t', tr) ∧ g.Post s s' ∧ g.Post t t' := by
  obtain ⟨T, R, K, h⟩ := h
  obtain ⟨n, s', h1, h2, -⟩ := h s u hs
  obtain ⟨k, t', h3, h4, -⟩ := h t v ht
  have : n = k := by rw [← Abi.run_length h1, ← Abi.run_length h3, ha]
  subst this
  exact ⟨n, s', t', _, h1, ha ▸ h3, h2, h4⟩

/-- Nothing is left behind: two calls of a `SysV` function that clears, if they begin with the same registers and stack, end with
the same registers (but for the status) and the same stack, whatever their buffers hold. -/
theorem SysV.nothing_left {env p g spec} (h : SysV env p g spec) (hg : g.clears = true) {s t : State} (u v) (hs : g.Pre env p s) (ht : g.Pre env p t)
    (hr : s.reg = t.reg) (hm : s.mem.bytes (g.floor s.reg) (g.stack + 8) = t.mem.bytes (g.floor s.reg) (g.stack + 8)) :
    ∃ n s' t' tr, run env n u s = some (s', tr) ∧ run env n v t = some (t', tr) ∧ g.Post s s' ∧ g.Post t t' ∧
      (∀ l, l ≠ rax → s'.reg l = t'.reg l) ∧
      s'.mem.bytes (g.floor s.reg) g.stack = t'.mem.bytes (g.floor s.reg) g.stack := by
  obtain ⟨T, R, K, h⟩ := h
  obtain ⟨n, s', h1, h2, -, -, h5⟩ := h s u hs
  obtain ⟨k, t', h3, h4, -, -, h7⟩ := h t v ht
  obtain ⟨h5, h6⟩ := h5 hg
  obtain ⟨h7, h8⟩ := h7 hg
  have : n = k := by rw [← Abi.run_length h1, ← Abi.run_length h3, hr]
  subst this
  rw [← hr] at h3 h7 h8
  exact ⟨n, s', t', _, h1, h3, h2, h4, fun l hl => by rw [h5 l hl, h7 l hl, hm], by rw [h6, h8, hm]⟩

theorem SysV.mono {env p g} {a b : List (List Byte) → W → List (List Byte) → Prop} (h : SysV env p g a)
    (hab : ∀ i st o, a i st o → b i st o) : SysV env p g b := by
  obtain ⟨T, R, K, h⟩ := h
  refine ⟨T, R, K, fun s u hs => ?_⟩
  obtain ⟨n, s', h1, h2, h3, h4⟩ := h s u hs
  exact ⟨n, s', h1, h2, hab _ _ _ h3, h4⟩

end Isa

