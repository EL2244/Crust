import FlatLedger.CallRanges
import MainLines.Statements
/-! The join to the compiled proof system: the ledger game meets the game definition, its events are witnessed, and the compiler's theorem gives the safety theorem. -/
open Classical TapeTheorems
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace FlatLedger
open Par
variable {S : Sys} {W₀ : Type}

/-- A repeated form would repeat a name still tested. -/
theorem Par.Valid.forms {W : Type} {P : Par W} {len : ℕ} {ch : List P.Mined} (V : Valid len ch) :
    ch.Pairwise fun x y => x.f ≠ y.f := by
  refine ((List.pairwise_flatMap.mp V.names).2.imp_of_mem fun {x y} hx hy h e => ?_)
  have ok := V.each x hx
  have n0 : 0 < x.f.sd.n := by have := ok.shape; omega
  have ps := h (x.slot 0) (List.mem_map_of_mem (List.mem_range.mpr n0)) (y.slot 0)
    (List.mem_map_of_mem (List.mem_range.mpr (e ▸ n0)))
  rcases era_window (P := P) ok.since ok.till with c | c
  · exact ps.1 (by simp [filed, Mined.slot, ← e, c])
  · exact ps.2 (by simp [filed, Mined.slot, ← e, c.1, c.2])

/-- The main line of the safety game, for a system S of compiled proofs and a ledger P on the same h. -/
structure Play (S : Sys) {W₀ : Type} (P : Par W₀) (t : Tree S.Query S.Ans) where
  /-- the one function h; tagged calls IN RANGE are encoded injectively as its inputs; a collision in a proof's tree is one of h -/
  Str : Type
  h : Str → W₀
  enc : P.Cl → Str
  G : Fm P
  enc_inj : ∀ a b, G.In a → G.In b → enc a = enc b → a = b
  h_eq : ∀ c, G.In c → P.h c = h (enc c)
  emb : S.Str × S.Str → Str × Str
  emb_ok : ∀ x, Coll S.h x → Coll h (emb x)
  /-- parsing of statements, ports, witnesses; no labels -/
  stm : S.Stmt → P.Stmt
  port : S.Port → P.Ports
  wit : S.Wit → P.Wit
  nolab : ∀ ty, S.lab ty = none
  fresh : ∀ H, ((t.qlog H).map Prod.fst).Nodup
  Acc : t.Run → Prop
  Reader : t.Run → Prop
  /-- a G-digest of a part of a statement clashes; off this event queries are read with the parts written out -/
  Clash : t.Run → Prop
  /-- chain, accounts, log, named openings; ports are the reader's -/
  view : t.Run → View P
  claims : t.Run → List P.Opening
  claims_named : ∀ H, claims H ⊆ (view H).named
  Rev : t.Run → ℕ → Prop
  job : t.Run → Job P
  proofs : t.Run → List S.Proof
  /-- rows imply the relation, on fields of fixed width -/
  rows : ∀ H, Acc H → Reader H ∧ ¬ Clash H → ∀ π ∈ proofs H, ∀ w, π.Witness w →
    Rel (stm π.x) (port π.y) (wit w) ∧ (wit w).Rng (stm π.x).f
  /-- the validator's native rules, Tr, and Approve's tests -/
  native : ∀ H, Acc H → Valid (view H).len (view H).ch
  tr : ∀ H, Acc H → Tr (view H).ch
  approved : ∀ H, ∀ z ∈ (view H).lg, z.2.Ok
  ranged : ∀ H, Acc H → (view H).Rng G
  /-- Derive accepted each record on the statement that the validator computes, nothing is programmed, and the
  reader returned bodies that pass Check and Tie -/
  read : ∀ H, Acc H → Reader H ∧ ¬ Clash H → List.Forall₂ (fun x π => stm π.x = stmt (view H).ch x.1.f ∧ port π.y = x.2 ∧
    π.trace ⊆ t.qlog H ∧ π.β = none ∧ π.Check ∧ Tie x.1.f x.2) (view H).items (proofs H)

theorem forall₂_right {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m) :
    ∀ b ∈ m, ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a, ha, r⟩ := ih b hb; exact ⟨a, List.mem_cons_of_mem _ ha, r⟩
theorem forall₂_left {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m) :
    ∀ a ∈ l, ∃ b ∈ m, R a b := forall₂_right (R := flip R) h.flip

namespace Play
variable {P : Par W₀} {t : Tree S.Query S.Ans} (Y : Play S P t)

/-- All mined forms are selected. -/
noncomputable def game : Game S t where
  fresh := Y.fresh
  Acc := Y.Acc
  Reader H := Y.Reader H ∧ ¬ Y.Clash H
  Sel H := (Y.proofs H).toFinset
  check H a r π h := by obtain ⟨_, _, z⟩ := forall₂_right (Y.read H a r) π (List.mem_toFinset.mp h); exact z.2.2.2.2.1
  derive H a r π h := by obtain ⟨_, _, z⟩ := forall₂_right (Y.read H a r) π (List.mem_toFinset.mp h); exact z.2.2.1
  firsts H a r π h π' h' e := by
    have m : (Y.proofs H).map (fun π => (Y.stm π.x).f) = (Y.view H).ch.map (·.f) := by
      rw [View.ch, List.map_map]
      refine List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr ?_)
      exact (Y.read H a r).flip.imp fun π x z => by rw [z.1]; rfl
    have nd : ((Y.proofs H).map fun π => (Y.stm π.x).f).Nodup := m ▸ List.pairwise_map.mpr (Y.native H a).forms
    exact List.inj_on_of_nodup_map nd (List.mem_toFinset.mp h) (List.mem_toFinset.mp h')
      (by rw [(Prod.mk.inj (Prod.mk.inj e).2).1])
  label H a r π h := by
    obtain ⟨_, _, z⟩ := forall₂_right (Y.read H a r) π (List.mem_toFinset.mp h)
    simp only [Sys.Proof.LabelOK, Y.nolab]; exact z.2.2.2.1

/-- z is a collision of g. -/
def Found {A B : Type} (g : A → B) (z : Option (A × A)) : Prop := ∃ x, z = some x ∧ Coll g x
theorem found {B : Type} (g : W₀ → B) {C : List P.Cl} (h : ¬ NoColl (fun c => g (P.h c)) (Y.G.only C)) :
    Found (fun a => g (Y.h a)) (search (fun a => g (Y.h a)) ((Y.G.only C).map Y.enc)) :=
  search_spec _ _ fun hn => h fun a ha b hb x => Y.enc_inj _ _ (Y.G.mem_only.mp ha).2 (Y.G.mem_only.mp hb).2
    (hn _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb)
    (by simpa only [Y.h_eq _ (Y.G.mem_only.mp ha).2, Y.h_eq _ (Y.G.mem_only.mp hb).2] using x))
/-- Conversely, what the finder finds is a collision between two listed calls in range. -/
theorem found_calls {B : Type} (g : W₀ → B) {C : List P.Cl}
    (h : Found (fun a => g (Y.h a)) (search (fun a => g (Y.h a)) ((Y.G.only C).map Y.enc))) :
    ∃ a ∈ C, ∃ b ∈ C, Y.G.In a ∧ Y.G.In b ∧ a ≠ b ∧ g (P.h a) = g (P.h b) := by
  obtain ⟨x, hx, h⟩ := h
  obtain ⟨a, b⟩ := List.mem_product.mp (List.mem_of_find?_eq_some (a := (x.1, x.2)) hx)
  obtain ⟨a, ha, ea⟩ := List.mem_map.mp a
  obtain ⟨b, hb, eb⟩ := List.mem_map.mp b
  rw [Fm.mem_only] at ha hb
  exact ⟨a, ha.1, b, hb.1, ha.2, hb.2, fun e => h.1 (by rw [← ea, ← eb, e]), by
    rw [Y.h_eq _ ha.2, Y.h_eq _ hb.2, ea, eb]; exact h.2⟩
theorem not_found {B : Type} (g : W₀ → B) {C : List P.Cl} (n : NoColl (fun c => g (P.h c)) C) :
    ¬ Found (fun a => g (Y.h a)) (search (fun a => g (Y.h a)) ((Y.G.only C).map Y.enc)) := fun h => by
  obtain ⟨a, ha, b, hb, -, -, ne, e⟩ := Y.found_calls g h
  exact ne (n a ha b hb e)
noncomputable def wits (H : t.Run) (w : S.Proof → Option S.Wit) : List P.Wit :=
  (Y.proofs H).filterMap fun π => (w π).map Y.wit
/-- C* is a collision of h cut to omega bytes; Brk gives up unless it holds a witness for every proof, and lists clear calls and those of the witnesses; no hits. -/
noncomputable def brk : Break S t.Run where
  Sol := Option (Y.Str × Y.Str)
  Solved := Found fun a => P.cut (Y.h a)
  emb x := some (Y.emb x)
  emb_ok x h := ⟨_, rfl, (Y.emb_ok x h).1, congrArg P.cut (Y.emb_ok x h).2⟩
  brk H w := if ∀ π ∈ Y.proofs H, (w π).isSome then
    search (fun a => P.cut (Y.h a)) ((Y.G.only ((Y.view H).all (Y.wits H w) ++ (Y.job H).wide (Y.view H))).map Y.enc) else none
  Hit _ _ := False
theorem brk_all {H w} (hw : ∀ π ∈ Y.game.Sel H, ∃ z, w π = some z ∧ π.Witness z) : Y.brk.brk H w =
    search (fun a => P.cut (Y.h a)) ((Y.G.only ((Y.view H).all (Y.wits H w) ++ (Y.job H).wide (Y.view H))).map Y.enc) :=
  if_pos fun π h => by obtain ⟨z, e, -⟩ := hw π (List.mem_toFinset.mpr h); rw [e]; rfl
/-- Brk finds nothing if, with a witness for every proof, no two listed calls collide. -/
theorem brk_none {H w} (n : (∀ π ∈ Y.proofs H, (w π).isSome) →
    NoColl (fun c => P.cut (P.h c)) ((Y.view H).all (Y.wits H w) ++ (Y.job H).wide (Y.view H))) : ¬ Y.brk.Solved (Y.brk.brk H w) := by
  change ¬ Found _ (ite _ _ _)
  split_ifs with c
  exacts [Y.not_found P.cut (n c), fun ⟨_, e, _⟩ => nomatch e]
/-- The one-run finder for the 254 bits succeeds. -/
def ShortCol (H : t.Run) : Prop := Found (fun a => P.bits (Y.h a))
  (search (fun a => P.bits (Y.h a)) ((Y.G.only ((Y.view H).short ++ (Y.job H).short (Y.view H))).map Y.enc))
def Three (H : t.Run) : Prop := Sup (Y.view H).ch (Y.claims H) ∨ Dbl (Y.view H).ch (Y.view H).named ∨
  Dev (Y.view H).A (Y.view H).lg (Y.view H).ch (Y.view H).named
def Six (H : t.Run) : Prop := Y.Three H ∨ Lost (Y.view H).A (Y.view H).lg (Y.view H).ch ∨ (Y.view H).Thf (Y.Rev H) ∨
  (Y.job H).Frz (Y.view H) (Y.Rev H)
def Forge (H : t.Run) : Prop := (Y.view H).Forge (Y.Rev H)
def Miss (H : t.Run) : Prop := Par.Miss (Y.view H).A (Y.view H).lg
def Repeat (H : t.Run) : Prop := (Y.job H).Repeat (Y.view H)

theorem facts {H : t.Run} (a : Y.Acc H) (r : Y.Reader H ∧ ¬ Y.Clash H) (w : S.Proof → Option S.Wit)
    (hw : ∀ π ∈ Y.game.Sel H, ∃ z, w π = some z ∧ π.Witness z) : (Y.view H).Clean ∧ (Y.view H).WitsR (Y.wits H w) := by
  refine ⟨⟨Y.native H a, Y.tr H a, fun x hx => ?_, Y.approved H⟩, ?_⟩
  · obtain ⟨_, _, z⟩ := forall₂_left (Y.read H a r) x hx; exact z.2.2.2.2.2
  · have hw' : ∀ π ∈ Y.proofs H, ∃ z, w π = some z ∧ Rel (Y.stm π.x) (Y.port π.y) (Y.wit z) ∧
        (Y.wit z).Rng (Y.stm π.x).f := fun π h =>
      (hw π (List.mem_toFinset.mpr h)).imp fun z x => ⟨x.1, Y.rows H a r π h z x.2⟩
    have rd := Y.read H a r
    unfold View.WitsR wits
    generalize (Y.view H).ch = ch at rd ⊢
    generalize (Y.view H).items = it at rd ⊢
    generalize Y.proofs H = ps at rd hw' ⊢
    induction rd with
    | nil => exact .nil
    | cons h _ ih =>
      obtain ⟨z, e, wz⟩ := hw' _ List.mem_cons_self
      rw [List.filterMap_cons, e]
      rw [h.1, h.2.1] at wz
      exact .cons wz (ih fun π h => hw' π (List.mem_cons_of_mem _ h))

theorem witnessed3 : Y.game.Witnessed Y.brk (fun H => Y.Acc H ∧ Y.Three H) Y.ShortCol := by
  refine ⟨fun _ h => h.1, fun H op h ns w hw => Or.inl (Y.brk_all hw ▸ Y.found P.cut fun nc => ns (Y.found P.bits fun s1 => ?_))⟩
  obtain ⟨cl, ws⟩ := Y.facts h.1 op.1 w hw
  obtain ⟨a, b, c, -⟩ := Fm.six cl (Y.ranged H h.1) ws _ (Y.Rev H) nc s1
  exact h.2.elim (a _ (Y.claims_named H)) fun h => h.elim b c
theorem witnessed6 : Y.game.Witnessed Y.brk (fun H => Y.Acc H ∧ Y.Six H)
    fun H => Y.ShortCol H ∨ Y.Forge H ∨ Y.Miss H ∨ Y.Repeat H := by
  refine ⟨fun _ h => h.1, fun H op h ns w hw => ?_⟩
  simp only [not_or] at ns
  rcases h.2 with h3 | h3
  · exact Y.witnessed3.2 H op ⟨h.1, h3⟩ ns.1 w hw
  refine Or.inl (Y.brk_all hw ▸ Y.found P.cut fun nc => ns.1 (Y.found P.bits fun s1 => ?_))
  obtain ⟨cl, ws⟩ := Y.facts h.1 op.1 w hw
  obtain ⟨-, -, -, a, b, c⟩ := Fm.six cl (Y.ranged H h.1) ws _ (Y.Rev H) nc s1
  rcases h3 with h3 | h3 | h3
  · exact ns.2.2.1 (a h3)
  · exact ns.2.1 (b h3)
  · exact (c h3).elim ns.2.1 ns.2.2.2

theorem no_hit : Y.game.line.PP.real (Y.game.line.Ev fun H tp => Y.brk.Hit H (Y.game.line.ExtBrk Y.brk H tp)) ≤ 0 :=
  Y.game.line.Ev_le fun n => by simp [MainLine.Pr, brk, ind, MainLine.Mean_const]

/-- The bound with κ for a failed reader or a clash. -/
noncomputable def eps0 (S : Sys) (Q : ℕ) (κ T Wc m W' : ℝ) (W : S.Ty → ℕ → ℝ) : ℝ :=
  κ + Q / Fintype.card S.Link + Q * m + S.sumKinds (fun id i => T / W id i) + 2 * T / Wc + T / W'

theorem ledger_bound_first {Q : ℕ} {κ T Wc m W' : ℝ} {W : S.Ty → ℕ → ℝ} (h : Y.game.Hyp Y.brk Q κ T Wc m W)
    (h' : Y.game.line.law.P Y.ShortCol ≤ T / W') :
    Y.game.line.law.P (fun H => Y.Acc H ∧ Y.Three H) ≤ eps0 S Q κ T Wc m W' W := by
  exact (MainResultsModel.ledger_bound_form Y.game Y.brk _ _ Y.witnessed3 h).trans (by unfold eps0; linarith [Y.no_hit])
theorem ledger_bound_second {Q : ℕ} {κ T Wc m W' : ℝ} {W : S.Ty → ℕ → ℝ} (h : Y.game.Hyp Y.brk Q κ T Wc m W)
    (h' : Y.game.line.law.P Y.ShortCol ≤ T / W') :
    Y.game.line.law.P (fun H => Y.Acc H ∧ Y.Six H) ≤ eps0 S Q κ T Wc m W' W +
      Y.game.line.law.P Y.Forge + Y.game.line.law.P Y.Miss + Y.game.line.law.P Y.Repeat := by
  have c : Y.game.line.law.P (fun H => Y.ShortCol H ∨ Y.Forge H ∨ Y.Miss H ∨ Y.Repeat H) ≤ _ :=
    (Law.P_or _ _ _).trans (add_le_add h' ((Law.P_or _ _ _).trans (add_le_add le_rfl (Law.P_or _ _ _))))
  exact (MainResultsModel.ledger_bound_form Y.game Y.brk _ _ Y.witnessed6 h).trans (le_trans (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl c) Y.no_hit) le_rfl) le_rfl) le_rfl) (by unfold eps0; linarith))

/-- The premises of the safety theorem: K_i = 1, 256-bit links. -/
structure Premises (Q : ℕ) (κ T Wc m W' : ℝ) (W : S.Ty → ℕ → ℝ) : Prop where
  queries : ∀ H, t.nq H ≤ Q
  QT : Q ≤ T
  T4 : 4 ≤ T
  links : Fintype.card S.Link = 2 ^ 256
  nolist : ∀ ty i, S.K ty i = 1
  reader : Y.game.line.law.P (fun H => Y.Acc H ∧ ¬ Y.Reader H) ≤ κ
  clash : Y.game.line.law.P Y.Clash ≤ 2 * T ^ 2 / 2 ^ 256
  m0 : 0 ≤ m
  max : ∀ ty, ∀ i ≤ (S.iop ty).last, 1 / 2 ^ S.b ty i *
    ((S.iop ty).ε i + T / W ty i + (if i = 0 then ((S.iop ty).ℓ + 1) / Wc else 0) * T) ≤ m
  W0 : ∀ ty i, 0 < W ty i
  Wc0 : 0 < Wc
  /-- work factors: finders F_i (two inputs of digest i with one output), Ext then Brk, and the one-run search -/
  digest : ∀ ty, ∀ i ≤ (S.iop ty).last, Y.game.line.PP.real (Y.game.line.Ev (Y.game.line.FWin ty i)) ≤
    T * (Y.game.line.MeanU fun H tp => Y.game.line.FRuns ty i H tp).toReal / W ty i
  wide : Y.game.line.PP.real (Y.game.line.Ev fun H tp => Y.brk.Solved (Y.game.line.ExtBrk Y.brk H tp)) ≤
    T * (Y.game.line.MeanU Y.game.line.ExtBrkTime).toReal / Wc
  short : Y.game.line.law.P Y.ShortCol ≤ T / W'
noncomputable def epsC (S : Sys) (Q : ℕ) (κ T Wc m : ℝ) (W : S.Ty → ℕ → ℝ) : ℝ :=
  κ + 2.25 * T ^ 2 / 2 ^ 256 + Q * m + S.sumKinds (fun ty i => T / W ty i) + 2 * T / Wc
variable {Y}
theorem Premises.hyp {Q : ℕ} {κ T Wc m W' : ℝ} {W : S.Ty → ℕ → ℝ} (h : Y.Premises Q κ T Wc m W' W) :
    Y.game.Hyp Y.brk Q (κ + 2 * T ^ 2 / 2 ^ 256) T Wc m W ∧
    eps0 S Q (κ + 2 * T ^ 2 / 2 ^ 256) T Wc m W' W ≤ epsC S Q κ T Wc m W + T / W' := by
  have t4 := h.T4
  refine ⟨⟨⟨h.queries, (Law.P_mono _ fun H c => ?_).trans ((Law.P_or _ _ _).trans (add_le_add h.reader h.clash)), by linarith,
    fun ty => (h.nolist ty 0).ge, h.m0, fun ty i hi => by simpa [h.nolist] using h.max ty i hi⟩, h.W0, h.Wc0, h.digest, h.wide⟩, ?_⟩
  · by_cases d : Y.Clash H
    exacts [Or.inr d, Or.inl ⟨c.1, fun r => c.2 ⟨r, d⟩⟩]
  · have : (Q : ℝ) / 2 ^ 256 ≤ 0.25 * T ^ 2 / 2 ^ 256 := div_le_div_of_nonneg_right (by nlinarith [h.QT]) (by positivity)
    have e : 2.25 * T ^ 2 / 2 ^ 256 = 2 * T ^ 2 / 2 ^ 256 + 0.25 * T ^ 2 / (2 : ℝ) ^ 256 := by ring
    unfold eps0 epsC
    rw [h.links, Nat.cast_pow, Nat.cast_ofNat, e]; linarith
end Play
end FlatLedger
