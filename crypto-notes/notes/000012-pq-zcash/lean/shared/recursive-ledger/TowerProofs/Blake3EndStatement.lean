import TowerProofs.ForgeryGame
import TowerProofs.NodeTranscript
import TowerProofs.Blake3TreeMode
/-! The end statement for BLAKE3's cipher, with constants. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs.BlakeCipher
open TowerField Rows
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
variable (π : Par)
/-- the digest on n blocks: a chain of G calls under the counter t -/
def digP (t : K) : ℕ → D → List K → OP In Out D
  | 0, cv, _ => .ret cv
  | n + 1, cv, m => .ask ⟨cv, ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, t, 0x1B00000040#64⟩, .of (m.getD · 0) 0, .of (m.getD · 0) 4⟩ fun y => digP t n (low y) (m.drop 8)
theorem dig_ch {B t r} (ht : srt π ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, t, 0x1B00000040#64⟩ = .dig r) {d} : ∀ n cv (m : List K) z s, Ch π B (some r) (z :: s) cv → (digP t n cv m).Runs B d →
    ∃ s', Ch π B (some r) (z :: s ++ s') d ∧ (halves s').flatMap D.l = (List.range (8 * n)).map (m.getD · 0)
  | 0, _, _, _, _, c, h => by cases h; exact ⟨[], by simpa using c, rfl⟩
  | n + 1, cv, m, z, s, c, h => by
    cases h with | ask q h =>
    obtain ⟨s', a, b⟩ := dig_ch ht n _ _ z (s ++ [_]) (Ch.dig c ht q) h
    refine ⟨_ :: s', by simpa using a, ?_⟩
    rw [show 8 * (n + 1) = 8 + 8 * n by ring, List.range_add, List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) (x := (List.range 8).map (m.getD · 0)) rfl (b.trans (List.map_congr_left fun i _ => ?_))
    simp [List.getD]
def cvD (d : D) : Leaf.Dg := ⟨d.a, d.b, d.c, d.d⟩
/-- The ledger's hashes. A name is a key of BLAKE3's keyed hash mode (kf; else plain BLAKE3 with key = IV), or (dn) the counter of a digest chain, which starts at iv (length). -/
structure HP where
  key : String → D
  kf : String → Bool
  dn : String → Option K
  dn_ok : ∀ d t, dn d = some t → ∃ r, srt π ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, t, 0x1B00000040#64⟩ = .dig r
  st : dn "st" = none ∧ dn "td" = none
  iv : ℕ → D
  N : ℕ
  iv_mem : ∀ n ≤ N, iv n ∈ π.C0
  iv_inj : ∀ n ≤ N, ∀ n' ≤ N, iv n = iv n' → n = n'
variable {π} (H : HP π)
def HP.prog (q : SealedCell.Qy) : OP In Out D := match H.dn q.1 with
  | none => b3 (H.kf q.1) (H.key q.1) q.2
  | some t => digP t ((q.2.length + 7) / 8) (H.iv (q.2.length / 2)) q.2
def HP.dom (q : SealedCell.Qy) : Prop := match H.dn q.1 with
  | none => q.2.length ≤ 128 * 2 ^ 32
  | some _ => 0 < q.2.length ∧ q.2.length % 2 = 0 ∧ q.2.length / 2 ≤ H.N
def Zero (π : Par) (e : In × Cell π) : Prop := ((sig π).cls e.1 = .inl .fin ∧ (e.2.1 0).lo = ⟨0, 0, 0, 0⟩) ∨ Hit π e
theorem dig_res {B t r d c0} (ht : srt π ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, t, 0x1B00000040#64⟩ = .dig r) (m : List K) (l : 0 < m.length) (n : c0 ∈ π.C0)
    (h : (digP t ((m.length + 7) / 8) c0 m).Runs B d) :
    ∃ z s, Ch π B (some r) (z :: s) d ∧ z.cv = c0 ∧ (halves (z :: s)).flatMap D.l = (List.range (8 * ((m.length + 7) / 8))).map (m.getD · 0) := by
  obtain ⟨j, ej⟩ : ∃ j, (m.length + 7) / 8 = j + 1 := ⟨(m.length + 7) / 8 - 1, by omega⟩
  rw [ej] at h ⊢
  cases h with | ask u h =>
  obtain ⟨s', x, y⟩ := dig_ch π ht j _ _ _ [] (Ch.digBase ht n u) h
  refine ⟨_, s', x, rfl, ?_⟩
  rw [show 8 * (j + 1) = 8 + 8 * j by ring, List.range_add, List.map_append, List.map_map]
  refine congrArg₂ (· ++ ·) (x := (List.range 8).map (m.getD · 0)) rfl (y.trans (List.map_congr_left fun i _ => ?_))
  simp [List.getD]
theorem HP.inj {B p q d} (hc : ¬ (sig π).Col B) (nh : ∀ e, B e → ¬ Hit π e) (dp : H.dom p) (dq : H.dom q) (e : p.1 = q.1)
    (a : (H.prog p).Runs (prim π B) d) (b : (H.prog q).Runs (prim π B) d) : p.2 = q.2 := by
  unfold HP.prog HP.dom at *; rw [← e] at dq b
  cases k : H.dn p.1 <;> simp only [k] at dp dq a b
  · exact (b3_res a).inj hc (b3_res b)
  · rename_i t
    obtain ⟨r, ht⟩ := H.dn_ok _ _ k
    have key : ∀ m : List K, 0 < m.length → m.length / 2 ≤ H.N → (digP t ((m.length + 7) / 8) (H.iv (m.length / 2)) m).Runs (prim π B) d →
        ∃ z s, Ch π (prim π B) (some r) (z :: s) d ∧ z.cv = H.iv (m.length / 2) ∧ (halves (z :: s)).flatMap D.l = (List.range (8 * ((m.length + 7) / 8))).map (m.getD · 0) := by
      intro m l n h
      obtain ⟨j, ej⟩ : ∃ j, (m.length + 7) / 8 = j + 1 := ⟨(m.length + 7) / 8 - 1, by omega⟩
      rw [ej] at h ⊢
      cases h with | ask u h =>
      obtain ⟨s', x, y⟩ := dig_ch π ht j _ _ _ [] (Ch.digBase ht (H.iv_mem _ n) u) h
      refine ⟨_, s', x, rfl, ?_⟩
      rw [show 8 * (j + 1) = 8 + 8 * j by ring, List.range_add, List.map_append, List.map_map]
      refine congrArg₂ (· ++ ·) (x := (List.range 8).map (m.getD · 0)) rfl (y.trans (List.map_congr_left fun i _ => ?_))
      simp [List.getD]
    obtain ⟨z, s, c, i, w⟩ := dig_res ht _ dp.1 (H.iv_mem _ dp.2.2) a; obtain ⟨z', s', c', i', w'⟩ := dig_res ht _ dq.1 (H.iv_mem _ dq.2.2) b
    obtain ⟨u, u1, u2, u3, u4, -⟩ := c.den nh; obtain ⟨v, v1, v2, v3, v4, -⟩ := c'.den nh
    cases Sig.uniq hc u1 v1 (u4.trans v4.symm) (u2.trans v2.symm)
    cases show z :: s = z' :: s' from (links π).mode.uniq hc u3 v3
    have l : p.2.length = q.2.length := by have := H.iv_inj _ dp.2.2 _ dq.2.2 (i.symm.trans i'); omega
    refine List.ext_getElem l fun j a b => ?_
    have := w.symm.trans w'; rw [← l, List.map_inj_left] at this
    simpa [List.getD, a, b] using this j (List.mem_range.mpr (by omega))
theorem runs_map {A B α β : Type} {L} {p : OP A B α} {f : α → β} {b} (h : (p.bind fun a => .ret (f a)).Runs L b) : ∃ a, p.Runs L a ∧ f a = b := by
  obtain ⟨a, x, y⟩ := OP.runs_bind.mp h; cases y; exact ⟨a, x, rfl⟩
/-- nf mask, Com's map, signature row, alg, depth and the native parameters are free -/
noncomputable def HP.modes {G : Type} (nfm : Leaf.Dg → Leaf.Dg → Leaf.Dg → Leaf.Dg → OP In (Cell π) SealedCell.Mask) (T : SealedCell.Mask → Leaf.Dg)
    (Vf : (G → Prop) → Leaf.Dg → Leaf.Dg → (ℕ → K) → Prop) (alg depth : ℕ) (par : (In → Cell π) → SealedCell.Par) : Modes (sig π) G where
  hp q := lift π ((H.prog q).bind fun d => .ret (cvD d))
  dom := H.dom
  nfm := nfm
  T := T
  Vf := Vf
  alg := alg
  depth := depth
  par := par
  zero := Zero π
  inj hc nz dp dq e a b := by
    obtain ⟨⟨_, _, _, _⟩, a', rfl⟩ := runs_map ((runs_lift π).mp a); obtain ⟨⟨_, _, _, _⟩, b', k⟩ := runs_map ((runs_lift π).mp b)
    cases k; exact H.inj hc (fun e m x => nz e m (.inr x)) dp dq e a' b'
  nz {B q} _ e a := by
    obtain ⟨⟨_, _, _, _⟩, a, k⟩ := runs_map ((runs_lift π).mp a)
    cases k
    have : H.dn q.1 = none := e.elim (· ▸ H.st.1) (· ▸ H.st.2)
    simp only [HP.prog, this] at a
    obtain ⟨u, u1, u2, s, -, -, u3, -⟩ := b3_res a
    exact ⟨u, u1, .inl ⟨u3, u2⟩⟩
theorem zero_density (x) : (#{y | Zero π (x, y)} : ℝ) ≤ (#π.C0 + 1) / 2 ^ 256 * Fintype.card (Cell π) := by
  refine le_trans (Fmt.card_mono fun y h => ?_) ((fst_density π _ (by convert low_density (insert ⟨0, 0, 0, 0⟩ π.C0))).trans ?_)
  · exact mem_insert.mpr (h.imp (·.2) (·.2))
  · have : (#(insert (⟨0, 0, 0, 0⟩ : D) π.C0) : ℝ) ≤ #π.C0 + 1 := by exact_mod_cast card_insert_le _ _
    gcongr
theorem zero_cl {e} (h : Zero π e) : (srt π e.1.ct).cl ≠ none := fun n => by
  rcases h with ⟨h, -⟩ | ⟨h | ⟨r, h⟩, -⟩
  · simp [n] at h
  all_goals rw [h] at n; cases n
/-- The end statement in the ideal cipher model for BLAKE3. For every certifier (V, sg), every system that meets Good, and every Q-call run of all
parties: Pr[accepted chain without witnesses] ≤ (1 + 2^-256)^2 (Q (ε + δ + 2^-215) + 1.5 Q^2 / 2^256) + Pr[the listed forger wins against (V, sg)]. -/
theorem ledger {Cert : Type} (hJ : π.J + 1 ≤ 2 ^ 40) (s : System (sig π) ((In × Out) × Cert)) (hz : s.m.zero = Zero π) (hl : s.Law = Law π)
    (hh : s.Hold = fun e g => Shows π e g.1)
    (hc : ∀ i B x tr z, (s.t.N i).F.Chain B x tr z → (srt π z.ct).cl ≠ none) {ε δ : ℝ} (δ0 : 0 ≤ δ)
    (hx : ∀ B x, (#{y | s.Extra B (x, y)} : ℝ) ≤ δ * Fintype.card (Cell π)) (hxc : ∀ B e, s.Extra B e → (srt π e.1.ct).cl ≠ none) (he : 1 / 2 ^ 168 ≤ ε) (g : s.Good ε) {rank} (hr : s.t.Ranked s.Fn rank)
    (h0 : ¬ (sig π).Rb (s.Bad ε) s.D0) (c0 : #π.C0 ≤ 2 ^ 40) (d0 : #s.D0 ≤ 2 ^ 38) (sg : In × Out → Cert)
    (A : CP (In ⊕ (D × D) × Out) (In × Cell π) (In × Out) Cert (List (Item s.t.N) × SealedCell.Led)) {Q : ℕ} (q0 : Q ≤ 2 ^ 129)
    (hQ : ∀ ω, ((s.game (Shows π) sg A s.D0).calls ((ideal π hJ).ans ω)).length ≤ Q) :
    (ideal π hJ).PrC s.D0 (s.Win (ideal π hJ) (two π hJ).fw s.D0 (s.game (Shows π) sg A s.D0)) ≤
      ρ ^ 2 * (Q * (ε + δ + 1 / 2 ^ 215) + 3 / 2 * Q ^ 2 / 2 ^ 256) + (ideal π hJ).PrC s.D0 fun ω => EUF s.t.V sg (s.forger (Shows π) (ideal π hJ) A s.D0 rank ω) := by
  have e0 : (0 : ℝ) ≤ ε := le_trans (by positivity) he
  have r0 := zero_le_one.trans rho1
  have st := step π hJ (Bad := s.Bad ε) (ε := ε + ((#π.C0 + 1) / 2 ^ 256 + δ)) (he.trans (le_add_of_nonneg_right (by positivity)))
    (fun B x => by convert System.bad_density e0 (fun x => by rw [hz]; convert zero_density x) hx B x)
    fun B e b => b.elim (fun ⟨_, _, _, c, _⟩ => hc _ _ _ _ _ c) fun z => z.elim (fun z => zero_cl (hz ▸ z)) (hxc _ _)
  refine s.win_le _ _ _ _ _ ((System.ledger _ (fun _ _ h => h) (fun _ _ h => hl ▸ law π hJ h) g hr (by positivity) (by positivity) st Subset.rfl h0 (by omega) hQ).trans ?_)
  have a : (#π.C0 : ℝ) ≤ 2 ^ 40 := by exact_mod_cast c0
  have b : (#s.D0 : ℝ) ≤ 2 ^ 38 := by exact_mod_cast d0
  have : (#π.C0 + 1) / 2 ^ 256 + 2 / 2 ^ 256 + 3 / 2 ^ 256 * #s.D0 ≤ (1 / 2 ^ 215 : ℝ) := by linarith
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) Q)) (pow_nonneg r0 2)
  linarith
/-- at ε = 2^-132, δ = 2^-200: below 1/2 at 2^127 calls, below 1 at 1.5 · 2^127 (127.58 bits), below 2^-20 at 2^111.9 (15 · 2^108) -/
theorem bits : let b := fun Q : ℝ => ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 200 + 1 / 2 ^ 215) + 3 / 2 * Q ^ 2 / 2 ^ 256)
    b (2 ^ 127) < 1 / 2 ∧ b (3 * 2 ^ 126) < 1 ∧ b (15 * 2 ^ 108) < 1 / 2 ^ 20 := by
  simp only [ρ]; norm_num
end TowerProofs.BlakeCipher
